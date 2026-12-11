import PositiveQMetric.S14.BridgedStrongInv
import PositiveQMetric.S14.B_CrossingBorel

/-!
# Inverse fine-shell moments of strong rules on the source model (PR-SV-14, round 7)

The fields `hY`, `hmom` of `PowerPairSrcMoments` (BridgedR1) are SV-14.13's inverse moments of
the fine shell crossings `shellCrossOpt` of the weighted pin-free metrics
`e^{-ξ G_{ℓ+1}}·ruleVerPF X`, `X ∈ {D, E}`, around every mesh centre, at the power profile. For
every STRONG rule they follow from §13's Lemma 13.2 (fine clause of SV-13.15, `a = 2`, `b = 4`)
run on the explicit source field (`srcStrong_lemma13_2`):

* `ruleVerPF_ae_of_balls` — a.s. `ruleVerPF X = toFin X(srcH)` (pin factor cancelled by Weyl
  scaling), for every pre-strong rule with a.s. bounded balls;
* `srcPairG_eq_srcY_ae` — the mesh coarse field `srcPairG z r n` equals the point version
  `srcY (r 2^{-n})` as a FUNCTION, a.s. (both continuous, a.s. equal on a countable dense set);
* `shellCrossOpt_ae_fine` — a.s. the fine shell crossing is the internal crossing of
  `X(srcFine s)`, `s = r 2^{-(ℓ+1)}`, the fine field of §13.1 (Weyl scaling by `−G`);
* `cross_le_internalSetDist_shell` — the internal shell crossing dominates §13's crossing
  `cross(·, v, 2s, 4s)`;
* `measurable_shellInternal` — the internal shell crossing of `X(F)` is measurable for Borel
  `X` and measurable `F` (A.2/A.4 via `closedCrossingBorelInput_of_compact`);
* `shellMoments_strong` — both fields for one strong rule, every exponent `a > 0`;
* `PowerPairSrcRest`, `PowerPairSrcMoments.ofStrong`, `i15_R1_of_strongSrc` — R1 in IF-15's form
  from the E-side remainder only (fine-edge positive moments and label independence) plus the
  mixed-success sandwich.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
open HigherDimLQGMetric.DGZ (lsph)

namespace PositiveQMetric.S14

open S11 Bridges Interfaces Assembly Classical

variable {p : Parameters}

/-- The coordinate round trip of a metric on `Space d`. -/
theorem toSpace_toFin {d : ℕ} (M : LSCMetric (Space d)) :
    toSpace (LSCMetric.toFin M).toExtMetric = M.toExtMetric := by
  ext q
  rfl

/-- **The pin-free version is the metric of the pre-pinned field**, for every pre-strong rule
with a.s. bounded balls (`ruleVerPF_ae` without the canonical hypothesis). -/
theorem ruleVerPF_ae_of_balls [NeZero p.d] {D : Rule p} (hB : BallsAE p D)
    (hDpre : PreStrong p D) :
    ∀ᵐ ω ∂srcP, ruleVerPF D ω = LSCMetric.toFin (D (S11.srcH p.d ω)) := by
  have hs := isWholeSpaceLGF_of_smoothPinned_realization (srcW_spec p.d) (srcKernel p.d)
    (S11.srcH_measurable p.d) (S11.srcH_pairing p.d)
  have hL := hDpre.length srcP (S11.srcH p.d) hs.isLGFPlusCont
  have hWe := hDpre.weyl srcP (S11.srcH p.d) hs.isLGFPlusCont
  filter_upwards [ruleVer_ae_of_balls hB, hL, hWe] with ω hv hl hw
  apply Subtype.ext
  funext q
  set π := HigherDimLQGMetric.sphereAvg (S11.srcH p.d ω) 1 0 with hπ
  have h1 := hw (ContinuousMap.const _ (-π)) (coordEquiv p.d q.1) (coordEquiv p.d q.2)
  have h2 := (D (S11.srcH p.d ω)).toExtMetric.weightedDistOn_const univ
    (Real.exp_pos (p.ξ.1 * -π)) ⟨coordEquiv p.d q.1, mem_univ _⟩ ⟨coordEquiv p.d q.2, mem_univ _⟩
  rw [ExtMetric.internal_univ _ hl] at h2
  have hfield : srcField p.d ω =
      HigherDimLQGMetric.addFun (S11.srcH p.d ω) (ContinuousMap.const _ (-π)) := rfl
  have h3 : (ruleVer D ω).1 q = D (S11.srcH p.d ω) (coordEquiv p.d q.1, coordEquiv p.d q.2) *
      ENNReal.ofReal (Real.exp (p.ξ.1 * -π)) := by
    rw [hv, mul_comm]
    show D (srcField p.d ω) (coordEquiv p.d q.1, coordEquiv p.d q.2) = _
    rw [hfield, h1]
    exact h2
  show ENNReal.ofReal (pinFactor p (S11.srcH p.d) ω) * (ruleVer D ω).1 q =
    D (S11.srcH p.d ω) (coordEquiv p.d q.1, coordEquiv p.d q.2)
  rw [h3, mul_comm, mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, pinFactor, ← hπ,
    ← Real.exp_add, show p.ξ.1 * -π + p.ξ.1 * π = 0 by ring, Real.exp_zero, ENNReal.ofReal_one,
    mul_one]

/-- **The mesh coarse field is the point version `srcY` as a function, a.s.** -/
theorem srcPairG_eq_srcY_ae {d : ℕ} [NeZero d] (z : Fin d → ℝ) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ∀ᵐ ω ∂srcP, (fun x => srcPairG d z r n x ω) =
      fun x => srcY d ⟨r * rscale n, mul_pos hr (rscale_pos n)⟩ x ω := by
  obtain ⟨T, hTc, hTd⟩ := TopologicalSpace.exists_countable_dense (Space d)
  have hspec := srcPairG_spec d z hr n
  have hall : ∀ᵐ ω ∂srcP, ∀ x ∈ T, srcPairG d z r n x ω =
      srcY d ⟨r * rscale n, mul_pos hr (rscale_pos n)⟩ x ω := by
    rw [ae_ball_iff hTc]
    intro x _
    filter_upwards [hspec.2.2 x, srcY_ae d ⟨r * rscale n, mul_pos hr (rscale_pos n)⟩ x] with
      ω h1 h2
    rw [h1, h2]
  filter_upwards [hall] with ω hω
  exact Continuous.ext_on hTd (hspec.1 ω) (srcY_continuous d _ ω) hω

/-- The fine shell crossing with a continuous weight is the internal crossing of the weighted
metric. -/
theorem shellCrossOpt_of_continuous {d : ℕ} (M : ExtMetric (Space d)) (ξ : ℝ) (g : Space d → ℝ)
    (r : ℝ) (ℓ : ℕ) (v : Space d) (hc : Continuous ((fun x => Real.exp (-(ξ * g x))) ∘ M.val)) :
    shellCrossOpt M ξ g r ℓ v =
      (M.weighted (fun x => Real.exp (-(ξ * g x))) hc (fun _ => Real.exp_pos _)).internalSetDist
        (shellSet (r * rscale ℓ) ((coordEquiv d).symm v))
        (shellIn (r * rscale ℓ) ((coordEquiv d).symm v))
        (shellOut (r * rscale ℓ) ((coordEquiv d).symm v)) := by
  unfold shellCrossOpt
  simp only [hc, ↓reduceDIte]

/-- The internal shell crossing dominates §13's cubical crossing between the two boundary
spheres. -/
theorem cross_le_internalSetDist_shell {d : ℕ} (N : ExtMetric (Space d)) {ρ : ℝ} (hρ : 0 < ρ)
    (c : Fin d → ℝ) :
    S13.cross N (coordEquiv d c) ρ (2 * ρ) ≤
      N.internalSetDist (shellSet ρ c) (shellIn ρ c) (shellOut ρ c) := by
  refine le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_
  refine le_trans ?_ (N.le_internal _ (x, y))
  have hx' : (x : Space d) ∈ lsph (coordEquiv d c) ρ := by
    rw [mem_lsph_iff _ hρ, Equiv.symm_apply_apply]
    exact hx
  have hy' : (y : Space d) ∈ lsph (coordEquiv d c) (2 * ρ) := by
    rw [mem_lsph_iff _ (by positivity), Equiv.symm_apply_apply]
    exact hy
  exact iInf₂_le_of_le _ hx' (iInf₂_le _ hy')

/-- The two internal set distances agree. -/
theorem internalSetDist_eq_assembly (X : MetricValue p) (U : Set (Space p.d))
    (K₁ K₂ : Set U) :
    X.toExtMetric.internalSetDist U K₁ K₂ =
      Assembly.internalSetDist X U (Subtype.val '' K₁) (Subtype.val '' K₂) := by
  simp only [Assembly.internalSetDist, ExtMetric.internalSetDist, iInf_image]
  rfl

theorem isCompact_shellSet {d : ℕ} (ρ : ℝ) (c : Fin d → ℝ) : IsCompact (shellSet ρ c) := by
  have h1 : IsClosed {x : Fin d → ℝ | ρ ≤ ‖x - c‖} :=
    isClosed_le continuous_const (continuous_id.sub continuous_const).norm
  have h2 : IsClosed {x : Fin d → ℝ | ‖x - c‖ ≤ 2 * ρ} :=
    isClosed_le (continuous_id.sub continuous_const).norm continuous_const
  have hcl : IsClosed (testBand c ρ) := h1.inter h2
  have hsub : testBand c ρ ⊆ Metric.closedBall c (2 * ρ) := fun x hx => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hx.2
  exact ((isCompact_closedBall c (2 * ρ)).of_isClosed_subset hcl hsub).image
    (continuous_coordEquiv d)

theorem isCompact_shellBoundary {d : ℕ} (ρ t : ℝ) (c : Fin d → ℝ) :
    IsCompact (Subtype.val ''
      ({u | ‖(coordEquiv d).symm u.1 - c‖ = t} : Set (shellSet ρ c))) := by
  have he : Subtype.val '' ({u | ‖(coordEquiv d).symm u.1 - c‖ = t} : Set (shellSet ρ c)) =
      shellSet ρ c ∩ {y | ‖(coordEquiv d).symm y - c‖ = t} := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u.2, hu⟩
    · rintro ⟨hy, h⟩
      exact ⟨⟨y, hy⟩, h, rfl⟩
  rw [he]
  have hsymm : Continuous (coordEquiv d).symm := PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ)
  exact (isCompact_shellSet ρ c).inter_right
    (isClosed_eq (hsymm.sub continuous_const).norm continuous_const)

/-- **The internal shell crossing of a Borel rule at a measurable field is measurable.** -/
theorem measurable_shellInternal {X : Rule p} (hX : BorelRule X) {Ω : Type*} [MeasurableSpace Ω]
    {F : Ω → Distribution p.d} (hF : Measurable F) (ρ : ℝ) (c : Fin p.d → ℝ) :
    Measurable (fun ω =>
      (X (F ω)).toExtMetric.internalSetDist (shellSet ρ c) (shellIn ρ c) (shellOut ρ c)) := by
  simp_rw [internalSetDist_eq_assembly]
  exact (closedCrossingBorelInput_of_compact p _ _ _ (isCompact_shellSet ρ c)
    (isCompact_shellBoundary ρ ρ c) (isCompact_shellBoundary ρ (2 * ρ) c) X hX).comp hF

/-- **A.s. the fine shell crossing of the pin-free version is the internal crossing of the rule
at §13.1's fine field** `srcFine (r 2^{-(ℓ+1)})`. -/
theorem shellCrossOpt_ae_fine [NeZero p.d] {X : Rule p} (hB : BallsAE p X) (hX : PreStrong p X)
    (z : Fin p.d → ℝ) {r : ℝ} (hr : 0 < r) (ℓ : ℕ) (v : Space p.d) :
    ∀ᵐ ω ∂srcP, shellCrossOpt (toSpace (ruleVerPF X ω).toExtMetric) p.ξ.1
        (fun x => srcPairG p.d z r (ℓ + 1) x ω) r ℓ v =
      (X (S13.srcFine (S11.srcH p.d) (srcY p.d) (fun b ω => srcY_continuous p.d b ω)
        ⟨r * rscale (ℓ + 1), mul_pos hr (rscale_pos _)⟩ ω)).toExtMetric.internalSetDist
        (shellSet (r * rscale ℓ) ((coordEquiv p.d).symm v))
        (shellIn (r * rscale ℓ) ((coordEquiv p.d).symm v))
        (shellOut (r * rscale ℓ) ((coordEquiv p.d).symm v)) := by
  have hs := isWholeSpaceLGF_of_smoothPinned_realization (srcW_spec p.d) (srcKernel p.d)
    (S11.srcH_measurable p.d) (S11.srcH_pairing p.d)
  have hWe := hX.weyl srcP (S11.srcH p.d) hs.isLGFPlusCont
  filter_upwards [ruleVerPF_ae_of_balls hB hX, hWe, srcPairG_eq_srcY_ae z hr (ℓ + 1)] with
    ω hpf hw hG
  set s : Scale := ⟨r * rscale (ℓ + 1), mul_pos hr (rscale_pos _)⟩ with hsdef
  have hval : Continuous (toSpace (ruleVerPF X ω).toExtMetric).val :=
    continuous_val_toSpace (ruleVerPF X ω).toExtMetric
      (ExtMetric.continuous_val_scaleR (D := (ruleVer X ω).toExtMetric)
        (pinFactor_pos p (S11.srcH p.d) ω) (continuous_val_ruleVer_of_balls hB ω))
  have hc : Continuous ((fun x => Real.exp (-(p.ξ.1 * srcPairG p.d z r (ℓ + 1) x ω))) ∘
      (toSpace (ruleVerPF X ω).toExtMetric).val) :=
    (Real.continuous_exp.comp
      ((continuous_const.mul ((srcPairG_spec p.d z hr (ℓ + 1)).1 ω)).neg)).comp hval
  rw [shellCrossOpt_of_continuous _ _ _ r ℓ v hc]
  congr 1
  ext q
  show (toSpace (ruleVerPF X ω).toExtMetric).weightedDistOn _ univ q = _
  rw [hpf, toSpace_toFin]
  set gc : C(Space p.d, ℝ) := ⟨fun x => srcY p.d s x ω, srcY_continuous p.d s ω⟩ with hgc
  have hfine : S13.srcFine (S11.srcH p.d) (srcY p.d) (fun b ω => srcY_continuous p.d b ω) s ω =
      HigherDimLQGMetric.addFun (S11.srcH p.d ω) (-gc) := by
    rw [HigherDimLQGMetric.addFun_def, HigherDimLQGMetric.ofCont_neg, ← sub_eq_add_neg]
    rfl
  have hwe := hw (-gc) q.1 q.2
  show _ = X (S13.srcFine (S11.srcH p.d) (srcY p.d) (fun b ω => srcY_continuous p.d b ω) s ω)
    (q.1, q.2)
  rw [hfine, hwe]
  congr 1
  funext x
  rw [congrFun hG x]
  simp [gc, mul_neg]

/-- **SV-14.13's inverse fine-shell moments for one strong rule**, every exponent `a > 0`. -/
theorem shellMoments_strong [NeZero p.d] {X : Rule p} (hX : Strong p X) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (z : Fin p.d → ℝ) (r : ℝ), 0 < r → ∀ (ℓ : ℕ) (v : Space p.d),
      AEMeasurable (fun ω => (ENNReal.ofReal (i15PowerProfile p (r * rscale (ℓ + 1))) /
        shellCrossOpt (toSpace (ruleVerPF X ω).toExtMetric) p.ξ.1
          (fun x => srcPairG p.d z r (ℓ + 1) x ω) r ℓ v) ^ a) srcP ∧
      (∫⁻ ω, (ENNReal.ofReal (i15PowerProfile p (r * rscale (ℓ + 1))) /
        shellCrossOpt (toSpace (ruleVerPF X ω).toExtMetric) p.ξ.1
          (fun x => srcPairG p.d z r (ℓ + 1) x ω) r ℓ v) ^ a ∂srcP) ≤ C := by
  obtain ⟨-, h15, -⟩ := srcStrong_lemma13_2 hX
  obtain ⟨C, hC, hmom⟩ := (h15 2 4 two_pos (by norm_num)).2 a ha
  refine ⟨C, hC.ne, fun z r hr ℓ v => ?_⟩
  set s : Scale := ⟨r * rscale (ℓ + 1), mul_pos hr (rscale_pos _)⟩ with hsdef
  set F := S13.srcFine (S11.srcH p.d) (srcY p.d) (fun b ω => srcY_continuous p.d b ω) s with hF
  have hFm : Measurable F := (S13.srcFine_isFineVersion (srcW_spec p.d) (srcKernel p.d)
    (S11.srcH_measurable p.d) (S11.srcH_pairing p.d) (fun b ω => srcY_continuous p.d b ω)
    (srcY_measurable p.d) (srcY_ae p.d) s).measurable
  set c := (coordEquiv p.d).symm v with hc
  have hρ : r * rscale ℓ = 2 * s.1 := by
    simp only [hsdef, rscale, pow_succ]
    ring
  have hid := shellCrossOpt_ae_fine (ballsAE_of_strong hX) hX.2.1 z hr ℓ v
  have hXm := measurable_shellInternal hX.2.1.borel hFm (r * rscale ℓ) c
  have hmeas : Measurable (fun ω => (ENNReal.ofReal (i15PowerProfile p (r * rscale (ℓ + 1))) /
      (X (F ω)).toExtMetric.internalSetDist (shellSet (r * rscale ℓ) c)
        (shellIn (r * rscale ℓ) c) (shellOut (r * rscale ℓ) c)) ^ a) :=
    (measurable_const.div hXm).pow_const a
  refine ⟨hmeas.aemeasurable.congr ?_, ?_⟩
  · filter_upwards [hid] with ω hω
    rw [hω]
  · have hlow : ∀ ω, S13.cross (X (F ω)).toExtMetric v (2 * s.1) (4 * s.1) ≤
        (X (F ω)).toExtMetric.internalSetDist (shellSet (r * rscale ℓ) c)
          (shellIn (r * rscale ℓ) c) (shellOut (r * rscale ℓ) c) := by
      intro ω
      have h := cross_le_internalSetDist_shell (X (F ω)).toExtMetric
        (mul_pos hr (rscale_pos ℓ)) c
      rw [hc, Equiv.apply_symm_apply] at h
      rw [hc]
      convert h using 2 <;> linarith [hρ]
    calc (∫⁻ ω, (ENNReal.ofReal (i15PowerProfile p (r * rscale (ℓ + 1))) /
          shellCrossOpt (toSpace (ruleVerPF X ω).toExtMetric) p.ξ.1
            (fun x => srcPairG p.d z r (ℓ + 1) x ω) r ℓ v) ^ a ∂srcP)
        ≤ ∫⁻ ω, (ENNReal.ofReal (s.1 ^ (p.ξ.1 * Q p)) /
          S13.cross (X (F ω)).toExtMetric v (2 * s.1) (4 * s.1)) ^ a ∂srcP := by
          refine lintegral_mono_ae ?_
          filter_upwards [hid] with ω hω
          rw [hω]
          exact ENNReal.rpow_le_rpow (ENNReal.div_le_div_left (hlow ω) _) ha.le
      _ ≤ C := hmom s v

/-- **The E-side remainder of `PowerPairSrcMoments`** (independent of the competitor): the
fine-edge positive moments (canonical upper point moments, PR-SV-10) and the separated label
independence (INDEP-1), with the shared exponents. -/
structure PowerPairSrcRest (p : Parameters) [NeZero p.d] (E : Rule p) where
  τ : ℝ
  a : ℝ
  hτ : 0 < τ
  hτ5 : τ < 1 / 5
  ha : 0 < a
  hdecay : (p.d : ℝ) - a * τ < 0
  pm : ℝ
  hpm : 0 < pm
  Cm : ℝ≥0∞
  hCm : Cm ≠ ⊤
  hYm : ∀ z r m b i neg, Measurable
    (fineEdgeNorm (ruleVerPF E) p.ξ.1 (srcPairG p.d) (i15PowerProfile p) z r m b i neg)
  hmomY : ∀ z r, 0 < r → ∀ m b i neg, (∫⁻ ω, fineEdgeNorm (ruleVerPF E) p.ξ.1 (srcPairG p.d)
    (i15PowerProfile p) z r m b i neg ω ^ pm ∂srcP) ≤ Cm
  R : ℕ
  hind : ∀ T z r, RatDyadic z r → ∀ m,
    SeparatedLabelIndependence srcP (fun b => (literalGood
      (fineEdgeNorm (ruleVerPF E) p.ξ.1 (srcPairG p.d) (i15PowerProfile p)) T z r m b)ᶜ) R ∧
    SeparatedLabelIndependence srcP (fun b => (niceEvent (literalGood
      (fineEdgeNorm (ruleVerPF E) p.ξ.1 (srcPairG p.d) (i15PowerProfile p)) T z r) m b)ᶜ) R

/-- **`PowerPairSrcMoments` for a strong competitor and a strong rule from the E-side
remainder**: `hY`, `hmom` (`shellMoments_strong`, both rules) and `hinv` (`hinv_strong`) are
§13's Lemma 13.2. -/
def PowerPairSrcMoments.ofStrong [NeZero p.d] {D E : Rule p} (hD : Strong p D) (hE : Strong p E)
    (Rst : PowerPairSrcRest p E) : PowerPairSrcMoments p D E :=
  let hDs := shellMoments_strong hD Rst.ha
  let hEs := shellMoments_strong hE Rst.ha
  { τ := Rst.τ
    a := Rst.a
    hτ := Rst.hτ
    hτ5 := Rst.hτ5
    ha := Rst.ha
    hdecay := Rst.hdecay
    pm := Rst.pm
    hpm := Rst.hpm
    Cm := Rst.Cm
    hCm := Rst.hCm
    hYm := Rst.hYm
    hmomY := Rst.hmomY
    R := Rst.R
    hind := Rst.hind
    Cinv := hDs.choose + hEs.choose
    hCinv := ENNReal.add_ne_top.2 ⟨hDs.choose_spec.1, hEs.choose_spec.1⟩
    Lm := 0
    hY := fun z r hzr m ℓ v => by
      have hr := ratDyadic_pos hzr
      cases m
      · exact (hDs.choose_spec.2 z r hr ℓ v).1
      · exact (hEs.choose_spec.2 z r hr ℓ v).1
    hmom := fun z r _ hr ℓ _ m v => by
      cases m
      · exact (hDs.choose_spec.2 z r hr ℓ v).2.trans le_self_add
      · exact (hEs.choose_spec.2 z r hr ℓ v).2.trans le_add_self
    hinv := hinv_strong hD }

/-- **R1 in IF-15's exact form**, from the canonical rule's E-side remainder and the mixed-success
sandwich for each strong competitor. Everything about the strong competitor (geometry, inverse
crossings, inverse shell moments) and the shared pin is discharged. -/
theorem i15_R1_of_strongSrc (p : Parameters)
    (hrest : ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
      ∀ _ : NeZero p.d, Nonempty (PowerPairSrcRest p Ecan))
    (hloc : ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
      ∀ D : Rule p, Strong p D →
        ∃ a b : ℝ, 0 < a ∧ a < b ∧ E24MixedSuccessLocalTestInput p D Ecan a b) :
    ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
      I15StrongProfileDenseInput p Ecan (i15PowerProfile p) :=
  i15_R1_of_src p fun Ecan hCan hE hN D hD =>
    ⟨fun hNZ => ⟨PowerPairSrcMoments.ofStrong hD hE (hrest Ecan hCan hE hN hNZ).some⟩,
      hloc Ecan hCan hE hN D hD⟩

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.ruleVerPF_ae_of_balls
#print axioms PositiveQMetric.S14.srcPairG_eq_srcY_ae
#print axioms PositiveQMetric.S14.shellCrossOpt_ae_fine
#print axioms PositiveQMetric.S14.measurable_shellInternal
#print axioms PositiveQMetric.S14.shellMoments_strong
#print axioms PositiveQMetric.S14.PowerPairSrcMoments.ofStrong
#print axioms PositiveQMetric.S14.i15_R1_of_strongSrc
