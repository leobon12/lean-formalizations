import PositiveQMetric.S14.BridgedStrongGeom

/-!
# Guarded fine-edge moments: repairing an unsatisfiable hypothesis (PR-SV-14, round 7, F21)

**The defect.** The fine-edge label `fineEdgeNorm E ξ G cE z r m a i neg` is a weighted internal
distance in the cube `{y | ‖y − node‖ < 2 r 2^{-m}}`, divided by `cE (r 2^{-m})`. For `r ≤ 0` that
cube is EMPTY, so the label is `⊤` (`fineEdgeNorm_eq_top_of_nonpos`), and a moment bound
`∫ label^p ≤ Cm < ⊤` quantified over ALL `r` is false (`not_fineEdgeMoments`). Every lemma and
structure that asks for the unguarded bound `hmomY : ∀ z r m a i neg, ∫ … ≤ Cm` therefore has an
unsatisfiable hypothesis: `meshCoreEventBound_of_literal_labels{,_on,_onN,_val}`,
`ae_nonsingular_coreMenu_of_fineEdge`, `fullMixed_pinFree`, `PairPinFreeRealization`,
`PairSrcInputs` (`PairSrcInputs.elim`), and everything built on them (round 6's
`asm5_pairMixedBound_of_src`, `asm5_pairMixedBound_of_pinFree`, the replica versions).

**The repair.** The bound is only ever needed at `r > 0`. The guarded copies below take
`hmomY : ∀ z r, 0 < r → ∀ m a i neg, …`; inside the mesh lemma the threshold and the good events
are built from `fineEdgeNormG` (the label for `r > 0`, `0` otherwise), which satisfies the
unguarded bound, and whose good events are the literal ones whenever `r > 0`
(`meshCoreEventBound_of_literal_labels_onNG`). The proofs are the landed ones with that change.

* `ae_nonsingular_coreMenu_of_fineEdgeG`, `meshCoreEventBound_of_literal_labels_onNG`,
  `meshCoreEventBound_of_literal_labels_valG`, `fullMixed_pinFreeG`;
* `PairSrcInputsG` (= `PairSrcInputs` with the guarded `hmomY`), `PairSrcInputsG.fullMixed_law`;
* `asm5_pairMixedBound_of_srcG`, `asm5_pairMixedBound_of_srcAG` — ASM-5's field 4 (no field 5).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
open HigherDimLFPP HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (latPt obox cbox)
open HigherDimLQGMetric.DGZ
open LQGMetric.MetricGeometry

namespace PositiveQMetric.S14

open Bridges Classical

/-! ### The defect -/

/-- **At a nonpositive radius the fine edge label is `⊤`**: its cube is empty. -/
theorem fineEdgeNorm_eq_top_of_nonpos {d : ℕ} {Ω : Type*} (E : Ω → LSCMetric (Fin d → ℝ))
    (ξ : ℝ) (G : (Fin d → ℝ) → ℝ → ℕ → Space d → Ω → ℝ) (cE : ℝ → ℝ) (z : Fin d → ℝ) {r : ℝ}
    (hr : r ≤ 0) (m : ℕ) (a : Zd d) (i : Fin d) (neg : Bool) (ω : Ω) :
    fineEdgeNorm E ξ G cE z r m a i neg ω = ⊤ := by
  have hempty : {y : Fin d → ℝ | ‖y - latNode z r m a‖ < 2 * r * rscale m} = ∅ := by
    ext y
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
    have : 2 * r * rscale m ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (rscale_pos m).le
    exact this.trans (norm_nonneg _)
  unfold fineEdgeNorm
  rw [hempty]
  have htop : ∀ (D : ExtMetric (Fin d → ℝ)) (w : (Fin d → ℝ) → ℝ)
      (q : (Fin d → ℝ) × (Fin d → ℝ)), D.weightedDistOn w ∅ q = ⊤ := by
    intro D w q
    unfold ExtMetric.weightedDistOn
    rw [Set.image_empty]
    unfold HigherDimLQGMetric.weylDistOn
    refine iInf_eq_top.2 fun P => iInf_eq_top.2 fun _ => iInf_eq_top.2 fun _ =>
      iInf_eq_top.2 fun _ => iInf_eq_top.2 fun hS => ?_
    exact absurd (hS (left_mem_Icc.2 zero_le_one)) (notMem_empty _)
  rw [htop]
  exact ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top

/-- **An unguarded fine-edge moment bound is impossible.** -/
theorem not_fineEdgeMoments {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (E : Ω → LSCMetric (Fin d → ℝ)) (ξ : ℝ)
    (G : (Fin d → ℝ) → ℝ → ℕ → Space d → Ω → ℝ) (cE : ℝ → ℝ) {pm : ℝ} (hpm : 0 < pm)
    {Cm : ℝ≥0∞} (hCm : Cm ≠ ⊤) :
    ¬ ∀ z r m a i neg, (∫⁻ ω, fineEdgeNorm E ξ G cE z r m a i neg ω ^ pm ∂P) ≤ Cm := by
  intro h
  have h0 := h 0 0 0 0 0 false
  simp only [fineEdgeNorm_eq_top_of_nonpos E ξ G cE 0 le_rfl, ENNReal.top_rpow_of_pos hpm,
    lintegral_const, measure_univ, mul_one, top_le_iff] at h0
  exact hCm h0

/-- **Round 6's `PairSrcInputs` is uninhabited.** -/
theorem PairSrcInputs.elim {p : Assembly.Parameters} [NeZero p.d] {D E : Assembly.Rule p}
    {cD cE : ℝ → ℝ} (X : PairSrcInputs p D E cD cE) : False :=
  not_fineEdgeMoments S11.srcP _ _ _ _ X.hpm X.hCm X.hmomY

/-! ### The repair -/

/-- The fine edge label at positive radii, `0` otherwise. -/
def fineEdgeNormG {d : ℕ} {Ω : Type*} (E : Ω → LSCMetric (Fin d → ℝ)) (ξ : ℝ)
    (G : (Fin d → ℝ) → ℝ → ℕ → Space d → Ω → ℝ) (cE : ℝ → ℝ) :
    (Fin d → ℝ) → ℝ → ℕ → Zd d → Fin d → Bool → Ω → ℝ≥0∞ :=
  fun z r m a i neg ω => if 0 < r then fineEdgeNorm E ξ G cE z r m a i neg ω else 0

theorem ae_nonsingular_coreMenu_of_fineEdgeG {d : ℕ} [NeZero d] {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) (A : (Fin d → ℝ) → ℝ → Prop)
    (E : Ω → LSCMetric (Fin d → ℝ)) (ξ : ℝ) (G : (Fin d → ℝ) → ℝ → ℕ → Space d → Ω → ℝ)
    (cE : ℝ → ℝ) (hval : ∀ ω, Continuous (E ω).toExtMetric.val)
    (hGc : ∀ z r, A z r → ∀ n ω, Continuous fun x => G z r n x ω)
    {p : ℝ} (hp : 0 < p) (Cm : ℝ≥0∞) (hCm : Cm ≠ ⊤)
    (hYm : ∀ z r m a i neg, Measurable (fineEdgeNorm E ξ G cE z r m a i neg))
    (hmomY : ∀ z r, 0 < r → ∀ m a i neg,
      (∫⁻ ω, fineEdgeNorm E ξ G cE z r m a i neg ω ^ p ∂P) ≤ Cm) :
    ∀ z r, A z r → 0 < r → ∀ L : ℕ, ∀ q ∈ coreMenu z r L,
      ∀ᵐ ω ∂P, (E ω).toExtMetric.Nonsingular q := by
  intro z r hA hr L q hq
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hq
  let i : Fin d := ⟨0, NeZero.pos d⟩
  have hfin : ∀ᵐ ω ∂P, fineEdgeNorm E ξ G cE z r L a i false ω < ⊤ := by
    have hlt : (∫⁻ ω, fineEdgeNorm E ξ G cE z r L a i false ω ^ p ∂P) ≠ ⊤ :=
      ne_top_of_le_ne_top hCm (hmomY z r hr L a i false)
    have := ae_lt_top' ((hYm z r L a i false).pow_const p).aemeasurable hlt
    filter_upwards [this] with ω hω
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos hp] at hω
    exact lt_irrefl _ hω
  filter_upwards [hfin] with ω hω
  exact nonsingular_latNode_of_fineEdge E ξ G cE hr a i false (hval ω) (hGc z r hA L ω) hω

theorem meshCoreEventBound_of_literal_labels_onNG {d : ℕ} (hd : 3 ≤ d) [NeZero d] {Ω : Type}
    (A : (Fin d → ℝ) → ℝ → Prop) (hApos : ∀ z r, A z r → 0 < r)
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (h : Ω → Distribution d) (hh : Measurable h)
    (hsph : CoarseSphereAverageIncrementInput P W K h)
    (D E : Ω → LSCMetric (Fin d → ℝ))
    {ξ Q τ a C₀ Cprof : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (hτ : 0 < τ) (ha : 0 < a)
    (hdecay : (d : ℝ) - a * τ < 0) (hC₀ : 0 < C₀) (hCprof : 1 ≤ Cprof)
    (cD cE : ℝ → ℝ) (hcD : ∀ r, 0 < r → 0 < cD r) (hcE : ∀ r, 0 < r → 0 < cE r)
    (hprofE : ∀ s r : ℝ, 0 < s → s ≤ r → cE s / cE r ≤ C₀ * (s / r) ^ (ξ * Q - 1))
    (hprofR : ∀ r, 0 < r → ∀ ℓ : ℕ, cE (r * rscale (ℓ + 1)) / cD (r * rscale (ℓ + 1)) ≤
      Cprof * (cE r / cD r) * (2 : ℝ) ^ (2 * τ * ((ℓ : ℝ) + 1)))
    (hns : ∀ z r, A z r → 0 < r → ∀ L : ℕ, ∀ q ∈ coreMenu z r L,
      ∀ᵐ ω ∂P, (E ω).toExtMetric.Nonsingular q)
    (G : (Fin d → ℝ) → ℝ → ℕ → Space d → Ω → ℝ)
    (hGc : ∀ z r, A z r → ∀ n ω, Continuous fun x => G z r n x ω)
    (hGm : ∀ z r, A z r → ∀ n x, Measurable (G z r n x))
    (hGa : ∀ z r, A z r → ∀ n x, G z r n x =ᵐ[P] W (KernelBand.wnsPt K (r * rscale n) x))
    (hcont : ∀ z r, A z r → ∀ (m : Bool) n ω, Continuous ((fun x => Real.exp (-(ξ * G z r n x ω))) ∘
      (toSpace (cond m (E ω) (D ω)).toExtMetric).val))
    -- SV-14.10 for the fine edges: a uniform moment bound
    {p : ℝ} (hp : 0 < p) (Cm : ℝ≥0∞) (hCm : Cm ≠ ⊤)
    (hYm : ∀ z r m a i neg, Measurable (fineEdgeNorm E ξ G cE z r m a i neg))
    (hmomY : ∀ z r, 0 < r → ∀ m a i neg,
      (∫⁻ ω, fineEdgeNorm E ξ G cE z r m a i neg ω ^ p ∂P) ≤ Cm)
    -- SV-12.16: independence of the labels of separated sites, for every threshold
    (R : ℕ)
    (hind : ∀ T z r, A z r → ∀ m,
      SeparatedLabelIndependence P (fun b => (literalGood (fineEdgeNorm E ξ G cE) T z r m b)ᶜ) R ∧
      SeparatedLabelIndependence P
        (fun b => (niceEvent (literalGood (fineEdgeNorm E ξ G cE) T z r) m b)ᶜ) R)
    -- SV-14.10: inverse moments of the fine shell crossings
    (Cinv : ℝ≥0∞) (hCinv : Cinv ≠ ⊤) (Lm : ℕ)
    (hY : ∀ z r (hA : A z r) (m : Bool) ℓ v, AEMeasurable (fun ω =>
      (ENNReal.ofReal (cond m (cE (r * rscale (ℓ + 1))) (cD (r * rscale (ℓ + 1)))) /
        fineShellCrossing D E ξ (G z r) r m ℓ v ω (hcont z r hA m (ℓ + 1) ω)) ^ a) P)
    (hmom : ∀ z r (hA : A z r), 0 < r → ∀ ℓ, Lm ≤ ℓ → ∀ (m : Bool) v,
      (∫⁻ ω, (ENNReal.ofReal (cond m (cE (r * rscale (ℓ + 1))) (cD (r * rscale (ℓ + 1)))) /
        fineShellCrossing D E ξ (G z r) r m ℓ v ω (hcont z r hA m (ℓ + 1) ω)) ^ a ∂P) ≤ Cinv) :
    ∃ Cτ : ℝ, 0 < Cτ ∧ MeshCoreEventBoundOn A P D E rscale (fun ℓ => Cτ * (2 : ℝ) ^ (5 * τ * ℓ))
      (fun r => cE r / cD r)
      (fun z r ω => cD r * Real.exp (ξ * HigherDimLQGMetric.sphereAvg (h ω) r (coordEquiv d z))) := by
  classical
  -- Peierls constants
  set θ : ℝ≥0∞ := (2 * 3 ^ d)⁻¹ with hθdef
  have h3d : (3 : ℝ≥0∞) ^ d ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3dt : (3 : ℝ≥0∞) ^ d ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have hθ0 : θ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.mul_ne_top (by norm_num) h3dt)
  have hθ1 : θ ≤ 1 := by
    rw [hθdef]
    apply ENNReal.inv_le_one.mpr
    calc (1 : ℝ≥0∞) ≤ 2 := by norm_num
      _ ≤ 2 * 3 ^ d := le_mul_of_one_le_right' (one_le_pow₀ (by norm_num))
  have h3 : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹ := by
    rw [hθdef, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      mul_comm (2⁻¹ : ℝ≥0∞), ← mul_assoc, ENNReal.mul_inv_cancel h3d h3dt, one_mul]
  set ε : ℝ≥0∞ := θ ^ ((R + 1) ^ d) with hεdef
  have hε0 : ε ≠ 0 := pow_ne_zero _ hθ0
  have hεt : ε ≠ ⊤ := ENNReal.pow_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hθ1)
  set c13 : ℝ≥0∞ := 1 + 13 ^ d with hc13
  have hc13t : c13 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨by norm_num, ENNReal.pow_ne_top (by norm_num)⟩
  have hc130 : c13 ≠ 0 := by simp [hc13]
  set εg : ℝ≥0∞ := ε / c13 with hεg
  have hεg0 : 0 < εg := ENNReal.div_pos hε0 hc13t
  -- the deterministic good-edge threshold
  have hYGm : ∀ z r m a i neg, Measurable (fineEdgeNormG E ξ G cE z r m a i neg) := by
    intro z r m a i neg
    by_cases hr : 0 < r
    · have e : fineEdgeNormG E ξ G cE z r m a i neg = fineEdgeNorm E ξ G cE z r m a i neg := by
        funext ω
        simp [fineEdgeNormG, hr]
      rw [e]
      exact hYm z r m a i neg
    · have e : fineEdgeNormG E ξ G cE z r m a i neg = fun _ => 0 := by
        funext ω
        simp [fineEdgeNormG, hr]
      rw [e]
      exact measurable_const
  have hYGmom : ∀ z r m a i neg, (∫⁻ ω, fineEdgeNormG E ξ G cE z r m a i neg ω ^ p ∂P) ≤ Cm := by
    intro z r m a i neg
    by_cases hr : 0 < r
    · have e : ∀ ω, fineEdgeNormG E ξ G cE z r m a i neg ω =
          fineEdgeNorm E ξ G cE z r m a i neg ω := fun ω => by simp [fineEdgeNormG, hr]
      simp only [e]
      exact hmomY z r hr m a i neg
    · have e : ∀ ω, fineEdgeNormG E ξ G cE z r m a i neg ω = 0 := fun ω => by
        simp [fineEdgeNormG, hr]
      simp only [e, ENNReal.zero_rpow_of_pos hp, lintegral_zero]
      exact bot_le
  obtain ⟨T₀, hT00, hT0t, hT0⟩ := goodEdge_threshold_uniform P
    (ι := (Fin d → ℝ) × ℝ × ℕ × Zd d)
    (fun j => fineEdgeNormG E ξ G cE j.1 j.2.1 j.2.2.1 j.2.2.2) hp Cm hCm
    (fun j i neg => ((hYGm _ _ _ _ i neg).pow_const p).aemeasurable)
    (fun j i neg => hYGmom _ _ _ _ i neg) εg hεg0
  have hTpos : 0 < T₀.toReal := ENNReal.toReal_pos hT00 hT0t
  let Good := fun z r m b => literalGood (fineEdgeNormG E ξ G cE) T₀ z r m b
  have hGoodEq : ∀ z r, 0 < r → Good z r = literalGood (fineEdgeNorm E ξ G cE) T₀ z r := by
    intro z r hr
    funext m b
    ext ω
    show ω ∈ literalGood (fineEdgeNormG E ξ G cE) T₀ z r m b ↔
      ω ∈ literalGood (fineEdgeNorm E ξ G cE) T₀ z r m b
    simp only [literalGood, mem_ofPred_eq, fineEdgeNormG, hr, ↓reduceIte]
  have hgoodfail : ∀ z r m b, P (Good z r m b)ᶜ ≤ εg := by
    intro z r m b
    refine (measure_mono fun ω hω => ?_).trans (hT0 (z, r, m, b))
    intro hall
    exact hω (Or.inr hall)
  have hεG : ∀ z r m b, P (Good z r m b)ᶜ ≤ ε :=
    fun z r m b => (hgoodfail z r m b).trans (ENNReal.div_le_of_le_mul
      (le_mul_of_one_le_right' (by rw [hc13]; exact le_self_add)))
  have hεN : ∀ z r m b, P (niceEvent (Good z r) m b)ᶜ ≤ ε := by
    intro z r m b
    refine (niceEvent_failure_le P (Good z r) εg (hgoodfail z r) m b).trans (le_of_eq ?_)
    rw [← hc13, hεg, ENNReal.mul_div_cancel hc130 hc13t]
  exact meshCoreEventBound_of_steps_onN hd A P hW K h hh hsph D E hξ hQ hτ ha hdecay hTpos hC₀ hCprof
    cD cE hcD hcE hprofE hprofR hns G hGc hGm hGa hcont Good R 6 ε θ hθ1 le_rfl h3
    (fun z r m b => literalGood_measurable _ T₀ hYGm z r m b)
    (fun z r m b => niceEvent_measurable _ (literalGood_measurable _ T₀ hYGm z r) m b)
    hεG hεN
    (fun z r hA m => by
      rw [hGoodEq z r (hApos z r hA)]
      exact productBound_of_separated P _ R (hind T₀ z r hA m).1)
    (fun z r hA m => by
      rw [hGoodEq z r (hApos z r hA)]
      exact productBound_of_separated P _ R (hind T₀ z r hA m).2)
    (fun z r m b ω hω => literalGood_finiteRange _ T₀ z r m b ω hω)
    (fun z r m b ω hω => literalNice_finiteRange _ T₀ z r m b ω hω)
    (fun z r ω m b hω hnode b' hadj => by
      have hr : 0 < r := by
        have h1 := hnode.1
        have h2 := hnode.2
        linarith [norm_nonneg ((fun i => z i + r * latPt (rscale m) b i) - z)]
      exact literalGood_edge E ξ G cE hT0t hr (hcE _ (mul_pos hr (rscale_pos m))) ω (by rw [← hGoodEq z r hr]; exact hω) hnode
        b' hadj)
    Cinv hCinv Lm hY hmom

/-- `meshCoreEventBound_of_literal_labels_val` with the guarded fine-edge moments. -/
theorem meshCoreEventBound_of_literal_labels_valG {d : ℕ} (hd : 3 ≤ d) [NeZero d] {Ω : Type}
    (A : (Fin d → ℝ) → ℝ → Prop) (hApos : ∀ z r, A z r → 0 < r)
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (h : Ω → Distribution d) (hh : Measurable h)
    (hsph : CoarseSphereAverageIncrementInput P W K h)
    (D E : Ω → LSCMetric (Fin d → ℝ))
    {ξ Q τ a C₀ Cprof : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (hτ : 0 < τ) (ha : 0 < a)
    (hdecay : (d : ℝ) - a * τ < 0) (hC₀ : 0 < C₀) (hCprof : 1 ≤ Cprof)
    (cD cE : ℝ → ℝ) (hcD : ∀ r, 0 < r → 0 < cD r) (hcE : ∀ r, 0 < r → 0 < cE r)
    (hprofE : ∀ s r : ℝ, 0 < s → s ≤ r → cE s / cE r ≤ C₀ * (s / r) ^ (ξ * Q - 1))
    (hprofR : ∀ r, 0 < r → ∀ ℓ : ℕ, cE (r * rscale (ℓ + 1)) / cD (r * rscale (ℓ + 1)) ≤
      Cprof * (cE r / cD r) * (2 : ℝ) ^ (2 * τ * ((ℓ : ℝ) + 1)))
    (hval : ∀ ω, Continuous (E ω).toExtMetric.val)
    (G : (Fin d → ℝ) → ℝ → ℕ → Space d → Ω → ℝ)
    (hGc : ∀ z r, A z r → ∀ n ω, Continuous fun x => G z r n x ω)
    (hGm : ∀ z r, A z r → ∀ n x, Measurable (G z r n x))
    (hGa : ∀ z r, A z r → ∀ n x, G z r n x =ᵐ[P] W (KernelBand.wnsPt K (r * rscale n) x))
    (hcont : ∀ z r, A z r → ∀ (m : Bool) n ω, Continuous ((fun x => Real.exp (-(ξ * G z r n x ω))) ∘
      (toSpace (cond m (E ω) (D ω)).toExtMetric).val))
    {p : ℝ} (hp : 0 < p) (Cm : ℝ≥0∞) (hCm : Cm ≠ ⊤)
    (hYm : ∀ z r m a i neg, Measurable (fineEdgeNorm E ξ G cE z r m a i neg))
    (hmomY : ∀ z r, 0 < r → ∀ m a i neg,
      (∫⁻ ω, fineEdgeNorm E ξ G cE z r m a i neg ω ^ p ∂P) ≤ Cm)
    (R : ℕ)
    (hind : ∀ T z r, A z r → ∀ m,
      SeparatedLabelIndependence P (fun b => (literalGood (fineEdgeNorm E ξ G cE) T z r m b)ᶜ) R ∧
      SeparatedLabelIndependence P
        (fun b => (niceEvent (literalGood (fineEdgeNorm E ξ G cE) T z r) m b)ᶜ) R)
    (Cinv : ℝ≥0∞) (hCinv : Cinv ≠ ⊤) (Lm : ℕ)
    (hY : ∀ z r (hA : A z r) (m : Bool) ℓ v, AEMeasurable (fun ω =>
      (ENNReal.ofReal (cond m (cE (r * rscale (ℓ + 1))) (cD (r * rscale (ℓ + 1)))) /
        fineShellCrossing D E ξ (G z r) r m ℓ v ω (hcont z r hA m (ℓ + 1) ω)) ^ a) P)
    (hmom : ∀ z r (hA : A z r), 0 < r → ∀ ℓ, Lm ≤ ℓ → ∀ (m : Bool) v,
      (∫⁻ ω, (ENNReal.ofReal (cond m (cE (r * rscale (ℓ + 1))) (cD (r * rscale (ℓ + 1)))) /
        fineShellCrossing D E ξ (G z r) r m ℓ v ω (hcont z r hA m (ℓ + 1) ω)) ^ a ∂P) ≤ Cinv) :
    ∃ Cτ : ℝ, 0 < Cτ ∧ MeshCoreEventBoundOn A P D E rscale (fun ℓ => Cτ * (2 : ℝ) ^ (5 * τ * ℓ))
      (fun r => cE r / cD r)
      (fun z r ω => cD r * Real.exp (ξ * HigherDimLQGMetric.sphereAvg (h ω) r (coordEquiv d z))) :=
  meshCoreEventBound_of_literal_labels_onNG hd A hApos P hW K h hh hsph D E hξ hQ hτ ha hdecay hC₀
    hCprof cD cE hcD hcE hprofE hprofR
    (ae_nonsingular_coreMenu_of_fineEdgeG P A E ξ G cE hval hGc hp Cm hCm hYm hmomY)
    G hGc hGm hGa hcont hp Cm hCm hYm hmomY R hind Cinv hCinv Lm hY hmom

/-- `fullMixed_pinFree` with the guarded fine-edge moments. -/
theorem fullMixed_pinFreeG {d : ℕ} (hd : 3 ≤ d) [NeZero d] {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) (H : Ω → Distribution d) (hH : Measurable H)
    (hp : ∀ φ : Test d, (fun ω => H ω φ) =ᵐ[P] W (testNoiseVector K (smoothPinnedTest φ)))
    (D₀ E₀ : Ω → LSCMetric (Fin d → ℝ)) (lam : Ω → ℝ) (hlam : ∀ ω, 0 < lam ω)
    (hvalD : ∀ ω, Continuous (D₀ ω).toExtMetric.val)
    (hvalE : ∀ ω, Continuous (E₀ ω).toExtMetric.val)
    {ξ Q τ a C₀ Cprof : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (hτ : 0 < τ) (hτ5 : τ < 1 / 5)
    (ha : 0 < a) (hdecay : (d : ℝ) - a * τ < 0) (hC₀ : 0 < C₀) (hCprof : 1 ≤ Cprof)
    (cD cE : ℝ → ℝ) (hcD : ∀ r, 0 < r → 0 < cD r) (hcE : ∀ r, 0 < r → 0 < cE r)
    (hprofE : ∀ s r : ℝ, 0 < s → s ≤ r → cE s / cE r ≤ C₀ * (s / r) ^ (ξ * Q - 1))
    (hprofR : ∀ r, 0 < r → ∀ ℓ : ℕ, cE (r * rscale (ℓ + 1)) / cD (r * rscale (ℓ + 1)) ≤
      Cprof * (cE r / cD r) * (2 : ℝ) ^ (2 * τ * ((ℓ : ℝ) + 1)))
    (G : (Fin d → ℝ) → ℝ → ℕ → Space d → Ω → ℝ)
    (hGc : ∀ z r, RatDyadic z r → ∀ n ω, Continuous fun x => G z r n x ω)
    (hGm : ∀ z r, RatDyadic z r → ∀ n x, Measurable (G z r n x))
    (hGa : ∀ z r, RatDyadic z r → ∀ n x,
      G z r n x =ᵐ[P] W (KernelBand.wnsPt K (r * rscale n) x))
    {pm : ℝ} (hpm : 0 < pm) (Cm : ℝ≥0∞) (hCm : Cm ≠ ⊤)
    (hYm : ∀ z r m b i neg, Measurable
      (fineEdgeNorm (fun ω => (E₀ ω).scaleR (hlam ω)) ξ G cE z r m b i neg))
    (hmomY : ∀ z r, 0 < r → ∀ m b i neg, (∫⁻ ω,
      fineEdgeNorm (fun ω => (E₀ ω).scaleR (hlam ω)) ξ G cE z r m b i neg ω ^ pm ∂P) ≤ Cm)
    (R : ℕ)
    (hind : ∀ T z r, RatDyadic z r → ∀ m,
      SeparatedLabelIndependence P (fun b => (literalGood
        (fineEdgeNorm (fun ω => (E₀ ω).scaleR (hlam ω)) ξ G cE) T z r m b)ᶜ) R ∧
      SeparatedLabelIndependence P (fun b => (niceEvent (literalGood
        (fineEdgeNorm (fun ω => (E₀ ω).scaleR (hlam ω)) ξ G cE) T z r) m b)ᶜ) R)
    (Cinv : ℝ≥0∞) (hCinv : Cinv ≠ ⊤) (Lm : ℕ)
    (hY : ∀ z r, RatDyadic z r → ∀ (m : Bool) ℓ v, AEMeasurable (fun ω =>
      (ENNReal.ofReal (cond m (cE (r * rscale (ℓ + 1))) (cD (r * rscale (ℓ + 1)))) /
        shellCrossOpt (toSpace (cond m ((E₀ ω).scaleR (hlam ω))
          ((D₀ ω).scaleR (hlam ω))).toExtMetric) ξ (fun x => G z r (ℓ + 1) x ω) r ℓ v) ^ a) P)
    (hmom : ∀ z r, RatDyadic z r → 0 < r → ∀ ℓ, Lm ≤ ℓ → ∀ (m : Bool) v, (∫⁻ ω,
      (ENNReal.ofReal (cond m (cE (r * rscale (ℓ + 1))) (cD (r * rscale (ℓ + 1)))) /
        shellCrossOpt (toSpace (cond m ((E₀ ω).scaleR (hlam ω))
          ((D₀ ω).scaleR (hlam ω))).toExtMetric) ξ (fun x => G z r (ℓ + 1) x ω) r ℓ v) ^ a ∂P) ≤
        Cinv)
    (hinv : DInverseCrossingInput P (fun ω => (D₀ ω).scaleR (hlam ω))
      (fun z r ω => cD r * Real.exp (ξ * HigherDimLQGMetric.sphereAvg (H ω) r (coordEquiv d z)))) :
    FullMixedEventBoundOn RatDyadic P D₀ E₀ (fun r => cE r / cD r) := by
  have hsph : CoarseSphereAverageIncrementInput P W K H :=
    Bridges.CoarseSphereAverageIncrementInput_holds (by omega) hW K hH hp
  have hcont : ∀ z r, RatDyadic z r → ∀ (m : Bool) n ω,
      Continuous ((fun x => Real.exp (-(ξ * G z r n x ω))) ∘
        (toSpace (cond m ((E₀ ω).scaleR (hlam ω)) ((D₀ ω).scaleR (hlam ω))).toExtMetric).val) := by
    intro z r hA m n ω
    have hv : Continuous
        (toSpace (cond m ((E₀ ω).scaleR (hlam ω)) ((D₀ ω).scaleR (hlam ω))).toExtMetric).val := by
      cases m
      · show Continuous (toSpace ((D₀ ω).toExtMetric.scaleR (hlam ω))).val
        exact continuous_val_toSpace _
          (ExtMetric.continuous_val_scaleR (D := (D₀ ω).toExtMetric) (hlam ω) (hvalD ω))
      · show Continuous (toSpace ((E₀ ω).toExtMetric.scaleR (hlam ω))).val
        exact continuous_val_toSpace _
          (ExtMetric.continuous_val_scaleR (D := (E₀ ω).toExtMetric) (hlam ω) (hvalE ω))
    exact (Real.continuous_exp.comp ((hGc z r hA n ω).const_mul ξ).neg).comp hv
  have hvalE' : ∀ ω, Continuous ((E₀ ω).scaleR (hlam ω)).toExtMetric.val := fun ω => by
    show Continuous ((E₀ ω).toExtMetric.scaleR (hlam ω)).val
    exact ExtMetric.continuous_val_scaleR (D := (E₀ ω).toExtMetric) (hlam ω) (hvalE ω)
  have hY' : ∀ z r (hA : RatDyadic z r) (m : Bool) ℓ v, AEMeasurable (fun ω =>
      (ENNReal.ofReal (cond m (cE (r * rscale (ℓ + 1))) (cD (r * rscale (ℓ + 1)))) /
        fineShellCrossing (fun ω => (D₀ ω).scaleR (hlam ω)) (fun ω => (E₀ ω).scaleR (hlam ω)) ξ
          (G z r) r m ℓ v ω (hcont z r hA m (ℓ + 1) ω)) ^ a) P := by
    intro z r hA m ℓ v
    simp_rw [fineShellCrossing_eq_opt]
    exact hY z r hA m ℓ v
  have hmom' : ∀ z r (hA : RatDyadic z r), 0 < r → ∀ ℓ, Lm ≤ ℓ → ∀ (m : Bool) v, (∫⁻ ω,
      (ENNReal.ofReal (cond m (cE (r * rscale (ℓ + 1))) (cD (r * rscale (ℓ + 1)))) /
        fineShellCrossing (fun ω => (D₀ ω).scaleR (hlam ω)) (fun ω => (E₀ ω).scaleR (hlam ω)) ξ
          (G z r) r m ℓ v ω (hcont z r hA m (ℓ + 1) ω)) ^ a ∂P) ≤ Cinv := by
    intro z r hA hr ℓ hℓ m v
    simp_rw [fineShellCrossing_eq_opt]
    exact hmom z r hA hr ℓ hℓ m v
  obtain ⟨Cτ, hCτ, hmesh⟩ := meshCoreEventBound_of_literal_labels_valG hd RatDyadic
    (fun _ _ hA => ratDyadic_pos hA) P hW K H hH hsph
    (fun ω => (D₀ ω).scaleR (hlam ω)) (fun ω => (E₀ ω).scaleR (hlam ω))
    hξ hQ hτ ha hdecay hC₀ hCprof cD cE hcD hcE hprofE hprofR hvalE' G hGc hGm hGa hcont hpm Cm hCm
    hYm hmomY R hind Cinv hCinv Lm hY' hmom'
  have hfull := fullMixedEventBoundOn_of_mesh P (by omega) RatDyadic
    (fun ω => (D₀ ω).scaleR (hlam ω)) (fun ω => (E₀ ω).scaleR (hlam ω)) hCτ hτ5
    (fun r => cE r / cD r) _ (fun r hr => div_pos (hcE r hr) (hcD r hr))
    (fun z r ω hr => mul_pos (hcD r hr) (Real.exp_pos _)) hmesh hinv
  exact FullMixedEventBoundOn.of_scaleR lam hlam hfull

end PositiveQMetric.S14

namespace PositiveQMetric.S14

open S11 Bridges Interfaces Assembly

variable {p : Parameters}

/-- **`PairSrcInputs` with the guarded fine-edge moments** (the bound at `r > 0` only). -/
structure PairSrcInputsG (p : Parameters) [NeZero p.d] (D E : Rule p) (cD cE : ℝ → ℝ) where
  Q : ℝ
  τ : ℝ
  a : ℝ
  C₀ : ℝ
  Cprof : ℝ
  hQ : 0 < Q
  hτ : 0 < τ
  hτ5 : τ < 1 / 5
  ha : 0 < a
  hdecay : (p.d : ℝ) - a * τ < 0
  hC₀ : 0 < C₀
  hCprof : 1 ≤ Cprof
  hprofE : ∀ s r : ℝ, 0 < s → s ≤ r → cE s / cE r ≤ C₀ * (s / r) ^ (p.ξ.1 * Q - 1)
  hprofR : ∀ r, 0 < r → ∀ ℓ : ℕ, cE (r * rscale (ℓ + 1)) / cD (r * rscale (ℓ + 1)) ≤
    Cprof * (cE r / cD r) * (2 : ℝ) ^ (2 * τ * ((ℓ : ℝ) + 1))
  pm : ℝ
  hpm : 0 < pm
  Cm : ℝ≥0∞
  hCm : Cm ≠ ⊤
  hYm : ∀ z r m b i neg, Measurable
    (fineEdgeNorm (ruleVerPF E) p.ξ.1 (srcPairG p.d) cE z r m b i neg)
  hmomY : ∀ z r, 0 < r → ∀ m b i neg, (∫⁻ ω, fineEdgeNorm (ruleVerPF E) p.ξ.1 (srcPairG p.d) cE
    z r m b i neg ω ^ pm ∂srcP) ≤ Cm
  R : ℕ
  hind : ∀ T z r, RatDyadic z r → ∀ m,
    SeparatedLabelIndependence srcP (fun b => (literalGood
      (fineEdgeNorm (ruleVerPF E) p.ξ.1 (srcPairG p.d) cE) T z r m b)ᶜ) R ∧
    SeparatedLabelIndependence srcP (fun b => (niceEvent (literalGood
      (fineEdgeNorm (ruleVerPF E) p.ξ.1 (srcPairG p.d) cE) T z r) m b)ᶜ) R
  Cinv : ℝ≥0∞
  hCinv : Cinv ≠ ⊤
  Lm : ℕ
  hY : ∀ z r, RatDyadic z r → ∀ (m : Bool) ℓ v, AEMeasurable (fun ω =>
    (ENNReal.ofReal (cond m (cE (r * rscale (ℓ + 1))) (cD (r * rscale (ℓ + 1)))) /
      shellCrossOpt (toSpace (cond m (ruleVerPF E ω) (ruleVerPF D ω)).toExtMetric) p.ξ.1
        (fun x => srcPairG p.d z r (ℓ + 1) x ω) r ℓ v) ^ a) srcP
  hmom : ∀ z r, RatDyadic z r → 0 < r → ∀ ℓ, Lm ≤ ℓ → ∀ (m : Bool) v, (∫⁻ ω,
    (ENNReal.ofReal (cond m (cE (r * rscale (ℓ + 1))) (cD (r * rscale (ℓ + 1)))) /
      shellCrossOpt (toSpace (cond m (ruleVerPF E ω) (ruleVerPF D ω)).toExtMetric) p.ξ.1
        (fun x => srcPairG p.d z r (ℓ + 1) x ω) r ℓ v) ^ a ∂srcP) ≤ Cinv
  hinv : DInverseCrossingInput srcP (ruleVerPF D)
    (fun z r ω => cD r * Real.exp (p.ξ.1 *
      HigherDimLQGMetric.sphereAvg (S11.srcH p.d ω) r (coordEquiv p.d z)))

theorem PairSrcInputsG.fullMixed_law [NeZero p.d] {D E : Rule p} (hBD : BallsAE p D)
    (hBE : BallsAE p E) {cD cE : ℝ → ℝ} (hcD : ∀ r, 0 < r → 0 < cD r)
    (hcE : ∀ r, 0 < r → 0 < cE r) (X : PairSrcInputsG p D E cD cE) :
    FullMixedEventBoundOn RatDyadic (i11Law p) (fun h => LSCMetric.toFin (D h))
      (fun h => LSCMetric.toFin (E h)) (fun r => cE r / cD r) := by
  have h0 := fullMixed_pinFreeG p.dimension srcP (srcW_spec p.d) (srcKernel p.d) (S11.srcH p.d)
    (S11.srcH_measurable p.d) (S11.srcH_pairing p.d) (ruleVer D) (ruleVer E)
    (pinFactor p (S11.srcH p.d)) (pinFactor_pos p (S11.srcH p.d))
    (continuous_val_ruleVer_of_balls hBD) (continuous_val_ruleVer_of_balls hBE) p.ξ.2 X.hQ X.hτ
    X.hτ5 X.ha X.hdecay X.hC₀ X.hCprof cD cE hcD hcE X.hprofE X.hprofR (srcPairG p.d)
    (fun z r hA n => (srcPairG_spec p.d z (ratDyadic_pos hA) n).1)
    (fun z r hA n => (srcPairG_spec p.d z (ratDyadic_pos hA) n).2.1)
    (fun z r hA n => (srcPairG_spec p.d z (ratDyadic_pos hA) n).2.2)
    X.hpm X.Cm X.hCm X.hYm X.hmomY X.R X.hind X.Cinv X.hCinv X.Lm X.hY X.hmom X.hinv
  have hver : ∀ᵐ ω ∂srcP, ruleVer D ω = LSCMetric.toFin (D (srcField p.d ω)) ∧
      ruleVer E ω = LSCMetric.toFin (E (srcField p.d ω)) := by
    filter_upwards [ruleVer_ae_of_balls hBD, ruleVer_ae_of_balls hBE] with ω h1 h2
    exact ⟨h1, h2⟩
  have h1 := h0.congr_ae hver
  have h2 := fullMixed_map_of_measurableGraph srcP (srcField_measurable p.d)
    (measurableSet_graph_distribution (srcField_measurable p.d))
    (D := fun g => LSCMetric.toFin (D g)) (E := fun g => LSCMetric.toFin (E g)) h1
  have hlaw : srcP.map (srcField p.d) = i11Law p := srcField_law p
  rw [hlaw] at h2
  exact h2

/-- **ASM-5's field 4 from the transfer bundle and `PairSrcInputs` alone** (no field 5). -/
theorem asm5_pairMixedBound_of_srcG (p : Parameters) [NeZero p.d] (H : XferS11Inputs p)
    (hin : ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
      ∃ cD cE : ℝ → ℝ, (∀ r, 0 < r → 0 < cD r) ∧ (∀ r, 0 < r → 0 < cE r) ∧
        Nonempty (PairSrcInputsG p D E cD cE) ∧ Nonempty (PairSrcInputsG p E D cE cD)) :
    S01.ASM5PairMixedBoundInput p := by
  intro D E hD hDpre hE hEpre
  obtain ⟨cD, cE, hcD, hcE, ⟨X⟩, ⟨Y⟩⟩ := hin D E hD hDpre hE hEpre
  exact ⟨cD, cE, hcD, hcE,
    X.fullMixed_law (ballsAE_of_canonical H hD) (ballsAE_of_canonical H hE) hcD hcE,
    Y.fullMixed_law (ballsAE_of_canonical H hE) (ballsAE_of_canonical H hD) hcE hcD⟩

/-- The same from the retyped bundle `XferS11InputsA` (plan of record, ruling Q27). -/
theorem asm5_pairMixedBound_of_srcAG (p : Parameters) [NeZero p.d] (H : XferS11InputsA p)
    (hin : ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
      ∃ cD cE : ℝ → ℝ, (∀ r, 0 < r → 0 < cD r) ∧ (∀ r, 0 < r → 0 < cE r) ∧
        Nonempty (PairSrcInputsG p D E cD cE) ∧ Nonempty (PairSrcInputsG p E D cE cD)) :
    S01.ASM5PairMixedBoundInput p := by
  intro D E hD hDpre hE hEpre
  obtain ⟨cD, cE, hcD, hcE, ⟨X⟩, ⟨Y⟩⟩ := hin D E hD hDpre hE hEpre
  exact ⟨cD, cE, hcD, hcE,
    X.fullMixed_law (ballsAE_of_canonicalA H hD) (ballsAE_of_canonicalA H hE) hcD hcE,
    Y.fullMixed_law (ballsAE_of_canonicalA H hE) (ballsAE_of_canonicalA H hD) hcE hcD⟩

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.fineEdgeNorm_eq_top_of_nonpos
#print axioms PositiveQMetric.S14.not_fineEdgeMoments
#print axioms PositiveQMetric.S14.PairSrcInputs.elim
#print axioms PositiveQMetric.S14.meshCoreEventBound_of_literal_labels_onNG
#print axioms PositiveQMetric.S14.meshCoreEventBound_of_literal_labels_valG
#print axioms PositiveQMetric.S14.fullMixed_pinFreeG
#print axioms PositiveQMetric.S14.PairSrcInputsG.fullMixed_law
#print axioms PositiveQMetric.S14.asm5_pairMixedBound_of_srcG
#print axioms PositiveQMetric.S14.asm5_pairMixedBound_of_srcAG
