import PositiveQMetric.S21.T131M
import PositiveQMetric.S19.Rescaling
import PositiveQMetric.Bridges.F0.Common
import PositiveQMetric.S09.R7FieldOne
import GMCTilings.GMC.BallNeg
import PositiveQMetric.S08.ClipSrcAPinned
import PositiveQMetric.S08.ClipT131MAllClips
import PositiveQMetric.S12.PrelimitWeyl

/-!
# P1-T131MBridge: real cutoffs for `T131MPrelimitCoreMoments` by exact scaling (finishing plan, field 2)

`T131MPrelimitCoreMoments p` (`S21/T131M.lean`) asks moments of the buffered clipped cores of the
normalized LFPP metric `prelimitMetric p s h` at **every** small real cutoff `s`, under `normLGFLaw`.
The §8 chain (`S08/Clip*.lean`, `s08_clip_srcModel_pinned`) is at **dyadic** cutoffs `2^{-N}` only.

The finishing plan's route for this step (field oscillation between `s` and `2^{-N}`, then the
core-excess comparison) does not give uniform moments: `sup_K |h_s - h_{2^{-N}}|` grows like `√N`
(the paper's own (2.15) and its remark after Lemma 2.7: "This argument does not give bounded-factor
comparisons of quantiles"), and a random comparison constant `C` turns the core's `ε` into the random
`ε / C²`. This file does the step the paper's way (Lemma 2.7, "uniformly over bounded fractional parts
of the cutoff", by the exact split): **exact scaling in law**. For `s = λ 2^{-N}` with `λ ∈ [1/2, 1]`,

`D_h^s(u, v) = λ e^{ξ h_λ(0)} D^{2^{-N}}_{T_λ h}(u/λ, v/λ)`,  `T_λ h = h(λ·) − h_λ(0)` (law of `h`),

(`Bridges.lfppDistanceIn_affine`, `s19_map_normalizedDilation`), so the real-cutoff core is the dyadic
core of the **dilated** metric `(u, v) ↦ D_N(u/λ, v/λ)` (equivalently: the dyadic core of the clipped
template scaled by `1/λ ∈ [1, 2]`), times `(a_N / a_s) λ e^{ξ h_λ(0)}`, whose moments are bounded by
Theorem 11.1(1) and the Gaussian law of `h_λ(0)`.

Contents:
* deterministic: `t131mb_csi_le_mul`, `t131mb_codeSetDist_le_mul`, `t131mb_codeLen_le_mul`,
  `t131mb_isLipCode_of_le_mul`, **`t131mb_localCoreExcess_le`** (two-sided comparison
  `ρ ≤ a ρ'`, `ρ' ≤ b ρ` ⇒ `core ρ ε ≤ a · core ρ' (ε/(ab))`; the plan's lemma is `a = b = C`),
  `t131mb_localCoreExcess_le_const_mul` (constant factors: no change of `ε`);
* `t131mDilCore`: the dyadic core of the dilated metric; `t131mb_normalizedLFPP_dilate` (exact
  identity); `t131mb_prelimitCore_le_dilCore`, `t131mb_dilCore_le_prelimitCore` (pathwise, both ways);
* the named input in the target's own form **`T131MDyadicDilatedPrelimitMoments p`** (dyadic cutoffs,
  the pinned law, every clip with `8R ≥ 63`, uniformly over `λ ∈ [1/2, 1]`) and
  **`t131m_dyadicMoments_iff`**: given `0 < Q p` it is EQUIVALENT to `T131MPrelimitCoreMoments p`;
* dilation and Weyl comparison on arbitrary sets: `t131mb_csi_comp`, `t131mb_localCoreExcess_comp_le`,
  `t131mb_csi_weighted_le`, `t131mb_le_csi_weighted`, `t131mb_lfppDistance_addFun_eq`;
* fine to pinned: `t131mSrcDilCore` (§8's fine-model core on the region scaled by `λ⁻¹`; at `λ = 1` it
  is `t131mBufCore (s08PrelimitMetric …)`, `t131mSrcDilCore_one`), the pathwise bound
  `t131mb_dilCore_src_le` (factor `a_N⁻¹ e^{ξ Z⁺}`, coefficient `ε e^{-2ξ Z⁺}`), and the random-depth
  moment lemma `t131mb_randomDepth_moments`;
* the source-form input **`T131MSrcDilatedCoreOn p S`** (§8's explicit-depth output shape, pinned units,
  dilated templates, clips in `S`), `T131MSrcDilatedCoreInput p` (all clips), and
  **`t131m_prelimitCoreMoments_of_src`** / **`t131m_prelimitCoreMoments_of_srcParts`** (off the
  near-face clips and on them): `0 < Q p` and that input give `T131MPrelimitCoreMoments p`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric S15 S11 Interfaces

/-! ## Deterministic comparison of intrinsic core excesses -/

section CoreCompare

variable {d : ℕ}

/-- The constrained speed infimum is monotone and homogeneous in the distance function. -/
theorem t131mb_csi_le_mul {X : Type*} {ρ ρ' : X → X → ℝ≥0∞} {a : ℝ≥0} (ha : 0 < a)
    (h : ∀ x y, ρ x y ≤ (a : ℝ≥0∞) * ρ' x y) (K : Set X) (x y : X) :
    Appendix.constrainedSpeedInf ρ K x y ≤ (a : ℝ≥0∞) * Appendix.constrainedSpeedInf ρ' K x y := by
  have ha0 : (a : ℝ≥0∞) ≠ 0 := by simpa using ha.ne'
  have key : Appendix.constrainedSpeedInf ρ K x y / (a : ℝ≥0∞) ≤
      Appendix.constrainedSpeedInf ρ' K x y := by
    unfold Appendix.constrainedSpeedInf
    refine le_iInf fun c => le_iInf fun P => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun hl => ?_
    rw [ENNReal.div_le_iff ha0 ENNReal.coe_ne_top]
    have hP : ∀ s t, ρ (P s) (P t) ≤ ((a * c : ℝ≥0) : ℝ≥0∞) * edist s t := by
      intro s t
      calc ρ (P s) (P t) ≤ (a : ℝ≥0∞) * ρ' (P s) (P t) := h _ _
        _ ≤ (a : ℝ≥0∞) * ((c : ℝ≥0∞) * edist s t) := by gcongr; exact hl s t
        _ = ((a * c : ℝ≥0) : ℝ≥0∞) * edist s t := by push_cast; ring
    have hle : (⨅ (c' : ℝ≥0) (P' : unitInterval → K) (_ : (P' 0 : X) = x) (_ : (P' 1 : X) = y)
        (_ : ∀ s t, ρ (P' s) (P' t) ≤ (c' : ℝ≥0∞) * edist s t), (c' : ℝ≥0∞)) ≤
        ((a * c : ℝ≥0) : ℝ≥0∞) := by
      refine iInf_le_of_le (a * c) ?_
      refine iInf_le_of_le P ?_
      refine iInf_le_of_le h0 ?_
      refine iInf_le_of_le h1 ?_
      exact iInf_le_of_le hP le_rfl
    refine hle.trans (le_of_eq ?_)
    push_cast
    ring
  rw [ENNReal.div_le_iff ha0 ENNReal.coe_ne_top] at key
  rwa [mul_comm]

/-- The constrained set distance of two codes under a pointwise comparison. -/
theorem t131mb_codeSetDist_le_mul {ρ ρ' : Space d → Space d → ℝ≥0∞} {a : ℝ≥0} (ha : 0 < a)
    (h : ∀ x y, ρ x y ≤ (a : ℝ≥0∞) * ρ' x y) (K : Set (Space d)) (P Q : CurveCode d) :
    codeSetDist ρ K P Q ≤ (a : ℝ≥0∞) * codeSetDist ρ' K P Q := by
  unfold codeSetDist
  rw [ENNReal.mul_iInf_of_ne (by simpa using ha.ne') ENNReal.coe_ne_top]
  exact iInf_mono fun uv => t131mb_csi_le_mul ha h K _ _

/-- The length of a code under a pointwise comparison. -/
theorem t131mb_codeLen_le_mul {ρ ρ' : Space d → Space d → ℝ≥0∞} {b : ℝ≥0}
    (h : ∀ x y, ρ' x y ≤ (b : ℝ≥0∞) * ρ x y) (P : CurveCode d) :
    codeLen ρ' P ≤ (b : ℝ≥0∞) * codeLen ρ P := by
  unfold codeLen
  rw [← HigherDimLQGMetric.curveLengthWith_const_mul]
  exact HigherDimLQGMetric.curveLengthWith_mono fun u v _ _ _ => h _ _

/-- Speed bounds transfer under a pointwise comparison (with a rounded-up constant). -/
theorem t131mb_isLipCode_of_le_mul {ρ ρ' : Space d → Space d → ℝ≥0∞} {b : ℝ≥0}
    (h : ∀ x y, ρ' x y ≤ (b : ℝ≥0∞) * ρ x y) {M : ℕ} {P : CurveCode d} (hP : IsLipCode ρ M P) :
    IsLipCode ρ' ⌈b * (M : ℝ≥0)⌉₊ P := by
  intro s t
  have hc : ((b : ℝ≥0∞) * (M : ℝ≥0∞)) ≤ ((⌈b * (M : ℝ≥0)⌉₊ : ℕ) : ℝ≥0∞) := by
    have h1 : b * (M : ℝ≥0) ≤ ((⌈b * (M : ℝ≥0)⌉₊ : ℕ) : ℝ≥0) := Nat.le_ceil _
    have h2 : ((b * (M : ℝ≥0) : ℝ≥0) : ℝ≥0∞) ≤ (((⌈b * (M : ℝ≥0)⌉₊ : ℕ) : ℝ≥0) : ℝ≥0∞) :=
      ENNReal.coe_le_coe.mpr h1
    simpa using h2
  calc ρ' (P s) (P t) ≤ (b : ℝ≥0∞) * ρ (P s) (P t) := h _ _
    _ ≤ (b : ℝ≥0∞) * ((M : ℝ≥0∞) * edist s t) := by gcongr; exact hP s t
    _ = ((b : ℝ≥0∞) * (M : ℝ≥0∞)) * edist s t := by ring
    _ ≤ _ := by gcongr

/-- `a · ofReal (ε / (a b)) · b ≤ ofReal ε` for positive `a, b` and any real `ε`. -/
theorem t131mb_coef_le {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) (ε : ℝ) :
    (a : ℝ≥0∞) * ENNReal.ofReal (ε / ((a : ℝ) * (b : ℝ))) * (b : ℝ≥0∞) ≤ ENNReal.ofReal ε := by
  have ha' : (0 : ℝ) < a := ha
  have hb' : (0 : ℝ) < b := hb
  rcases le_or_gt ε 0 with hε | hε
  · have : ENNReal.ofReal (ε / ((a : ℝ) * (b : ℝ))) = 0 :=
      ENNReal.ofReal_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg hε (by positivity))
    rw [this, mul_zero, zero_mul]
    exact bot_le
  · have e1 : (a : ℝ≥0∞) = ENNReal.ofReal (a : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
    have e2 : (b : ℝ≥0∞) = ENNReal.ofReal (b : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
    rw [e1, e2, ← ENNReal.ofReal_mul ha'.le, ← ENNReal.ofReal_mul (by positivity)]
    apply le_of_eq
    congr 1
    field_simp

/-- **Two-sided comparison of intrinsic core excesses.** If `ρ ≤ a ρ'` and `ρ' ≤ b ρ`, then
`core(ρ, ε) ≤ a · core(ρ', ε / (a b))`: set distances grow by at most `a`, lengths shrink by at most
`b`, and speed bounds transfer. The plan's form is `a = b = C` (`ε / C²`). -/
theorem t131mb_localCoreExcess_le {ρ ρ' : Space d → Space d → ℝ≥0∞} {a b : ℝ≥0}
    (ha : 0 < a) (hb : 0 < b) (hA : ∀ x y, ρ x y ≤ (a : ℝ≥0∞) * ρ' x y)
    (hB : ∀ x y, ρ' x y ≤ (b : ℝ≥0∞) * ρ x y) (K hole outer : Set (Space d)) (ε s : ℝ) :
    localCoreExcess ρ K hole outer ε s ≤
      (a : ℝ≥0∞) * localCoreExcess ρ' K hole outer (ε / ((a : ℝ) * (b : ℝ))) s := by
  refine iSup₂_le fun x hx => ?_
  obtain ⟨⟨P, Q⟩, M⟩ := x
  obtain ⟨hP, hQ, hPl, hQl⟩ := hx
  have hadm : AdmissiblePair ρ' K hole outer ((P, Q), ⌈b * (M : ℝ≥0)⌉₊) :=
    ⟨hP, hQ, t131mb_isLipCode_of_le_mul hB hPl, t131mb_isLipCode_of_le_mul hB hQl⟩
  refine le_trans ?_ (mul_le_mul' le_rfl (le_iSup₂_of_le (((P, Q), ⌈b * (M : ℝ≥0)⌉₊) :
    (CurveCode d × CurveCode d) × ℕ) hadm le_rfl))
  change (codeSetDist ρ K P Q - ENNReal.ofReal ε * (codeLen ρ P + codeLen ρ Q)) /
      ENNReal.ofReal s ≤ (a : ℝ≥0∞) * ((codeSetDist ρ' K P Q -
        ENNReal.ofReal (ε / ((a : ℝ) * (b : ℝ))) * (codeLen ρ' P + codeLen ρ' Q)) /
          ENNReal.ofReal s)
  rw [← mul_div_assoc]
  gcongr ?_ / _
  rw [ENNReal.mul_sub (fun _ _ => ENNReal.coe_ne_top)]
  refine tsub_le_tsub (t131mb_codeSetDist_le_mul ha hA K P Q) ?_
  have hL : codeLen ρ' P + codeLen ρ' Q ≤ (b : ℝ≥0∞) * (codeLen ρ P + codeLen ρ Q) := by
    rw [mul_add]
    exact add_le_add (t131mb_codeLen_le_mul hB P) (t131mb_codeLen_le_mul hB Q)
  calc (a : ℝ≥0∞) * (ENNReal.ofReal (ε / ((a : ℝ) * (b : ℝ))) * (codeLen ρ' P + codeLen ρ' Q))
      ≤ (a : ℝ≥0∞) * (ENNReal.ofReal (ε / ((a : ℝ) * (b : ℝ))) *
          ((b : ℝ≥0∞) * (codeLen ρ P + codeLen ρ Q))) := by gcongr
    _ = ((a : ℝ≥0∞) * ENNReal.ofReal (ε / ((a : ℝ) * (b : ℝ))) * (b : ℝ≥0∞)) *
          (codeLen ρ P + codeLen ρ Q) := by ring
    _ ≤ ENNReal.ofReal ε * (codeLen ρ P + codeLen ρ Q) := by
          gcongr
          exact t131mb_coef_le ha hb ε

/-- The plan's form: `ρ ≤ C ρ'` and `ρ' ≤ C ρ` give `core(ρ, ε) ≤ C · core(ρ', ε / C²)`. -/
theorem t131mb_localCoreExcess_le_sym {ρ ρ' : Space d → Space d → ℝ≥0∞} {C : ℝ≥0} (hC : 0 < C)
    (hA : ∀ x y, ρ x y ≤ (C : ℝ≥0∞) * ρ' x y) (hB : ∀ x y, ρ' x y ≤ (C : ℝ≥0∞) * ρ x y)
    (K hole outer : Set (Space d)) (ε s : ℝ) :
    localCoreExcess ρ K hole outer ε s ≤
      (C : ℝ≥0∞) * localCoreExcess ρ' K hole outer (ε / (C : ℝ) ^ 2) s := by
  have h := t131mb_localCoreExcess_le hC hC hA hB K hole outer ε s
  rwa [← sq] at h

/-- **Constant factors.** If `ρ = k ρ'` pointwise with `k > 0`, the core scales by `k` with the same
`ε` (no change of the relative coefficient). -/
theorem t131mb_localCoreExcess_le_const_mul {ρ ρ' : Space d → Space d → ℝ≥0∞} {k : ℝ≥0}
    (hk : 0 < k) (h : ∀ x y, ρ x y = (k : ℝ≥0∞) * ρ' x y) (K hole outer : Set (Space d))
    (ε s : ℝ) :
    localCoreExcess ρ K hole outer ε s ≤ (k : ℝ≥0∞) * localCoreExcess ρ' K hole outer ε s := by
  have hk0 : (k : ℝ≥0∞) ≠ 0 := by simpa using hk.ne'
  have hB : ∀ x y, ρ' x y ≤ ((k⁻¹ : ℝ≥0) : ℝ≥0∞) * ρ x y := by
    intro x y
    rw [h, ENNReal.coe_inv hk.ne', ← mul_assoc, ENNReal.inv_mul_cancel hk0 ENNReal.coe_ne_top,
      one_mul]
  have hmain := t131mb_localCoreExcess_le hk (inv_pos.mpr hk) (fun x y => (h x y).le) hB K hole
    outer ε s
  have h1 : ε / ((k : ℝ) * ((k⁻¹ : ℝ≥0) : ℝ)) = ε := by
    rw [NNReal.coe_inv, mul_inv_cancel₀ (by exact_mod_cast hk.ne'), div_one]
  rwa [h1] at hmain

end CoreCompare

/-! ## Exact scaling: a real cutoff is a dilated dyadic cutoff -/

section Scaling

variable (p : Parameters)

/-- **The dyadic core of the dilated metric.** T13-1M's buffered clipped core (same region, hole,
outer set, `ε` and unit as `t131mPrelimitCore`) for the distance function
`(u, v) ↦ D_N(u/λ, v/λ)`, `D_N` the normalized LFPP metric at the dyadic cutoff `2^{-N}`. Up to the
dilation `x ↦ x/λ` this is the dyadic core of the clipped template scaled by `1/λ`. -/
def t131mDilCore (z : Space p.d) (R ε : ℝ) (j N : ℕ) (lam : ℝ) (g : Distribution p.d) : ℝ≥0∞ :=
  localCoreExcess
    (Appendix.constrainedSpeedInf
      (fun u v => normalizedLFPP p (dyadicScale (N : ℝ≥0)) g (lam⁻¹ • u, lam⁻¹ • v))
      (cthickening (t131mBuf j) (t21r4UnitRegion z R)))
    (cthickening (t131mBuf j) (t21r4UnitRegion z R))
    (cthickening (t131mBuf j) (HigherDimLFPP.DGZ.cbox (0 : Space p.d) 1))
    (cthickening (t131mBuf j) (HigherDimLFPP.DGZ.obox (0 : Space p.d) 64)ᶜ)ᶜ ε 1

/-- The comparison factor `(a_N / a_s) λ e^{ξ h_λ(0)}`. -/
def t131mbFactor (s : Scale) (N : ℕ) (lam : ℝ) (h : Distribution p.d) : ℝ :=
  a p (dyadicScale (N : ℝ≥0)) / a p s * lam * Real.exp (p.ξ.1 * sphereAvg h lam 0)

theorem t131mb_factor_pos {s : Scale} {N : ℕ} {lam : ℝ} (hlam : 0 < lam) (h : Distribution p.d) :
    0 < t131mbFactor p s N lam h := by
  unfold t131mbFactor
  have h1 := a_pos p (dyadicScale (N : ℝ≥0))
  have h2 := a_pos p s
  positivity

/-- **Exact scaling of the normalized LFPP metric.** For `s = λ 2^{-N}`,
`D_s(h)(u, v) = (a_N / a_s) λ e^{ξ h_λ(0)} · D_N(T_λ h)(u/λ, v/λ)` with `T_λ h = h(λ·) − h_λ(0)`. -/
theorem t131mb_normalizedLFPP_dilate {s : Scale} {N : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (hs : s.1 = lam * (2 : ℝ) ^ (-(N : ℝ))) (h : Distribution p.d) (u v : Space p.d) :
    normalizedLFPP p s h (u, v) = ENNReal.ofReal (t131mbFactor p s N lam h) *
      normalizedLFPP p (dyadicScale (N : ℝ≥0)) (s19NormalizedDilation p lam h)
        (lam⁻¹ • u, lam⁻¹ • v) := by
  set r : Scale := ⟨lam, hlam⟩ with hr
  have haff := Bridges.lfppDistanceIn_affine p.ξ.1 p.ρ s r h 0 (sphereAvg h lam 0) univ
    (lam⁻¹ • u) (lam⁻¹ • v)
  have himg : (fun w : Space p.d => (0 : Space p.d) + r.1 • w) '' univ = univ := by
    ext w
    simp only [mem_image, mem_univ, true_and, iff_true, zero_add]
    exact ⟨lam⁻¹ • w, by simp [hr, smul_inv_smul₀ hlam.ne']⟩
  have hu : (0 : Space p.d) + r.1 • lam⁻¹ • u = u := by simp [hr, smul_inv_smul₀ hlam.ne']
  have hv : (0 : Space p.d) + r.1 • lam⁻¹ • v = v := by simp [hr, smul_inv_smul₀ hlam.ne']
  have hdiv : Bridges.divScaleF s r = dyadicScale (N : ℝ≥0) := by
    apply Subtype.ext
    simp only [Bridges.divScaleF, dyadicScale, hr, hs, NNReal.coe_natCast]
    field_simp
  rw [himg, hu, hv, hdiv] at haff
  have hT : HigherDimLQGMetric.addConst (HigherDimLQGMetric.affineComp r.1 0 h)
      (-sphereAvg h lam 0) = s19NormalizedDilation p lam h := rfl
  rw [hT] at haff
  unfold normalizedLFPP lfppDistance
  rw [haff]
  set D := lfppDistanceIn p.ξ.1 p.ρ (dyadicScale (N : ℝ≥0)) (s19NormalizedDilation p lam h) univ
    (lam⁻¹ • u) (lam⁻¹ • v)
  have haN := a_pos p (dyadicScale (N : ℝ≥0))
  have has := a_pos p s
  have hk := t131mb_factor_pos p (s := s) (N := N) hlam h
  have he := Real.exp_pos (p.ξ.1 * sphereAvg h lam 0)
  calc ENNReal.ofReal (a p s)⁻¹ * (ENNReal.ofReal r.1 *
        ENNReal.ofReal (Real.exp (p.ξ.1 * sphereAvg h lam 0)) * D)
      = ENNReal.ofReal ((a p s)⁻¹ * lam * Real.exp (p.ξ.1 * sphereAvg h lam 0)) * D := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
        simp only [hr]
        ring
    _ = ENNReal.ofReal (t131mbFactor p s N lam h * (a p (dyadicScale (N : ℝ≥0)))⁻¹) * D := by
        congr 2
        unfold t131mbFactor
        field_simp
    _ = ENNReal.ofReal (t131mbFactor p s N lam h) *
          (ENNReal.ofReal (a p (dyadicScale (N : ℝ≥0)))⁻¹ * D) := by
        rw [ENNReal.ofReal_mul hk.le]
        ring

/-- **The real-cutoff core is at most the factor times the dilated dyadic core** (pathwise). -/
theorem t131mb_prelimitCore_le_dilCore (z : Space p.d) (R ε : ℝ) (j : ℕ) {s : Scale} {N : ℕ}
    {lam : ℝ} (hlam : 0 < lam) (hs : s.1 = lam * (2 : ℝ) ^ (-(N : ℝ))) (h : Distribution p.d) :
    t131mPrelimitCore p z R ε j s h ≤ ENNReal.ofReal (t131mbFactor p s N lam h) *
      t131mDilCore p z R ε j N lam (s19NormalizedDilation p lam h) := by
  set Kb := cthickening (t131mBuf j) (t21r4UnitRegion z R) with hKb
  have hloc : localRho (contExtMetric (prelimitMetric p s h)) Kb =
      Appendix.constrainedSpeedInf (fun u v => normalizedLFPP p s h (u, v)) Kb := by
    funext x y
    rw [t21r2_localRho_eq_csi]
    congr 1
    funext u v
    rw [contExtMetric_apply, ofReal_prelimitMetric]
  unfold t131mPrelimitCore t131mBufCore t131mDilCore
  rw [← hKb, hloc]
  set k : ℝ≥0 := (t131mbFactor p s N lam h).toNNReal with hkdef
  have hk : 0 < k := Real.toNNReal_pos.mpr (t131mb_factor_pos p hlam h)
  have hofk : ENNReal.ofReal (t131mbFactor p s N lam h) = (k : ℝ≥0∞) := rfl
  rw [hofk]
  have hbase : ∀ u v, normalizedLFPP p s h (u, v) = (k : ℝ≥0∞) *
      normalizedLFPP p (dyadicScale (N : ℝ≥0)) (s19NormalizedDilation p lam h)
        (lam⁻¹ • u, lam⁻¹ • v) := fun u v => by
    rw [← hofk]; exact t131mb_normalizedLFPP_dilate p hlam hs h u v
  have hk0 : (k : ℝ≥0∞) ≠ 0 := by simpa using hk.ne'
  refine t131mb_localCoreExcess_le_const_mul hk (fun x y => le_antisymm ?_ ?_) _ _ _ ε 1
  · exact t131mb_csi_le_mul hk (fun u v => (hbase u v).le) Kb x y
  · have hinv : ∀ u v, normalizedLFPP p (dyadicScale (N : ℝ≥0)) (s19NormalizedDilation p lam h)
        (lam⁻¹ • u, lam⁻¹ • v) ≤ ((k⁻¹ : ℝ≥0) : ℝ≥0∞) * normalizedLFPP p s h (u, v) := by
      intro u v
      rw [hbase, ENNReal.coe_inv hk.ne', ← mul_assoc,
        ENNReal.inv_mul_cancel hk0 ENNReal.coe_ne_top, one_mul]
    have h2 := t131mb_csi_le_mul (inv_pos.mpr hk) hinv Kb x y
    calc (k : ℝ≥0∞) * Appendix.constrainedSpeedInf (fun u v => normalizedLFPP p
          (dyadicScale (N : ℝ≥0)) (s19NormalizedDilation p lam h) (lam⁻¹ • u, lam⁻¹ • v)) Kb x y
        ≤ (k : ℝ≥0∞) * (((k⁻¹ : ℝ≥0) : ℝ≥0∞) *
            Appendix.constrainedSpeedInf (fun u v => normalizedLFPP p s h (u, v)) Kb x y) := by
          gcongr
      _ = _ := by
          rw [ENNReal.coe_inv hk.ne', ← mul_assoc, ENNReal.mul_inv_cancel hk0 ENNReal.coe_ne_top,
            one_mul]

/-- **The reverse comparison**: the dilated dyadic core of `T_λ h` is at most `κ⁻¹` times the
real-cutoff core of `h` (the same identity of internal metrics, read backwards). -/
theorem t131mb_dilCore_le_prelimitCore (z : Space p.d) (R ε : ℝ) (j : ℕ) {s : Scale} {N : ℕ}
    {lam : ℝ} (hlam : 0 < lam) (hs : s.1 = lam * (2 : ℝ) ^ (-(N : ℝ))) (h : Distribution p.d) :
    t131mDilCore p z R ε j N lam (s19NormalizedDilation p lam h) ≤
      ENNReal.ofReal (t131mbFactor p s N lam h)⁻¹ * t131mPrelimitCore p z R ε j s h := by
  set Kb := cthickening (t131mBuf j) (t21r4UnitRegion z R) with hKb
  have hloc : localRho (contExtMetric (prelimitMetric p s h)) Kb =
      Appendix.constrainedSpeedInf (fun u v => normalizedLFPP p s h (u, v)) Kb := by
    funext x y
    rw [t21r2_localRho_eq_csi]
    congr 1
    funext u v
    rw [contExtMetric_apply, ofReal_prelimitMetric]
  unfold t131mPrelimitCore t131mBufCore t131mDilCore
  rw [← hKb, hloc]
  set k : ℝ≥0 := (t131mbFactor p s N lam h).toNNReal with hkdef
  have hk : 0 < k := Real.toNNReal_pos.mpr (t131mb_factor_pos p hlam h)
  have hofk : ENNReal.ofReal (t131mbFactor p s N lam h)⁻¹ = ((k⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [hkdef, ← Real.toNNReal_inv]; rfl
  rw [hofk]
  have hbase : ∀ u v, normalizedLFPP p s h (u, v) = (k : ℝ≥0∞) *
      normalizedLFPP p (dyadicScale (N : ℝ≥0)) (s19NormalizedDilation p lam h)
        (lam⁻¹ • u, lam⁻¹ • v) := fun u v => by
    exact t131mb_normalizedLFPP_dilate p hlam hs h u v
  have hk0 : (k : ℝ≥0∞) ≠ 0 := by simpa using hk.ne'
  have hinv : ∀ u v, normalizedLFPP p (dyadicScale (N : ℝ≥0)) (s19NormalizedDilation p lam h)
      (lam⁻¹ • u, lam⁻¹ • v) = ((k⁻¹ : ℝ≥0) : ℝ≥0∞) * normalizedLFPP p s h (u, v) := by
    intro u v
    rw [hbase, ENNReal.coe_inv hk.ne', ← mul_assoc,
      ENNReal.inv_mul_cancel hk0 ENNReal.coe_ne_top, one_mul]
  refine t131mb_localCoreExcess_le_const_mul (inv_pos.mpr hk) (fun x y => le_antisymm ?_ ?_)
    _ _ _ ε 1
  · exact t131mb_csi_le_mul (inv_pos.mpr hk) (fun u v => (hinv u v).le) Kb x y
  · have h2 := t131mb_csi_le_mul hk (fun u v => (hbase u v).le) Kb x y
    calc ((k⁻¹ : ℝ≥0) : ℝ≥0∞) * Appendix.constrainedSpeedInf
          (fun u v => normalizedLFPP p s h (u, v)) Kb x y
        ≤ ((k⁻¹ : ℝ≥0) : ℝ≥0∞) * ((k : ℝ≥0∞) * Appendix.constrainedSpeedInf
            (fun u v => normalizedLFPP p (dyadicScale (N : ℝ≥0)) (s19NormalizedDilation p lam h)
              (lam⁻¹ • u, lam⁻¹ • v)) Kb x y) := by gcongr
      _ = _ := by
          rw [ENNReal.coe_inv hk.ne', ← mul_assoc, ENNReal.inv_mul_cancel hk0 ENNReal.coe_ne_top,
            one_mul]

end Scaling

/-! ## Moments: the real-cutoff target from the dilated dyadic input -/

section Moments

/-- Every cutoff `s ≤ 1` is `λ 2^{-N}` with `λ ∈ [1/2, 1]`, `s = 2^{-T}`, `N ≤ T < N + 1`; and
`s < 2^{-N₀}` forces `N₀ ≤ N`. -/
theorem t131mb_param (s : Scale) (hs1 : s.1 ≤ 1) :
    ∃ (N : ℕ) (T : ℝ≥0) (lam : ℝ), (N : ℝ) ≤ T ∧ (T : ℝ) < N + 1 ∧ s = dyadicScale T ∧
      lam ∈ Icc (1 / 2 : ℝ) 1 ∧ s.1 = lam * (2 : ℝ) ^ (-(N : ℝ)) ∧
      ∀ N₀ : ℕ, s.1 < (2 : ℝ) ^ (-(N₀ : ℝ)) → N₀ ≤ N := by
  have hs0 := s.2
  set T' : ℝ := -Real.logb 2 s.1 with hT'
  have hT'0 : 0 ≤ T' := by
    rw [hT', neg_nonneg]
    exact Real.logb_nonpos (by norm_num) hs0.le hs1
  have hsT : s.1 = (2 : ℝ) ^ (-T') := by
    rw [hT', neg_neg, Real.rpow_logb (by norm_num) (by norm_num) hs0]
  set T : ℝ≥0 := ⟨T', hT'0⟩ with hT
  set N : ℕ := ⌊T'⌋₊ with hN
  have hNT : (N : ℝ) ≤ T' := Nat.floor_le hT'0
  have hTN : T' < N + 1 := Nat.lt_floor_add_one T'
  set lam : ℝ := (2 : ℝ) ^ ((N : ℝ) - T') with hlam
  refine ⟨N, T, lam, hNT, hTN, Subtype.ext (by rw [hsT]; rfl), ⟨?_, ?_⟩, ?_, ?_⟩
  · have h2 : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
    rw [← h2]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  · have : lam ≤ (2 : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    simpa using this
  · rw [hsT, hlam, ← Real.rpow_add (by norm_num)]
    congr 1
    ring
  · intro N₀ hN₀
    rw [hsT] at hN₀
    have h1 : -T' < -(N₀ : ℝ) := (Real.rpow_lt_rpow_left_iff (by norm_num)).mp hN₀
    exact Nat.le_floor (by linarith)

/-- `(x y)^m ≤ x^{2m} + y^{2m}` in `ℝ≥0∞`. -/
theorem t131mb_mul_rpow_le (x y : ℝ≥0∞) {m : ℝ} (hm : 0 ≤ m) :
    (x * y) ^ m ≤ x ^ (2 * m) + y ^ (2 * m) := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ hm]
  have h2 : ∀ w : ℝ≥0∞, w ^ (2 * m) = w ^ m * w ^ m := by
    intro w
    rw [mul_comm, ENNReal.rpow_mul, ENNReal.rpow_two, pow_two]
  rw [h2, h2]
  rcases le_total (x ^ m) (y ^ m) with h | h
  · calc x ^ m * y ^ m ≤ y ^ m * y ^ m := by gcongr
      _ ≤ _ := le_add_self
  · calc x ^ m * y ^ m ≤ x ^ m * x ^ m := by gcongr
      _ ≤ _ := le_self_add

/-- **The named input (dyadic cutoffs, dilated templates).** For each `ε > 0` one family
`Y N λ` of a.e.-measurable variables under the pinned law, with every moment bounded uniformly in the
dyadic cutoff `N` and the dilation `λ ∈ [1/2, 1]`, dominating a.s. the dyadic core of the dilated
metric (`t131mDilCore`) for every clip with `8R ≥ 63`, eventually in the buffer level `j` and in `N`.
Equivalently (up to the dilation `x ↦ x/λ`): §8's clipped-core bound at dyadic cutoffs for the
clipped templates scaled by `1/λ ∈ [1, 2]` — the paper's "uniformly over bounded fractional parts of
the cutoff" (Lemma 2.7). -/
def T131MDyadicDilatedCoreMoments (p : Parameters) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Y : ℕ → ℝ → Distribution p.d → ℝ≥0∞,
    (∀ N lam, AEMeasurable (Y N lam) (normLGFLaw p.d)) ∧
    (∀ q : ℝ, 0 < q → ∃ Mq : ℝ≥0∞, Mq < ⊤ ∧ ∀ (N : ℕ) (lam : ℝ), lam ∈ Icc (1 / 2 : ℝ) 1 →
      ∫⁻ h, Y N lam h ^ q ∂normLGFLaw p.d ≤ Mq) ∧
    ∀ (z : Space p.d) (R : ℝ), 63 ≤ 8 * R → ∀ᶠ j in atTop, ∀ᶠ N in atTop,
      ∀ lam : ℝ, lam ∈ Icc (1 / 2 : ℝ) 1 →
        ∀ᵐ h ∂normLGFLaw p.d, t131mDilCore p z R ε j N lam h ≤ Y N lam h

/-- The A.4 epigraph code of the dilated dyadic metric `(u, v) ↦ D_N(u/λ, v/λ)`. -/
def t131mbEpiDil (p : Parameters) (N : ℕ) (lam : ℝ) (h : Distribution p.d) :
    Appendix.EpigraphFun (Space p.d × Space p.d) :=
  ⟨fun z => normalizedLFPP p (dyadicScale (N : ℝ≥0)) h (lam⁻¹ • z.1, lam⁻¹ • z.2),
    ((continuous_normalizedLFPP' p _ h).comp
      ((continuous_const_smul _).comp continuous_fst |>.prodMk
        ((continuous_const_smul _).comp continuous_snd))).lowerSemicontinuous⟩

attribute [local instance] epigraphBorel

theorem t131mbEpiDil_apply (p : Parameters) (N : ℕ) (lam : ℝ) (h : Distribution p.d)
    (z : Space p.d × Space p.d) :
    t131mbEpiDil p N lam h z =
      normalizedLFPP p (dyadicScale (N : ℝ≥0)) h (lam⁻¹ • z.1, lam⁻¹ • z.2) := rfl

theorem t131mb_measurable_epiDil (p : Parameters) (N : ℕ) (lam : ℝ) :
    Measurable (t131mbEpiDil p N lam) := by
  apply S12.measurable_epigraphFun_of_compactMinima
  intro K _
  have heq : (fun h => ⨅ z ∈ K, t131mbEpiDil p N lam h z) = fun h => ⨅ z ∈ K,
      normalizedLFPP p (dyadicScale (N : ℝ≥0)) h (lam⁻¹ • z.1, lam⁻¹ • z.2) := by
    funext h
    exact iInf_congr fun z => iInf_congr fun _ => t131mbEpiDil_apply p N lam h z
  rw [heq]
  have hc : ∀ h : Distribution p.d, Continuous fun z : Space p.d × Space p.d =>
      normalizedLFPP p (dyadicScale (N : ℝ≥0)) h (lam⁻¹ • z.1, lam⁻¹ • z.2) := fun h =>
    (continuous_normalizedLFPP' p _ h).comp
      ((continuous_const_smul _).comp continuous_fst |>.prodMk
        ((continuous_const_smul _).comp continuous_snd))
  exact LQGMetric.measurable_biInf_of_continuous hc
    (fun z => measurable_normalizedLFPP_field p _ _) K

theorem t131mb_dilCore_eq_code (p : Parameters) (z : Space p.d) (R ε : ℝ) (j N : ℕ) (lam : ℝ)
    (h : Distribution p.d) :
    t131mDilCore p z R ε j N lam h = t131mBufCoreOfCode (t21r4UnitRegion z R)
      (HigherDimLFPP.DGZ.cbox (0 : Space p.d) 1) (HigherDimLFPP.DGZ.obox (0 : Space p.d) 64) ε j
      (t131mbEpiDil p N lam h) := rfl

/-- **The dilated dyadic core is a.e.-measurable** under the pinned law (as
`t131m_prelimitCore_aemeasurable`). -/
theorem t131mb_dilCore_aemeasurable (p : Parameters) (z : Space p.d) (R ε : ℝ) (j N : ℕ)
    (lam : ℝ) : AEMeasurable (t131mDilCore p z R ε j N lam) (normLGFLaw p.d) := by
  have := s19_normLGFLaw_prob p
  have h1 : AEMeasurable (t131mBufCoreOfCode (t21r4UnitRegion z R)
      (HigherDimLFPP.DGZ.cbox (0 : Space p.d) 1) (HigherDimLFPP.DGZ.obox (0 : Space p.d) 64) ε j)
      ((normLGFLaw p.d).map (t131mbEpiDil p N lam)) :=
    (t131m_bufCoreOfCode_nullMeasurable (t131m_unitRegion_isCompact z R) _ _ ε j _).aemeasurable
  have h2 := h1.comp_measurable (t131mb_measurable_epiDil p N lam)
  have heq : t131mDilCore p z R ε j N lam = t131mBufCoreOfCode (t21r4UnitRegion z R)
      (HigherDimLFPP.DGZ.cbox (0 : Space p.d) 1) (HigherDimLFPP.DGZ.obox (0 : Space p.d) 64) ε j
      ∘ t131mbEpiDil p N lam :=
    funext fun h => t131mb_dilCore_eq_code p z R ε j N lam h
  rw [heq]
  exact h2

/-- **The named input in the target's own form: dyadic cutoffs, dilated templates.** For each
`ε > 0` and moment order `m` one finite `M` bounds, under the pinned law, the `m`-th moment of the
dyadic core of the dilated metric `t131mDilCore` for every clip with `8R ≥ 63`, eventually in the
buffer level and in the dyadic cutoff `N`, uniformly over `λ ∈ [1/2, 1]`. At `λ = 1` this is
`T131MPrelimitCoreMoments` along `s = 2^{-N}`; up to the dilation `x ↦ x/λ` it is the same bound for
the clipped templates scaled by `1/λ ∈ [1, 2]` (the paper's "uniformly over bounded fractional parts
of the cutoff", Lemma 2.7). -/
def T131MDyadicDilatedPrelimitMoments (p : Parameters) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ m : ℕ, ∃ M : ℝ≥0∞, M < ⊤ ∧
    ∀ (z : Space p.d) (R : ℝ), 63 ≤ 8 * R → ∀ᶠ j in atTop, ∀ᶠ N in atTop,
      ∀ lam : ℝ, lam ∈ Icc (1 / 2 : ℝ) 1 →
        ∫⁻ h, t131mDilCore p z R ε j N lam h ^ (m : ℝ) ∂normLGFLaw p.d ≤ M

/-- The domination form gives the moment form. -/
theorem t131m_dyadicMoments_of_dilated (p : Parameters) (hdil : T131MDyadicDilatedCoreMoments p) :
    T131MDyadicDilatedPrelimitMoments p := by
  intro ε hε m
  have := s19_normLGFLaw_prob p
  obtain ⟨Y, -, hYmom, hY⟩ := hdil ε hε
  obtain ⟨Mq, hMq, hMqb⟩ := hYmom ((m : ℝ) + 1) (by positivity)
  refine ⟨1 + Mq, ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hMq⟩, fun z R h8 => ?_⟩
  filter_upwards [hY z R h8] with j hj
  filter_upwards [hj] with N hN lam hlam
  calc ∫⁻ h, t131mDilCore p z R ε j N lam h ^ (m : ℝ) ∂normLGFLaw p.d
      ≤ ∫⁻ h, (1 + Y N lam h ^ ((m : ℝ) + 1)) ∂normLGFLaw p.d := by
        refine lintegral_mono_ae ?_
        filter_upwards [hN lam hlam] with h hh
        refine (ENNReal.rpow_le_rpow hh (Nat.cast_nonneg m)).trans ?_
        rcases le_total (Y N lam h) 1 with hy | hy
        · exact (ENNReal.rpow_le_one hy (Nat.cast_nonneg m)).trans le_self_add
        · exact (ENNReal.rpow_le_rpow_of_exponent_le hy (by linarith)).trans le_add_self
    _ = 1 + ∫⁻ h, Y N lam h ^ ((m : ℝ) + 1) ∂normLGFLaw p.d := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ 1 + Mq := add_le_add le_rfl (hMqb N lam hlam)

/-- **P1 (real cutoffs), from Theorem 11.1 and the dilated dyadic moments.** -/
theorem t131m_prelimitCoreMoments_of_dyadicMomentsEst (p : Parameters) (est : UniformEstimates p)
    (hdy : T131MDyadicDilatedPrelimitMoments p) : T131MPrelimitCoreMoments p := by
  intro ε hε m
  have hprob := s19_normLGFLaw_prob p
  have hd2 := s19_two_le_dim p
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · refine ⟨1, ENNReal.one_lt_top, fun z R _ => Eventually.of_forall fun j =>
      Eventually.of_forall fun s => ?_⟩
    subst hm0
    simp only [Nat.cast_zero, ENNReal.rpow_zero, lintegral_const, measure_univ, mul_one, le_refl]
  obtain ⟨Mq, hMq, hY⟩ := hdy ε hε (2 * m)
  set q : ℝ := 2 * (m : ℝ) with hqdef
  have hq : 0 < q := by positivity
  have hqc : ((2 * m : ℕ) : ℝ) = q := by rw [hqdef]; push_cast; ring
  obtain ⟨c₁, C₁, hc₁, hC₁, hratio⟩ := est.1 1 one_pos
  set Kr : ℝ := C₁ * (2 : ℝ) ^ |χ p + 1| with hKr
  have hKr0 : 0 < Kr := by positivity
  set t : ℝ := q * p.ξ.1 with htdef
  set Ce : ℝ := Real.exp (t ^ 2 / 2 * (Real.log 2 +
    (2 * sphEnergy p.d + 2 * Real.log (0 + 2)))) with hCe
  set M : ℝ≥0∞ := ENNReal.ofReal (Kr ^ q) * ENNReal.ofReal Ce + Mq with hMdef
  refine ⟨M, ?_, fun z R h8 => ?_⟩
  · exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top,
      hMq⟩
  filter_upwards [hY z R h8] with j hj
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hj
  have hsmall : ∀ᶠ s : Scale in smallScales, s.1 < (2 : ℝ) ^ (-(N₀ : ℝ)) := by
    have : Iio ((2 : ℝ) ^ (-(N₀ : ℝ))) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (by positivity)
    exact Filter.preimage_mem_comap this
  filter_upwards [hsmall] with s hs
  have hs1 : s.1 ≤ 1 := by
    refine hs.le.trans ?_
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)
  obtain ⟨N, T, lam, hNT, hTN, hsT, hlamI, hsl, hN₀N⟩ := t131mb_param s hs1
  have hNN : N₀ ≤ N := hN₀N N₀ hs
  have hlam0 : 0 < lam := lt_of_lt_of_le (by norm_num) hlamI.1
  set μ := normLGFLaw p.d with hμ
  set Tm := s19NormalizedDilation p lam with hTm
  have hTmm : Measurable Tm := s19_measurable_normalizedDilation p lam
  have hmap : μ.map Tm = μ := s19_map_normalizedDilation p hlam0
  -- the normalizer ratio
  have hrN : a p (dyadicScale (N : ℝ≥0)) / a p s ≤ Kr := by
    have hle : (N : ℝ≥0) ≤ T := by
      rw [← NNReal.coe_le_coe, NNReal.coe_natCast]; exact hNT
    have h2 := (hratio (N : ℝ≥0) T hle).2
    rw [← hsT] at h2
    refine h2.trans ?_
    rw [hKr]
    gcongr
    · norm_num
    · rw [NNReal.coe_natCast]
      have h01 : 0 ≤ (T : ℝ) - N := by linarith
      have h11 : (T : ℝ) - N ≤ 1 := by linarith
      calc (χ p + 1) * ((T : ℝ) - N) ≤ |χ p + 1| * ((T : ℝ) - N) := by
            gcongr; exact le_abs_self _
        _ ≤ |χ p + 1| * 1 := by gcongr
        _ = |χ p + 1| := mul_one _
  have hrN0 : 0 ≤ a p (dyadicScale (N : ℝ≥0)) / a p s :=
    div_nonneg (a_pos p _).le (a_pos p s).le
  -- the factor's `q`-th power
  have hfac : ∀ h, ENNReal.ofReal (t131mbFactor p s N lam h) ^ q ≤
      ENNReal.ofReal (Kr ^ q) * ENNReal.ofReal (Real.exp (t * sphereAvg h lam 0)) := by
    intro h
    rw [ENNReal.ofReal_rpow_of_nonneg (t131mb_factor_pos p hlam0 h).le hq.le,
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold t131mbFactor
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
    have he : Real.exp (p.ξ.1 * sphereAvg h lam 0 * q) = Real.exp (t * sphereAvg h lam 0) := by
      rw [htdef]; ring_nf
    rw [he]
    gcongr
    calc a p (dyadicScale (N : ℝ≥0)) / a p s * lam ≤ a p (dyadicScale (N : ℝ≥0)) / a p s * 1 := by
          gcongr; exact hlamI.2
      _ ≤ Kr := by rw [mul_one]; exact hrN
  have hexpm : Measurable fun h : Distribution p.d =>
      ENNReal.ofReal (Real.exp (t * sphereAvg h lam 0)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((HigherDimLQGMetric.measurable_sphereAvg_left lam 0).const_mul t))
  have hexp : ∫⁻ h, ENNReal.ofReal (Real.exp (t * sphereAvg h lam 0)) ∂μ ≤ ENNReal.ofReal Ce := by
    have h1 := GMCTilings.IsNormalizedLGF.lintegral_exp_sphereAvg_le hd2
      (s19_isNormalizedLGF_id p) t (R := 0) (z := 0) (by simp) hlam0 hlamI.2
    refine h1.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    have hlog : Real.log (1 / lam) ≤ Real.log 2 := by
      apply Real.log_le_log (by positivity)
      rw [div_le_iff₀ hlam0]
      linarith [hlamI.1]
    have ht2 : 0 ≤ t ^ 2 / 2 := by positivity
    gcongr
  have hfacm : Measurable fun h : Distribution p.d => ENNReal.ofReal (t131mbFactor p s N lam h) ^ q := by
    unfold t131mbFactor
    exact (ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp
      ((HigherDimLQGMetric.measurable_sphereAvg_left lam 0).const_mul _)))).pow_const q
  have hYT : ∫⁻ h, t131mDilCore p z R ε j N lam (Tm h) ^ q ∂μ ≤ Mq := by
    have hf : AEMeasurable (fun g => t131mDilCore p z R ε j N lam g ^ q) (μ.map Tm) := by
      rw [hmap]; exact (t131mb_dilCore_aemeasurable p z R ε j N lam).pow_const q
    rw [← lintegral_map' hf hTmm.aemeasurable, hmap, ← hqc]
    exact hN₀ N hNN lam hlamI
  calc ∫⁻ h, t131mPrelimitCore p z R ε j s h ^ (m : ℝ) ∂μ
      ≤ ∫⁻ h, (ENNReal.ofReal (t131mbFactor p s N lam h) *
          t131mDilCore p z R ε j N lam (Tm h)) ^ (m : ℝ) ∂μ := by
        refine lintegral_mono fun h => ?_
        exact ENNReal.rpow_le_rpow (t131mb_prelimitCore_le_dilCore p z R ε j hlam0 hsl h)
          (Nat.cast_nonneg m)
    _ ≤ ∫⁻ h, (ENNReal.ofReal (t131mbFactor p s N lam h) ^ q +
          t131mDilCore p z R ε j N lam (Tm h) ^ q) ∂μ :=
        lintegral_mono fun h => t131mb_mul_rpow_le _ _ (Nat.cast_nonneg m)
    _ = ∫⁻ h, ENNReal.ofReal (t131mbFactor p s N lam h) ^ q ∂μ +
          ∫⁻ h, t131mDilCore p z R ε j N lam (Tm h) ^ q ∂μ := lintegral_add_left hfacm _
    _ ≤ ENNReal.ofReal (Kr ^ q) * ENNReal.ofReal Ce + Mq := by
        refine add_le_add ?_ hYT
        calc ∫⁻ h, ENNReal.ofReal (t131mbFactor p s N lam h) ^ q ∂μ
            ≤ ∫⁻ h, ENNReal.ofReal (Kr ^ q) * ENNReal.ofReal (Real.exp (t * sphereAvg h lam 0)) ∂μ :=
              lintegral_mono hfac
          _ = ENNReal.ofReal (Kr ^ q) * ∫⁻ h, ENNReal.ofReal (Real.exp (t * sphereAvg h lam 0)) ∂μ :=
              lintegral_const_mul _ hexpm
          _ ≤ _ := by gcongr

/-- **P1 (real cutoffs): `T131MPrelimitCoreMoments p` from `0 < Q p` and the dilated dyadic
moments.** Theorem 11.1 is `s09_uniformEstimates_holds` (§9 round 7). -/
theorem t131m_prelimitCoreMoments_of_dyadicMoments (p : Parameters) (hQ : 0 < Q p)
    (hdy : T131MDyadicDilatedPrelimitMoments p) : T131MPrelimitCoreMoments p :=
  t131m_prelimitCoreMoments_of_dyadicMomentsEst p (s09_uniformEstimates_holds p hQ) hdy

/-- The same from the domination form. -/
theorem t131m_prelimitCoreMoments_of_dilated (p : Parameters) (hQ : 0 < Q p)
    (hdil : T131MDyadicDilatedCoreMoments p) : T131MPrelimitCoreMoments p :=
  t131m_prelimitCoreMoments_of_dyadicMoments p hQ (t131m_dyadicMoments_of_dilated p hdil)

/-- **Tightness of the named input: the target gives it back.** From Theorem 11.1 (the normalizer
ratio's lower bound) and the Gaussian sphere average, `T131MPrelimitCoreMoments p` implies
`T131MDyadicDilatedPrelimitMoments p`: the dilated dyadic core of `h` is, in law, `κ⁻¹` times the
real-cutoff core at `s = λ 2^{-N}`. So the named input asks exactly as much as the target. -/
theorem t131m_dyadicMoments_of_prelimitEst (p : Parameters) (est : UniformEstimates p)
    (ht : T131MPrelimitCoreMoments p) : T131MDyadicDilatedPrelimitMoments p := by
  intro ε hε m
  have hprob := s19_normLGFLaw_prob p
  have hd2 := s19_two_le_dim p
  obtain ⟨M₂, hM₂, hT⟩ := ht ε hε (2 * m)
  set q : ℝ := 2 * (m : ℝ) with hqdef
  have hq : 0 ≤ q := by positivity
  have hqc : ((2 * m : ℕ) : ℝ) = q := by rw [hqdef]; push_cast; ring
  obtain ⟨c₁, C₁, hc₁, hC₁, hratio⟩ := est.1 1 one_pos
  set Kr : ℝ := 2 * (c₁⁻¹ * (2 : ℝ) ^ |χ p - 1|) with hKr
  have hKr0 : 0 < Kr := by positivity
  set t : ℝ := -(q * p.ξ.1) with htdef
  set Ce : ℝ := Real.exp (t ^ 2 / 2 * (Real.log 2 +
    (2 * sphEnergy p.d + 2 * Real.log (0 + 2)))) with hCe
  set M : ℝ≥0∞ := ENNReal.ofReal (Kr ^ q) * ENNReal.ofReal Ce + M₂ with hMdef
  refine ⟨M, ?_, fun z R h8 => ?_⟩
  · exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top,
      hM₂⟩
  filter_upwards [hT z R h8] with j hj
  obtain ⟨U, hU, hUsub⟩ := Filter.mem_comap.mp hj
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  refine eventually_atTop.mpr ⟨n₀, fun N hN lam hlamI => ?_⟩
  have hlam0 : 0 < lam := lt_of_lt_of_le (by norm_num) hlamI.1
  have hlinv1 : 1 ≤ lam⁻¹ := one_le_inv₀ hlam0 |>.mpr hlamI.2
  have hlinv2 : lam⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hlam0 two_pos]; linarith [hlamI.1]
  -- the real cutoff `s = λ 2^{-N} = 2^{-T}`
  have hL0 : 0 ≤ Real.logb 2 lam⁻¹ := Real.logb_nonneg (by norm_num) hlinv1
  have hL1 : Real.logb 2 lam⁻¹ ≤ 1 := by
    calc Real.logb 2 lam⁻¹ ≤ Real.logb 2 2 :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hlinv2
      _ = 1 := Real.logb_self_eq_one (by norm_num)
  set T : ℝ≥0 := ⟨(N : ℝ) + Real.logb 2 lam⁻¹, by positivity⟩ with hTdef
  set s : Scale := dyadicScale T with hsdef
  have hsl : s.1 = lam * (2 : ℝ) ^ (-(N : ℝ)) := by
    show (2 : ℝ) ^ (-((N : ℝ) + Real.logb 2 lam⁻¹)) = _
    rw [neg_add, Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num) (Real.logb 2 lam⁻¹),
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity), inv_inv, mul_comm]
  have hs : s ∈ Subtype.val ⁻¹' U := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos s.2, hsl]
    have h2N : (2 : ℝ) ^ (-(N : ℝ)) = (1 / 2 : ℝ) ^ N := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
    calc lam * (2 : ℝ) ^ (-(N : ℝ)) ≤ 1 * (2 : ℝ) ^ (-(N : ℝ)) := by
          gcongr; exact hlamI.2
      _ = (1 / 2 : ℝ) ^ N := by rw [one_mul, h2N]
      _ ≤ (1 / 2 : ℝ) ^ n₀ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hN
      _ < δ := hn₀
  have hpre := hUsub hs
  set μ := normLGFLaw p.d with hμ
  set Tm := s19NormalizedDilation p lam with hTm
  have hTmm : Measurable Tm := s19_measurable_normalizedDilation p lam
  have hmap : μ.map Tm = μ := s19_map_normalizedDilation p hlam0
  -- the inverse normalizer ratio
  have hrN : (a p (dyadicScale (N : ℝ≥0)) / a p s)⁻¹ ≤ c₁⁻¹ * (2 : ℝ) ^ |χ p - 1| := by
    have hle : (N : ℝ≥0) ≤ T := by
      rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
      show (N : ℝ) ≤ (N : ℝ) + Real.logb 2 lam⁻¹
      linarith
    have h1 := (hratio (N : ℝ≥0) T hle).1
    have hpos : 0 < c₁ * (2 : ℝ) ^ ((χ p - 1) * ((T : ℝ) - (N : ℝ≥0))) := by positivity
    refine (inv_anti₀ hpos h1).trans ?_
    rw [mul_inv, ← Real.rpow_neg (by norm_num)]
    gcongr
    · norm_num
    · rw [NNReal.coe_natCast]
      have hTN : (T : ℝ) - N = Real.logb 2 lam⁻¹ := by
        show (N : ℝ) + Real.logb 2 lam⁻¹ - N = _
        ring
      rw [hTN]
      calc -((χ p - 1) * Real.logb 2 lam⁻¹) ≤ |χ p - 1| * Real.logb 2 lam⁻¹ := by
            rw [← neg_mul]; gcongr; exact neg_le_abs _
        _ ≤ |χ p - 1| * 1 := by gcongr
        _ = |χ p - 1| := mul_one _
  -- the inverse factor's `q`-th power
  have hfac : ∀ h, ENNReal.ofReal (t131mbFactor p s N lam h)⁻¹ ^ q ≤
      ENNReal.ofReal (Kr ^ q) * ENNReal.ofReal (Real.exp (t * sphereAvg h lam 0)) := by
    intro h
    have hf0 := t131mb_factor_pos p (s := s) (N := N) hlam0 h
    rw [ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hf0.le) hq,
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hinv : (t131mbFactor p s N lam h)⁻¹ =
        (a p (dyadicScale (N : ℝ≥0)) / a p s)⁻¹ * lam⁻¹ *
          Real.exp (-(p.ξ.1 * sphereAvg h lam 0)) := by
      unfold t131mbFactor
      rw [mul_inv, mul_inv, Real.exp_neg]
    have hb : (t131mbFactor p s N lam h)⁻¹ ≤ Kr * Real.exp (-(p.ξ.1 * sphereAvg h lam 0)) := by
      rw [hinv, hKr]
      have h0 : 0 ≤ (a p (dyadicScale (N : ℝ≥0)) / a p s)⁻¹ :=
        inv_nonneg.mpr (div_nonneg (a_pos p _).le (a_pos p s).le)
      calc (a p (dyadicScale (N : ℝ≥0)) / a p s)⁻¹ * lam⁻¹ *
            Real.exp (-(p.ξ.1 * sphereAvg h lam 0))
          ≤ (c₁⁻¹ * (2 : ℝ) ^ |χ p - 1|) * 2 * Real.exp (-(p.ξ.1 * sphereAvg h lam 0)) := by
            gcongr
        _ = _ := by ring
    calc ((t131mbFactor p s N lam h)⁻¹) ^ q
        ≤ (Kr * Real.exp (-(p.ξ.1 * sphereAvg h lam 0))) ^ q :=
          Real.rpow_le_rpow (inv_nonneg.mpr hf0.le) hb hq
      _ = Kr ^ q * Real.exp (t * sphereAvg h lam 0) := by
          rw [Real.mul_rpow hKr0.le (Real.exp_pos _).le, ← Real.exp_mul, htdef]
          ring_nf
  have hexpm : Measurable fun h : Distribution p.d =>
      ENNReal.ofReal (Real.exp (t * sphereAvg h lam 0)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((HigherDimLQGMetric.measurable_sphereAvg_left lam 0).const_mul t))
  have hexp : ∫⁻ h, ENNReal.ofReal (Real.exp (t * sphereAvg h lam 0)) ∂μ ≤ ENNReal.ofReal Ce := by
    have h1 := GMCTilings.IsNormalizedLGF.lintegral_exp_sphereAvg_le hd2
      (s19_isNormalizedLGF_id p) t (R := 0) (z := 0) (by simp) hlam0 hlamI.2
    refine h1.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    have hlog : Real.log (1 / lam) ≤ Real.log 2 := by
      apply Real.log_le_log (by positivity)
      rw [one_div]; exact hlinv2
    have ht2 : 0 ≤ t ^ 2 / 2 := by positivity
    gcongr
  have hfacm : Measurable fun h : Distribution p.d =>
      ENNReal.ofReal (t131mbFactor p s N lam h)⁻¹ ^ q := by
    unfold t131mbFactor
    exact (ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp
      ((HigherDimLQGMetric.measurable_sphereAvg_left lam 0).const_mul _))).inv).pow_const q
  have hmapeq : ∫⁻ g, t131mDilCore p z R ε j N lam g ^ (m : ℝ) ∂μ =
      ∫⁻ h, t131mDilCore p z R ε j N lam (Tm h) ^ (m : ℝ) ∂μ := by
    have hf : AEMeasurable (fun g => t131mDilCore p z R ε j N lam g ^ (m : ℝ)) (μ.map Tm) := by
      rw [hmap]; exact (t131mb_dilCore_aemeasurable p z R ε j N lam).pow_const _
    rw [← lintegral_map' hf hTmm.aemeasurable, hmap]
  have hpreq : ∫⁻ h, t131mPrelimitCore p z R ε j s h ^ q ∂μ ≤ M₂ := by
    rw [← hqc]; exact hpre
  rw [hmapeq]
  calc ∫⁻ h, t131mDilCore p z R ε j N lam (Tm h) ^ (m : ℝ) ∂μ
      ≤ ∫⁻ h, (ENNReal.ofReal (t131mbFactor p s N lam h)⁻¹ *
          t131mPrelimitCore p z R ε j s h) ^ (m : ℝ) ∂μ := by
        refine lintegral_mono fun h => ?_
        exact ENNReal.rpow_le_rpow (t131mb_dilCore_le_prelimitCore p z R ε j hlam0 hsl h)
          (Nat.cast_nonneg m)
    _ ≤ ∫⁻ h, (ENNReal.ofReal (t131mbFactor p s N lam h)⁻¹ ^ q +
          t131mPrelimitCore p z R ε j s h ^ q) ∂μ :=
        lintegral_mono fun h => t131mb_mul_rpow_le _ _ (Nat.cast_nonneg m)
    _ = ∫⁻ h, ENNReal.ofReal (t131mbFactor p s N lam h)⁻¹ ^ q ∂μ +
          ∫⁻ h, t131mPrelimitCore p z R ε j s h ^ q ∂μ := lintegral_add_left hfacm _
    _ ≤ ENNReal.ofReal (Kr ^ q) * ENNReal.ofReal Ce + M₂ := by
        refine add_le_add ?_ hpreq
        calc ∫⁻ h, ENNReal.ofReal (t131mbFactor p s N lam h)⁻¹ ^ q ∂μ
            ≤ ∫⁻ h, ENNReal.ofReal (Kr ^ q) * ENNReal.ofReal (Real.exp (t * sphereAvg h lam 0)) ∂μ :=
              lintegral_mono hfac
          _ = ENNReal.ofReal (Kr ^ q) * ∫⁻ h, ENNReal.ofReal (Real.exp (t * sphereAvg h lam 0)) ∂μ :=
              lintegral_const_mul _ hexpm
          _ ≤ _ := by gcongr

/-- **The named input is exactly the target** (given `0 < Q p`): the real-cutoff moments of the
clipped cores are equivalent to the dyadic moments of the dilated cores, uniformly in `λ ∈ [1/2, 1]`. -/
theorem t131m_dyadicMoments_iff (p : Parameters) (hQ : 0 < Q p) :
    T131MDyadicDilatedPrelimitMoments p ↔ T131MPrelimitCoreMoments p :=
  ⟨t131m_prelimitCoreMoments_of_dyadicMoments p hQ,
    t131m_dyadicMoments_of_prelimitEst p (s09_uniformEstimates_holds p hQ)⟩

end Moments

/-! ## Dilation invariance and the Weyl comparison on arbitrary sets -/

section Dilation

variable {d : ℕ}

open scoped Pointwise

theorem t131mb_csi_eq_top_left {X : Type*} (D : X → X → ℝ≥0∞) {K : Set X} {x : X} (hx : x ∉ K)
    (y : X) : Appendix.constrainedSpeedInf D K x y = ⊤ := by
  unfold Appendix.constrainedSpeedInf
  refine iInf_eq_top.mpr fun c => iInf_eq_top.mpr fun P => iInf_eq_top.mpr fun h0 => ?_
  exact absurd (h0 ▸ (P 0).2) hx

theorem t131mb_csi_eq_top_right {X : Type*} (D : X → X → ℝ≥0∞) {K : Set X} (x : X) {y : X}
    (hy : y ∉ K) : Appendix.constrainedSpeedInf D K x y = ⊤ := by
  unfold Appendix.constrainedSpeedInf
  refine iInf_eq_top.mpr fun c => iInf_eq_top.mpr fun P => iInf_eq_top.mpr fun _ =>
    iInf_eq_top.mpr fun h1 => ?_
  exact absurd (h1 ▸ (P 1).2) hy

/-- Constant factors pass through constrained speeds. -/
theorem t131mb_csi_const_mul {X : Type*} (D : X → X → ℝ≥0∞) {k : ℝ≥0} (hk : 0 < k) (K : Set X)
    (x y : X) : Appendix.constrainedSpeedInf (fun u v => (k : ℝ≥0∞) * D u v) K x y =
      (k : ℝ≥0∞) * Appendix.constrainedSpeedInf D K x y := by
  have hk0 : (k : ℝ≥0∞) ≠ 0 := by simpa using hk.ne'
  apply le_antisymm
  · exact t131mb_csi_le_mul hk (fun u v => le_rfl) K x y
  · have h := t131mb_csi_le_mul (ρ := D) (ρ' := fun u v => (k : ℝ≥0∞) * D u v) (inv_pos.mpr hk)
      (fun u v => by
        rw [ENNReal.coe_inv hk.ne', ← mul_assoc, ENNReal.inv_mul_cancel hk0 ENNReal.coe_ne_top,
          one_mul]) K x y
    calc (k : ℝ≥0∞) * Appendix.constrainedSpeedInf D K x y
        ≤ (k : ℝ≥0∞) * (((k⁻¹ : ℝ≥0) : ℝ≥0∞) * Appendix.constrainedSpeedInf
            (fun u v => (k : ℝ≥0∞) * D u v) K x y) := by gcongr
      _ = _ := by
          rw [ENNReal.coe_inv hk.ne', ← mul_assoc, ENNReal.mul_inv_cancel hk0 ENNReal.coe_ne_top,
            one_mul]

/-- **Constrained speeds are invariant under a bijection of the space.** -/
theorem t131mb_csi_comp {X : Type*} (φ ψ : X → X) (hψφ : ∀ x, ψ (φ x) = x)
    (hφψ : ∀ x, φ (ψ x) = x) (D : X → X → ℝ≥0∞) (K : Set X) (x y : X) :
    Appendix.constrainedSpeedInf (fun u v => D (φ u) (φ v)) K x y =
      Appendix.constrainedSpeedInf D (φ '' K) (φ x) (φ y) := by
  apply le_antisymm
  · unfold Appendix.constrainedSpeedInf
    refine le_iInf fun c => le_iInf fun P' => le_iInf fun h0 => le_iInf fun h1 =>
      le_iInf fun hl => ?_
    have hmem : ∀ t, ψ (P' t : X) ∈ K := fun t => by
      obtain ⟨u, hu, hu'⟩ := (P' t).2
      rw [← hu', hψφ]; exact hu
    let P : unitInterval → K := fun t => ⟨ψ (P' t), hmem t⟩
    have hP0 : (P 0 : X) = x := by
      show ψ (P' 0 : X) = x
      rw [h0, hψφ]
    have hP1 : (P 1 : X) = y := by
      show ψ (P' 1 : X) = y
      rw [h1, hψφ]
    have hPl : ∀ s t, D (φ (P s)) (φ (P t)) ≤ (c : ℝ≥0∞) * edist s t := fun s t => by
      show D (φ (ψ (P' s))) (φ (ψ (P' t))) ≤ _
      rw [hφψ, hφψ]; exact hl s t
    have hle : (⨅ (c' : ℝ≥0) (Q : unitInterval → K) (_ : (Q 0 : X) = x) (_ : (Q 1 : X) = y)
        (_ : ∀ s t, D (φ (Q s)) (φ (Q t)) ≤ (c' : ℝ≥0∞) * edist s t), (c' : ℝ≥0∞)) ≤ c := by
      refine iInf_le_of_le c ?_
      refine iInf_le_of_le P ?_
      refine iInf_le_of_le hP0 ?_
      refine iInf_le_of_le hP1 ?_
      exact iInf_le_of_le hPl le_rfl
    exact hle
  · unfold Appendix.constrainedSpeedInf
    refine le_iInf fun c => le_iInf fun P => le_iInf fun h0 => le_iInf fun h1 =>
      le_iInf fun hl => ?_
    let P' : unitInterval → φ '' K := fun t => ⟨φ (P t), mem_image_of_mem φ (P t).2⟩
    have hP0 : (P' 0 : X) = φ x := by
      show φ (P 0 : X) = φ x
      rw [h0]
    have hP1 : (P' 1 : X) = φ y := by
      show φ (P 1 : X) = φ y
      rw [h1]
    have hle : (⨅ (c' : ℝ≥0) (Q : unitInterval → φ '' K) (_ : (Q 0 : X) = φ x)
        (_ : (Q 1 : X) = φ y)
        (_ : ∀ s t, D (Q s) (Q t) ≤ (c' : ℝ≥0∞) * edist s t), (c' : ℝ≥0∞)) ≤ c := by
      refine iInf_le_of_le c ?_
      refine iInf_le_of_le P' ?_
      refine iInf_le_of_le hP0 ?_
      refine iInf_le_of_le hP1 ?_
      exact iInf_le_of_le (fun s t => hl s t) le_rfl
    exact hle

/-- **Core excesses under a homeomorphism**: the core of `ρ ∘ (φ × φ)` on `(K, hole, outer)` is at
most the core of `ρ` on the images `(φ K, φ hole, φ outer)`. -/
theorem t131mb_localCoreExcess_comp_le (φ : Space d ≃ₜ Space d) (ρ : Space d → Space d → ℝ≥0∞)
    (K hole outer : Set (Space d)) (ε s : ℝ) :
    localCoreExcess (fun u v => ρ (φ u) (φ v)) K hole outer ε s ≤
      localCoreExcess ρ (φ '' K) (φ '' hole) (φ '' outer) ε s := by
  refine iSup₂_le fun x hx => ?_
  obtain ⟨⟨P, Q⟩, M⟩ := x
  obtain ⟨hP, hQ, hPl, hQl⟩ := hx
  have harm : ∀ {R : CurveCode d}, IsArmCode K hole outer R →
      IsArmCode (φ '' K) (φ '' hole) (φ '' outer) ((φ : C(Space d, Space d)).comp R) := by
    intro R hR
    obtain ⟨h1, h2, h3⟩ := hR
    refine ⟨fun t => mem_image_of_mem φ (h1 t), mem_image_of_mem φ h2, fun h => h3 ?_⟩
    exact φ.injective.mem_set_image.mp h
  have hadm : AdmissiblePair ρ (φ '' K) (φ '' hole) (φ '' outer)
      ((((φ : C(Space d, Space d)).comp P), ((φ : C(Space d, Space d)).comp Q)), M) :=
    ⟨harm hP, harm hQ, hPl, hQl⟩
  refine le_iSup₂_of_le ((((φ : C(Space d, Space d)).comp P, (φ : C(Space d, Space d)).comp Q), M) :
    (CurveCode d × CurveCode d) × ℕ) hadm (le_of_eq ?_)
  have hd : codeSetDist (fun u v => ρ (φ u) (φ v)) K P Q =
      codeSetDist ρ (φ '' K) ((φ : C(Space d, Space d)).comp P)
        ((φ : C(Space d, Space d)).comp Q) := by
    unfold codeSetDist
    exact iInf_congr fun uv =>
      t131mb_csi_comp φ φ.symm φ.symm_apply_apply φ.apply_symm_apply ρ K _ _
  have hl : ∀ R : CurveCode d, codeLen (fun u v => ρ (φ u) (φ v)) R =
      codeLen ρ ((φ : C(Space d, Space d)).comp R) := fun R => rfl
  show coreExcessValue _ K ε s P Q = coreExcessValue ρ (φ '' K) ε s _ _
  unfold coreExcessValue
  rw [hd, hl P, hl Q]

/-- **Weyl comparison of constrained speeds on any set** (upper): a weight at most `c` on `U`
multiplies the `U`-constrained speeds by at most `c`. -/
theorem t131mb_csi_weighted_le (D : ExtMetric (Space d)) (w : Space d → ℝ)
    (hw : Continuous (w ∘ D.val)) (hpos : ∀ x, 0 < w x) (U : Set (Space d)) {c : ℝ} (hc : 0 < c)
    (hwU : ∀ z ∈ U, w z ≤ c) (x y : Space d) :
    Appendix.constrainedSpeedInf (fun u v => D.weighted w hw hpos (u, v)) U x y ≤
      ENNReal.ofReal c * Appendix.constrainedSpeedInf (fun u v => D (u, v)) U x y := by
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  by_cases hx : x ∈ U
  · by_cases hy : y ∈ U
    · rw [← t21r2_localRho_eq_csi, ← t21r2_localRho_eq_csi]
      have e1 : S15.localRho (D.weighted w hw hpos) U x y =
          (D.weighted w hw hpos).internal U (⟨x, hx⟩, ⟨y, hy⟩) := rfl
      have e2 : S15.localRho D U x y = D.internal U (⟨x, hx⟩, ⟨y, hy⟩) := rfl
      rw [e1, e2, ExtMetric.internal_weighted, ← ExtMetric.weightedDistOn_const D U hc]
      exact ExtMetric.weightedDistOn_mono_weight D U hwU _
    · rw [t131mb_csi_eq_top_right (fun u v => D (u, v)) x hy, ENNReal.mul_top hc0]
      exact le_top
  · rw [t131mb_csi_eq_top_left (fun u v => D (u, v)) hx y, ENNReal.mul_top hc0]
    exact le_top

/-- **Weyl comparison of constrained speeds on any set** (lower). -/
theorem t131mb_le_csi_weighted (D : ExtMetric (Space d)) (w : Space d → ℝ)
    (hw : Continuous (w ∘ D.val)) (hpos : ∀ x, 0 < w x) (U : Set (Space d)) {c : ℝ} (hc : 0 < c)
    (hwU : ∀ z ∈ U, c ≤ w z) (x y : Space d) :
    ENNReal.ofReal c * Appendix.constrainedSpeedInf (fun u v => D (u, v)) U x y ≤
      Appendix.constrainedSpeedInf (fun u v => D.weighted w hw hpos (u, v)) U x y := by
  by_cases hx : x ∈ U
  · by_cases hy : y ∈ U
    · rw [← t21r2_localRho_eq_csi, ← t21r2_localRho_eq_csi]
      have e1 : S15.localRho (D.weighted w hw hpos) U x y =
          (D.weighted w hw hpos).internal U (⟨x, hx⟩, ⟨y, hy⟩) := rfl
      have e2 : S15.localRho D U x y = D.internal U (⟨x, hx⟩, ⟨y, hy⟩) := rfl
      rw [e1, e2, ExtMetric.internal_weighted, ← ExtMetric.weightedDistOn_const D U hc]
      exact ExtMetric.weightedDistOn_mono_weight D U hwU _
    · rw [t131mb_csi_eq_top_right (fun u v => D.weighted w hw hpos (u, v)) x hy]
      exact le_top
  · rw [t131mb_csi_eq_top_left (fun u v => D.weighted w hw hpos (u, v)) hx y]
    exact le_top

/-- The LFPP distance of `h + f` is the `e^{ξ (f∗ρ_ε)}`-weighting of the LFPP metric of `h`
(the prelimit Weyl identity on the whole space). -/
theorem t131mb_lfppDistance_addFun_eq (ξ : ℝ) (ρ : Mollifier d) (ε : Scale) (h : Distribution d)
    (f : C(Space d, ℝ)) (u v : Space d) :
    lfppDistance ξ ρ ε (addFun h f) u v =
      (approximationLSCMetric ξ ρ ε h).toExtMetric.weighted
        (fun z => Real.exp (ξ * perturbationMollified ρ ε f z))
        (continuous_approximation_weight ξ ρ ε h _
          (Real.continuous_exp.comp (continuous_const.mul
            (perturbationMollified ρ ε f).continuous)))
        (fun _ => Real.exp_pos _) (u, v) := by
  have h1 := approximation_weighted_internal_eq_lfppDistanceIn ξ ρ ε h f isOpen_univ
    ⟨u, mem_univ u⟩ ⟨v, mem_univ v⟩
  rw [ExtMetric.internal_univ _ (ExtMetric.weighted_isLength _ _ _ _)] at h1
  exact h1.symm

/-- The `δ`-buffered cube of radius `r` lies in the cube of radius `r + δ`. -/
theorem t131mb_cthickening_cbox_subset {r δ : ℝ} (hδ : 0 ≤ δ) :
    cthickening δ (HigherDimLFPP.DGZ.cbox (0 : Space d) r) ⊆
      HigherDimLFPP.DGZ.cbox (0 : Space d) (r + δ) := by
  intro x hx i
  rw [mem_cthickening_iff] at hx
  simp only [PiLp.zero_apply, sub_zero]
  refine le_of_forall_pos_lt_add fun e he => ?_
  have hlt : infEDist x (HigherDimLFPP.DGZ.cbox (0 : Space d) r) < ENNReal.ofReal (δ + e) :=
    hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  obtain ⟨y, hy, hxy⟩ := infEDist_lt_iff.mp hlt
  rw [edist_dist] at hxy
  have hd : dist x y < δ + e := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hxy
  have h1 := s08_abs_sub_le_dist x y i
  have h2 := hy i
  simp only [PiLp.zero_apply, sub_zero] at h2
  have := abs_sub_abs_le_abs_sub (x i) (y i)
  linarith

/-- Points of the dilated buffered region have coordinates at most `130`. -/
theorem t131mb_dil_coord (z : Space d) (R : ℝ) (j : ℕ) {lam : ℝ} (hlam : lam ∈ Icc (1 / 2 : ℝ) 1)
    {w : Space d} (hw : w ∈ lam⁻¹ • cthickening (t131mBuf j) (t21r4UnitRegion z R)) (i : Fin d) :
    |w i| ≤ 130 := by
  obtain ⟨y, hy, hyw⟩ := Set.mem_smul_set.mp hw
  subst hyw
  have hlam0 : 0 < lam := lt_of_lt_of_le (by norm_num) hlam.1
  have hb0 : 0 ≤ t131mBuf j := (t131mBuf_pos j).le
  have hb1 : t131mBuf j ≤ 1 := by
    unfold t131mBuf
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  have hreg : t21r4UnitRegion z R ⊆ HigherDimLFPP.DGZ.cbox (0 : Space d) 64 := by
    unfold t21r4UnitRegion
    exact Set.inter_subset_left.trans Set.sdiff_subset
  have hsub : cthickening (t131mBuf j) (t21r4UnitRegion z R) ⊆
      HigherDimLFPP.DGZ.cbox (0 : Space d) (64 + t131mBuf j) :=
    (cthickening_subset_of_subset _ hreg).trans (t131mb_cthickening_cbox_subset hb0)
  have hy' : |y i - (0 : Space d) i| ≤ 64 + t131mBuf j := hsub hy i
  rw [PiLp.zero_apply, sub_zero] at hy'
  have hsm : (lam⁻¹ • y) i = lam⁻¹ * y i := rfl
  rw [hsm, abs_mul, abs_inv, abs_of_pos hlam0]
  have hinv : lam⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hlam0 two_pos]; linarith [hlam.1]
  calc lam⁻¹ * |y i| ≤ 2 * (64 + t131mBuf j) := by
        apply mul_le_mul hinv hy' (abs_nonneg _) (by norm_num)
    _ ≤ 130 := by linarith

end Dilation

/-! ## The fine field against the pinned field, pathwise -/

section SourcePathwise

open scoped Pointwise

variable (p : Parameters)

/-- **The fine-model dilated buffered core** (the source form of round 5's clipped cores, §8's
object): the intrinsic core excess, for the fine-field prelimit metric `D_N(ω)` of
`s08_clip_srcModel_pinned`, of the buffered clipped region, hole and outer set all scaled by
`λ⁻¹ ∈ [1, 2]`. At `λ = 1` it is `t131mBufCore (s08PrelimitMetric …)` (`t131mSrcDilCore_one`). -/
def t131mSrcDilCore (z : Space p.d) (R ε : ℝ) (j N : ℕ) (lam : ℝ) (ω : SrcΩ) : ℝ≥0∞ :=
  localCoreExcess
    (localRho (s08PrelimitMetric p.ξ.1 p.ρ (srcFineAt p.d stdUnit) N ω)
      (lam⁻¹ • cthickening (t131mBuf j) (t21r4UnitRegion z R)))
    (lam⁻¹ • cthickening (t131mBuf j) (t21r4UnitRegion z R))
    (lam⁻¹ • cthickening (t131mBuf j) (HigherDimLFPP.DGZ.cbox (0 : Space p.d) 1))
    (lam⁻¹ • (cthickening (t131mBuf j) (HigherDimLFPP.DGZ.obox (0 : Space p.d) 64)ᶜ)ᶜ) ε 1

/-- At `λ = 1` the fine-model dilated core is round 5's buffered clipped core of the fine model. -/
theorem t131mSrcDilCore_one (z : Space p.d) (R ε : ℝ) (j N : ℕ) (ω : SrcΩ) :
    t131mSrcDilCore p z R ε j N 1 ω =
      t131mBufCore (s08PrelimitMetric p.ξ.1 p.ρ (srcFineAt p.d stdUnit) N ω)
        (t21r4UnitRegion z R) (HigherDimLFPP.DGZ.cbox (0 : Space p.d) 1)
        (HigherDimLFPP.DGZ.obox (0 : Space p.d) 64) ε j := by
  unfold t131mSrcDilCore t131mBufCore
  simp only [inv_one, one_smul]

/-- The comparison variable: `Z⁺ = max(Z_{130}, 0)`, `Z_{130} = sup_{cbox 0 (130 + Rρ)} |corr|`. -/
def t131mbZ (Rρ : ℝ) (ω : SrcΩ) : ℝ := max (s10mZR p 130 Rρ ω) 0

theorem t131mb_measurable_Z (Rρ : ℝ) : Measurable (t131mbZ p Rρ) :=
  (s10m_measurable_ZR p 130 Rρ).max measurable_const

/-- **Pathwise fine-to-pinned comparison of the dilated cores.** For the pinned field `h = srcField ω`
the dyadic dilated core is at most `a_N⁻¹ e^{ξ Z⁺}` times the fine-model dilated core at the
relative coefficient `ε e^{-2 ξ Z⁺}`: on the dilated region the pinned mollified field is the fine
one plus the mollified correction, of size at most `Z⁺` (prelimit Weyl identity and the Weyl
comparison of constrained speeds); the core comparison costs the factor `e^{2 ξ Z⁺}` in `ε`. -/
theorem t131mb_dilCore_src_le (z : Space p.d) (R ε : ℝ) (j N : ℕ) {lam : ℝ}
    (hlam : lam ∈ Icc (1 / 2 : ℝ) 1) {Rρ : ℝ} (hRρ0 : 0 ≤ Rρ)
    (hRρ : ∀ v, Rρ ≤ ‖v‖ → p.ρ.1 v = 0) (ω : SrcΩ) :
    t131mDilCore p z R ε j N lam (srcField p.d ω) ≤
      ENNReal.ofReal ((a p (dyadicScale (N : ℝ≥0)))⁻¹ * Real.exp (p.ξ.1 * t131mbZ p Rρ ω)) *
        t131mSrcDilCore p z R (ε / Real.exp (2 * p.ξ.1 * t131mbZ p Rρ ω)) j N lam ω := by
  have hξ : 0 < p.ξ.1 := p.ξ.2
  have hlam0 : 0 < lam := lt_of_lt_of_le (by norm_num) hlam.1
  set Zp := t131mbZ p Rρ ω with hZp
  have hZp0 : 0 ≤ Zp := le_max_right _ _
  set aN := a p (dyadicScale (N : ℝ≥0)) with haN
  have haN0 : 0 < aN := a_pos p _
  set E := s08PrelimitMetric p.ξ.1 p.ρ (srcFineAt p.d stdUnit) N ω with hE
  set ψ := perturbationMollified p.ρ (dyadicScale (N : ℝ≥0)) (srcCorrAt p.d stdUnit ω) with hψ
  have hwc : Continuous ((fun z => Real.exp (p.ξ.1 * ψ z)) ∘ E.val) :=
    continuous_approximation_weight _ _ _ _ _
      (Real.continuous_exp.comp (continuous_const.mul ψ.continuous))
  have hwp : ∀ z, 0 < Real.exp (p.ξ.1 * ψ z) := fun _ => Real.exp_pos _
  set W := E.weighted (fun z => Real.exp (p.ξ.1 * ψ z)) hwc hwp with hW
  have hWd : ∀ u v, lfppDistance p.ξ.1 p.ρ (dyadicScale (N : ℝ≥0)) (srcField p.d ω) u v =
      W (u, v) := by
    intro u v
    rw [srcField_eq_addFun p.d stdUnit ω]
    exact t131mb_lfppDistance_addFun_eq _ _ _ _ _ u v
  -- the dilation
  set φ : Space p.d ≃ₜ Space p.d := Homeomorph.smulOfNeZero lam⁻¹ (inv_ne_zero hlam0.ne')
    with hφ
  have hφapp : ∀ u, φ u = lam⁻¹ • u := fun u => rfl
  have hφfun : (⇑φ : Space p.d → Space p.d) = fun x => lam⁻¹ • x := rfl
  have himg : ∀ S : Set (Space p.d), φ '' S = lam⁻¹ • S := fun S => by
    rw [hφfun]; exact Set.image_smul
  set Kb := cthickening (t131mBuf j) (t21r4UnitRegion z R) with hKb
  -- the correction on the dilated region
  have hψb : ∀ w ∈ φ '' Kb, |ψ w| ≤ Zp := by
    intro w hw
    rw [himg] at hw
    have hc := fun i => t131mb_dil_coord z R j hlam hw i
    have h := t08vu_close hRρ0 hRρ N ω (R := 130) w hc
    have e1 : sourceStationary p.ρ (srcFineAt p.d stdUnit) (N : ℝ≥0) ω w =
        mollify p.ρ (dyadicScale (N : ℝ≥0)) (srcFineAt p.d stdUnit ω) w := rfl
    have e2 : ψ w = mollify p.ρ (dyadicScale (N : ℝ≥0)) (ofCont (srcCorrAt p.d stdUnit ω)) w := rfl
    rw [srcField_eq_addFun p.d stdUnit ω, mollify_addFun, e1] at h
    rw [e2]
    have h' : |mollify p.ρ (dyadicScale (N : ℝ≥0)) (ofCont (srcCorrAt p.d stdUnit ω)) w| ≤
        s10mZR p 130 Rρ ω := by
      have hx : mollify p.ρ (dyadicScale (N : ℝ≥0)) (srcFineAt p.d stdUnit ω) w +
          mollify p.ρ (dyadicScale (N : ℝ≥0)) (ofCont (srcCorrAt p.d stdUnit ω)) w -
          mollify p.ρ (dyadicScale (N : ℝ≥0)) (srcFineAt p.d stdUnit ω) w =
          mollify p.ρ (dyadicScale (N : ℝ≥0)) (ofCont (srcCorrAt p.d stdUnit ω)) w := by ring
      rw [hx] at h
      exact h
    exact h'.trans (le_max_left _ _)
  have hwU : ∀ w ∈ φ '' Kb, Real.exp (p.ξ.1 * ψ w) ≤ Real.exp (p.ξ.1 * Zp) := fun w hw =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hψb w hw)) hξ.le)
  have hwL : ∀ w ∈ φ '' Kb, Real.exp (-(p.ξ.1 * Zp)) ≤ Real.exp (p.ξ.1 * ψ w) := fun w hw => by
    apply Real.exp_le_exp.mpr
    have h1 := neg_abs_le (ψ w)
    have h2 := hψb w hw
    nlinarith
  -- the constrained speeds
  set kN : ℝ≥0 := (aN⁻¹).toNNReal with hkN
  have hkN0 : 0 < kN := Real.toNNReal_pos.mpr (inv_pos.mpr haN0)
  have hkNe : ENNReal.ofReal aN⁻¹ = (kN : ℝ≥0∞) := rfl
  set ρ := Appendix.constrainedSpeedInf
    (fun u v => normalizedLFPP p (dyadicScale (N : ℝ≥0)) (srcField p.d ω) (lam⁻¹ • u, lam⁻¹ • v))
    Kb with hρdef
  set σ : Space p.d → Space p.d → ℝ≥0∞ := fun x y =>
    Appendix.constrainedSpeedInf (fun u v => W (u, v)) (φ '' Kb) (φ x) (φ y) with hσ
  set τ : Space p.d → Space p.d → ℝ≥0∞ := fun x y =>
    Appendix.constrainedSpeedInf (fun u v => E (u, v)) (φ '' Kb) (φ x) (φ y) with hτ
  have hρσ : ∀ x y, ρ x y = (kN : ℝ≥0∞) * σ x y := by
    intro x y
    have hfun : (fun u v => normalizedLFPP p (dyadicScale (N : ℝ≥0)) (srcField p.d ω)
        (lam⁻¹ • u, lam⁻¹ • v)) =
        fun u v => (kN : ℝ≥0∞) * (fun u v => W (u, v)) (φ u) (φ v) := by
      funext u v
      unfold normalizedLFPP
      rw [hWd]
      rfl
    rw [hρdef, hfun, t131mb_csi_const_mul _ hkN0]
    congr 1
    exact t131mb_csi_comp φ φ.symm φ.symm_apply_apply φ.apply_symm_apply (fun u v => W (u, v)) Kb x y
  have hστ : ∀ x y, σ x y ≤ ENNReal.ofReal (Real.exp (p.ξ.1 * Zp)) * τ x y := fun x y =>
    t131mb_csi_weighted_le E _ hwc hwp _ (Real.exp_pos _) hwU _ _
  have hτσ : ∀ x y, ENNReal.ofReal (Real.exp (-(p.ξ.1 * Zp))) * τ x y ≤ σ x y := fun x y =>
    t131mb_le_csi_weighted E _ hwc hwp _ (Real.exp_pos _) hwL _ _
  set ρ' : Space p.d → Space p.d → ℝ≥0∞ := fun x y => localRho E (φ '' Kb) (φ x) (φ y) with hρ'
  have hρ'τ : ∀ x y, ρ' x y = τ x y := fun x y => t21r2_localRho_eq_csi E _ _ _
  -- the two comparison constants
  set A : ℝ≥0 := (aN⁻¹ * Real.exp (p.ξ.1 * Zp)).toNNReal with hA
  set B : ℝ≥0 := (aN * Real.exp (p.ξ.1 * Zp)).toNNReal with hB
  have hA0 : 0 < A := Real.toNNReal_pos.mpr (by positivity)
  have hB0 : 0 < B := Real.toNNReal_pos.mpr (by positivity)
  have hAe : (A : ℝ≥0∞) = (kN : ℝ≥0∞) * ENNReal.ofReal (Real.exp (p.ξ.1 * Zp)) := by
    rw [← hkNe, ← ENNReal.ofReal_mul (inv_nonneg.mpr haN0.le)]; rfl
  have hBe : (B : ℝ≥0∞) = ENNReal.ofReal (Real.exp (p.ξ.1 * Zp)) * ENNReal.ofReal aN := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]; rfl
  have hone : ENNReal.ofReal aN * (kN : ℝ≥0∞) = 1 := by
    rw [← hkNe, ← ENNReal.ofReal_mul haN0.le, mul_inv_cancel₀ haN0.ne', ENNReal.ofReal_one]
  have hone' : ENNReal.ofReal (Real.exp (p.ξ.1 * Zp)) *
      ENNReal.ofReal (Real.exp (-(p.ξ.1 * Zp))) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      ENNReal.ofReal_one]
  have hAρ : ∀ x y, ρ x y ≤ (A : ℝ≥0∞) * ρ' x y := by
    intro x y
    rw [hρσ, hρ'τ, hAe, mul_assoc]
    gcongr
    exact hστ x y
  have hBρ : ∀ x y, ρ' x y ≤ (B : ℝ≥0∞) * ρ x y := by
    intro x y
    rw [hρσ, hρ'τ, hBe]
    calc τ x y = ENNReal.ofReal (Real.exp (p.ξ.1 * Zp)) *
          (ENNReal.ofReal (Real.exp (-(p.ξ.1 * Zp))) * τ x y) := by
          rw [← mul_assoc, hone', one_mul]
      _ ≤ ENNReal.ofReal (Real.exp (p.ξ.1 * Zp)) * σ x y := by gcongr; exact hτσ x y
      _ = ENNReal.ofReal (Real.exp (p.ξ.1 * Zp)) * (ENNReal.ofReal aN * ((kN : ℝ≥0∞) * σ x y)) := by
          rw [← mul_assoc (ENNReal.ofReal aN), hone, one_mul]
      _ = _ := by ring
  -- the core comparison and the dilation of the sets
  have hAB : ((A : ℝ) * (B : ℝ)) = Real.exp (2 * p.ξ.1 * Zp) := by
    rw [hA, hB, Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
    rw [show (2 * p.ξ.1 * Zp) = p.ξ.1 * Zp + p.ξ.1 * Zp by ring, Real.exp_add]
    field_simp
  have h1 := t131mb_localCoreExcess_le hA0 hB0 hAρ hBρ Kb
    (cthickening (t131mBuf j) (HigherDimLFPP.DGZ.cbox (0 : Space p.d) 1))
    (cthickening (t131mBuf j) (HigherDimLFPP.DGZ.obox (0 : Space p.d) 64)ᶜ)ᶜ ε 1
  have h2 := t131mb_localCoreExcess_comp_le φ (localRho E (φ '' Kb)) Kb
    (cthickening (t131mBuf j) (HigherDimLFPP.DGZ.cbox (0 : Space p.d) 1))
    (cthickening (t131mBuf j) (HigherDimLFPP.DGZ.obox (0 : Space p.d) 64)ᶜ)ᶜ
    (ε / ((A : ℝ) * (B : ℝ))) 1
  rw [hAB] at h1 h2
  rw [himg, himg, himg] at h2
  have hdil : t131mDilCore p z R ε j N lam (srcField p.d ω) =
      localCoreExcess ρ Kb (cthickening (t131mBuf j) (HigherDimLFPP.DGZ.cbox (0 : Space p.d) 1))
        (cthickening (t131mBuf j) (HigherDimLFPP.DGZ.obox (0 : Space p.d) 64)ᶜ)ᶜ ε 1 := rfl
  rw [hdil]
  refine h1.trans ?_
  have hAo : (A : ℝ≥0∞) = ENNReal.ofReal (aN⁻¹ * Real.exp (p.ξ.1 * Zp)) := rfl
  rw [hAo]
  exact mul_le_mul' le_rfl h2

end SourcePathwise

/-! ## Moments at a random depth -/

section RandomDepth

/-- `e^{u max(Z, 0)} ≤ e^{u' Z} + 1` for `0 ≤ u ≤ u'`. -/
theorem t131mb_exp_max_le {u u' Z : ℝ} (_hu : 0 ≤ u) (huu : u ≤ u') :
    Real.exp (u * max Z 0) ≤ Real.exp (u' * Z) + 1 := by
  rcases le_total Z 0 with hZ | hZ
  · rw [max_eq_right hZ, mul_zero, Real.exp_zero]
    linarith [Real.exp_pos (u' * Z)]
  · rw [max_eq_left hZ]
    have : Real.exp (u * Z) ≤ Real.exp (u' * Z) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right huu hZ)
    linarith

/-- **Moments at a random depth.** If `Y_{i,L}` has `q`-th moments at most `e^{C_q L}` for `L ≥ L₀`
(uniformly in `i`) and `Z` has every exponential moment, then at the random depth
`L(ω) = L₁ + ⌈α max(Z, 0)⌉` (`L₁ ≥ L₀`) every moment of `Y_{i, L(ω)}` is bounded uniformly in `i`:
pointwise `Y_{L(ω)}^q ≤ Σ_k e^{-β(k-1)} (e^{2 β α Z⁺} + Y_{L₁+k}^{2q})` with `β > C_{2q}`. -/
theorem t131mb_randomDepth_moments {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZm : Measurable Z)
    (hZ : ∀ t : ℝ, 0 < t → ∫⁻ ω, ENNReal.ofReal (Real.exp (t * Z ω)) ∂P < ⊤)
    {Y : ι → ℕ → Ω → ℝ≥0∞} (hYm : ∀ i L, Measurable (Y i L)) {L₀ : ℕ}
    (hY : ∀ q : ℝ, 0 < q → ∃ Cq : ℝ, ∀ i L, L₀ ≤ L →
      ∫⁻ ω, Y i L ω ^ q ∂P ≤ ENNReal.ofReal (Real.exp (Cq * L)))
    {α : ℝ} (hα : 0 ≤ α) {L₁ : ℕ} (hL₁ : L₀ ≤ L₁) {q : ℝ} (hq : 0 < q) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ i, ∫⁻ ω, Y i (L₁ + ⌈α * max (Z ω) 0⌉₊) ω ^ q ∂P ≤ M := by
  obtain ⟨C, hC⟩ := hY (2 * q) (by positivity)
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = max C 0 + 1 := ⟨_, rfl⟩
  have hβ1 : 1 ≤ β := by have := le_max_right C 0; linarith
  have hCβ : C ≤ β - 1 := by have := le_max_left C 0; linarith
  set s : ℝ := β * α with hs
  have hs0 : 0 ≤ s := by positivity
  set A : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (Real.exp ((2 * s + 1) * Z ω)) ∂P + 1 with hA
  have hAtop : A < ⊤ := ENNReal.add_lt_top.mpr ⟨hZ _ (by positivity), ENNReal.one_lt_top⟩
  set r : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-1)) with hr
  have hr1 : r < 1 := by
    rw [hr, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr
      ((Real.exp_lt_exp.mpr (show (-1 : ℝ) < 0 by norm_num)).trans_eq Real.exp_zero)
  set Kc : ℝ≥0∞ := ENNReal.ofReal (Real.exp β) *
    (A + ENNReal.ofReal (Real.exp (max C 0 * L₁))) with hKc
  refine ⟨Kc * (1 - r)⁻¹, ?_, fun i => ?_⟩
  · refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.mpr ⟨hAtop, ENNReal.ofReal_lt_top⟩)) ?_
    exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hr1)
  set f : ℕ → Ω → ℝ≥0∞ := fun k ω => ENNReal.ofReal (Real.exp (-(β * ((k : ℝ) - 1)))) *
    (ENNReal.ofReal (Real.exp (s * max (Z ω) 0)) ^ (2 : ℝ) + (Y i (L₁ + k) ω ^ q) ^ (2 : ℝ))
    with hf
  -- pointwise domination by the series
  have hpt : ∀ ω, Y i (L₁ + ⌈α * max (Z ω) 0⌉₊) ω ^ q ≤ ∑' k, f k ω := by
    intro ω
    set k := ⌈α * max (Z ω) 0⌉₊ with hk
    set Zp := max (Z ω) 0 with hZp
    have hZp0 : 0 ≤ Zp := le_max_right _ _
    have hkl : (k : ℝ) < α * Zp + 1 := Nat.ceil_lt_add_one (by positivity)
    have hfac : 1 ≤ ENNReal.ofReal (Real.exp (-(β * ((k : ℝ) - 1)))) *
        ENNReal.ofReal (Real.exp (s * Zp)) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      have h1 : β * ((k : ℝ) - 1) ≤ β * (α * Zp) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h2 : s * Zp = β * (α * Zp) := by rw [hs]; ring
      have h3 := Real.add_one_le_exp (-(β * ((k : ℝ) - 1)) + s * Zp)
      linarith
    have hsq := t131mb_mul_rpow_le (ENNReal.ofReal (Real.exp (s * Zp))) (Y i (L₁ + k) ω ^ q)
      (m := 1) zero_le_one
    rw [ENNReal.rpow_one, mul_one] at hsq
    calc Y i (L₁ + k) ω ^ q = 1 * Y i (L₁ + k) ω ^ q := (one_mul _).symm
      _ ≤ (ENNReal.ofReal (Real.exp (-(β * ((k : ℝ) - 1)))) *
            ENNReal.ofReal (Real.exp (s * Zp))) * Y i (L₁ + k) ω ^ q := by gcongr
      _ = ENNReal.ofReal (Real.exp (-(β * ((k : ℝ) - 1)))) *
            (ENNReal.ofReal (Real.exp (s * Zp)) * Y i (L₁ + k) ω ^ q) := mul_assoc _ _ _
      _ ≤ f k ω := by
            show _ ≤ ENNReal.ofReal (Real.exp (-(β * ((k : ℝ) - 1)))) *
              (ENNReal.ofReal (Real.exp (s * Zp)) ^ (2 : ℝ) + (Y i (L₁ + k) ω ^ q) ^ (2 : ℝ))
            exact mul_le_mul' le_rfl hsq
      _ ≤ ∑' k, f k ω := ENNReal.le_tsum (f := fun k => f k ω) k
  -- each summand
  have hfm : ∀ k, Measurable (f k) := by
    intro k
    refine measurable_const.mul (Measurable.add ?_ (((hYm i _).pow_const q).pow_const _))
    exact (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((hZm.max measurable_const).const_mul s))).pow_const _
  have hfirst : ∫⁻ ω, ENNReal.ofReal (Real.exp (s * max (Z ω) 0)) ^ (2 : ℝ) ∂P ≤ A := by
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (s * max (Z ω) 0)) ^ (2 : ℝ) ∂P
        ≤ ∫⁻ ω, (ENNReal.ofReal (Real.exp ((2 * s + 1) * Z ω)) + 1) ∂P := by
          refine lintegral_mono fun ω => ?_
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num), ← Real.exp_mul,
            ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (Real.exp_pos _).le zero_le_one]
          apply ENNReal.ofReal_le_ofReal
          have h := t131mb_exp_max_le (Z := Z ω) (u := 2 * s) (u' := 2 * s + 1) (by positivity)
            (by linarith)
          calc Real.exp (s * max (Z ω) 0 * 2) = Real.exp (2 * s * max (Z ω) 0) := by ring_nf
            _ ≤ _ := h
      _ = A := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  have hsecond : ∀ k, ∫⁻ ω, (Y i (L₁ + k) ω ^ q) ^ (2 : ℝ) ∂P ≤
      ENNReal.ofReal (Real.exp (C * ((L₁ + k : ℕ) : ℝ))) := by
    intro k
    have h := hC i (L₁ + k) (by omega)
    refine le_trans (le_of_eq ?_) h
    congr 1
    funext ω
    rw [← ENNReal.rpow_mul, mul_comm]
  have hterm : ∀ k, ∫⁻ ω, f k ω ∂P ≤ Kc * r ^ k := by
    intro k
    have hrk : r ^ k = ENNReal.ofReal (Real.exp (-(k : ℝ))) := by
      rw [hr, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
      congr 2; ring
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hL0 : (0 : ℝ) ≤ L₁ := Nat.cast_nonneg L₁
    have hm1 : Measurable fun ω => ENNReal.ofReal (Real.exp (s * max (Z ω) 0)) ^ (2 : ℝ) :=
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        ((hZm.max measurable_const).const_mul s))).pow_const _
    have hm2 : Measurable fun ω => (Y i (L₁ + k) ω ^ q) ^ (2 : ℝ) :=
      ((hYm i _).pow_const q).pow_const _
    have hint : ∫⁻ ω, f k ω ∂P = ENNReal.ofReal (Real.exp (-(β * ((k : ℝ) - 1)))) *
        (∫⁻ ω, ENNReal.ofReal (Real.exp (s * max (Z ω) 0)) ^ (2 : ℝ) ∂P +
          ∫⁻ ω, (Y i (L₁ + k) ω ^ q) ^ (2 : ℝ) ∂P) := by
      show ∫⁻ ω, ENNReal.ofReal (Real.exp (-(β * ((k : ℝ) - 1)))) *
          (ENNReal.ofReal (Real.exp (s * max (Z ω) 0)) ^ (2 : ℝ) +
            (Y i (L₁ + k) ω ^ q) ^ (2 : ℝ)) ∂P = _
      have hm12 : Measurable fun ω => ENNReal.ofReal (Real.exp (s * max (Z ω) 0)) ^ (2 : ℝ) +
          (Y i (L₁ + k) ω ^ q) ^ (2 : ℝ) := hm1.add hm2
      rw [lintegral_const_mul _ hm12, lintegral_add_left hm1]
    rw [hint]
    calc ENNReal.ofReal (Real.exp (-(β * ((k : ℝ) - 1)))) *
          (∫⁻ ω, ENNReal.ofReal (Real.exp (s * max (Z ω) 0)) ^ (2 : ℝ) ∂P +
            ∫⁻ ω, (Y i (L₁ + k) ω ^ q) ^ (2 : ℝ) ∂P)
        ≤ ENNReal.ofReal (Real.exp (-(β * ((k : ℝ) - 1)))) *
          (A + ENNReal.ofReal (Real.exp (C * ((L₁ + k : ℕ) : ℝ)))) := by
          exact mul_le_mul' le_rfl (add_le_add hfirst (hsecond k))
      _ = ENNReal.ofReal (Real.exp (-(β * ((k : ℝ) - 1)))) * A +
          ENNReal.ofReal (Real.exp (-(β * ((k : ℝ) - 1)))) *
            ENNReal.ofReal (Real.exp (C * ((L₁ + k : ℕ) : ℝ))) := mul_add _ _ _
      _ ≤ ENNReal.ofReal (Real.exp β) * ENNReal.ofReal (Real.exp (-(k : ℝ))) * A +
          ENNReal.ofReal (Real.exp β) * ENNReal.ofReal (Real.exp (max C 0 * L₁)) *
            ENNReal.ofReal (Real.exp (-(k : ℝ))) := by
          refine add_le_add ?_ ?_
          · refine mul_le_mul' ?_ le_rfl
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
            have : β * (k : ℝ) ≥ 1 * (k : ℝ) := mul_le_mul_of_nonneg_right hβ1 hk0
            nlinarith
          · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
              ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
            push_cast
            have h1 : C * (L₁ : ℝ) ≤ max C 0 * L₁ :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) hL0
            have h2 : (C - β) * (k : ℝ) ≤ -1 * (k : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith) hk0
            nlinarith
      _ = Kc * r ^ k := by
          rw [hrk, hKc]
          ring
  calc ∫⁻ ω, Y i (L₁ + ⌈α * max (Z ω) 0⌉₊) ω ^ q ∂P
      ≤ ∫⁻ ω, ∑' k, f k ω ∂P := lintegral_mono hpt
    _ = ∑' k, ∫⁻ ω, f k ω ∂P := lintegral_tsum fun k => (hfm k).aemeasurable
    _ ≤ ∑' k, Kc * r ^ k := ENNReal.tsum_le_tsum hterm
    _ = Kc * (1 - r)⁻¹ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

end RandomDepth

/-! ## P1 from the source form -/

section SourceForm

/-- **The source-form input on the clips `S` (fine model, pinned units, explicit depth, dilated
templates).**
§8's own output shape (`s08_regionCoreExcess_actual`, Proposition 8.2 with its depth `L` explicit) for
round 5's buffered clipped cores, in the pinned units `a_{2^{-N}}` of `s08_clip_srcModel_pinned`, for
the clipped region, hole and outer set scaled by `λ⁻¹ ∈ [1, 2]`: one `L₀ C c` and one measurable
family `Y_{N,L,λ}` with `q`-th moments at most `e^{C_q L}` (uniformly in `N` and `λ`) such that for
every clip with `8R ≥ 63`, eventually in the buffer level `j` and in `N`, the fine-model dilated core
at every relative coefficient `ε ≥ C 2^{-cL}` is at most `a_{2^{-N}} Y_{N,L,λ}`. At `λ = 1` and fixed
`ε` this is the form of `s08_clip_srcModel_pinned` (`t131mSrcDilCore_one`). -/
def T131MSrcDilatedCoreOn (p : Parameters) (S : Space p.d → ℝ → Prop) : Prop :=
  ∃ (L₀ : ℕ) (C c : ℝ), 0 < C ∧ 0 < c ∧
  ∃ Y : ℕ → ℕ → ℝ → SrcΩ → ℝ≥0∞, (∀ N L lam, Measurable (Y N L lam)) ∧
    (∀ q : ℝ, 0 < q → ∃ Cq : ℝ, ∀ (N L : ℕ) (lam : ℝ), lam ∈ Icc (1 / 2 : ℝ) 1 → L₀ ≤ L →
      ∫⁻ ω, Y N L lam ω ^ q ∂srcP ≤ ENNReal.ofReal (Real.exp (Cq * L))) ∧
    ∀ (z : Space p.d) (R : ℝ), 63 ≤ 8 * R → S z R → ∀ᶠ j in atTop, ∀ᶠ N in atTop,
      ∀ (L : ℕ) (lam ε : ℝ) (ω : SrcΩ), lam ∈ Icc (1 / 2 : ℝ) 1 → L₀ ≤ L →
        C * Real.exp (-(c * Real.log 2) * L) ≤ ε →
        t131mSrcDilCore p z R ε j N lam ω ≤ ENNReal.ofReal (i07cNormalizer p N) * Y N L lam ω

/-- The source-form input for every clip. -/
def T131MSrcDilatedCoreInput (p : Parameters) : Prop :=
  T131MSrcDilatedCoreOn p fun _ _ => True

/-- **The source form gives the dyadic dilated moments** (fine to pinned): pathwise
`t131mDilCore(srcField ω) ≤ e^{ξ Z⁺} Y_{N, L(ω), λ}` with the random depth
`L(ω) = L₁ + ⌈(2ξ / (c log 2)) Z⁺⌉` (so that `C 2^{-c L(ω)} ≤ ε e^{-2ξ Z⁺}`), moments at the random
depth from every exponential moment of `Z` (`s08_ZR_expMoment`), and the law transfer
`srcField_* srcP = normLGFLaw`. -/
theorem t131m_dyadicMoments_of_src (p : Parameters) (hsrc : T131MSrcDilatedCoreInput p) :
    T131MDyadicDilatedPrelimitMoments p := by
  intro ε hε m
  obtain ⟨L₀, C, c, hC, hc, Y, hYm, hYmom, hY⟩ := hsrc
  have hξ : 0 < p.ξ.1 := p.ξ.2
  have hprob := s19_normLGFLaw_prob p
  obtain ⟨Rρ, hRρ0, hRρv⟩ := s10br_mollifier_support p.ρ
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · refine ⟨1, ENNReal.one_lt_top, fun z R _ => Eventually.of_forall fun j =>
      Eventually.of_forall fun N lam _ => ?_⟩
    subst hm0
    simp only [Nat.cast_zero, ENNReal.rpow_zero, lintegral_const, measure_univ, mul_one, le_refl]
  set q : ℝ := 2 * (m : ℝ) with hqdef
  have hq : 0 < q := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcl : 0 < c * Real.log 2 := mul_pos hc hlog2
  set α : ℝ := 2 * p.ξ.1 / (c * Real.log 2) with hαdef
  have hα : 0 ≤ α := by positivity
  set L₁ : ℕ := L₀ + ⌈Real.log (C / ε) / (c * Real.log 2)⌉₊ with hL₁
  set Zr : SrcΩ → ℝ := s10mZR p 130 Rρ with hZr
  have hZrm : Measurable Zr := s10m_measurable_ZR p 130 Rρ
  have hZexp : ∀ t : ℝ, 0 < t → ∫⁻ ω, ENNReal.ofReal (Real.exp (t * Zr ω)) ∂srcP < ⊤ :=
    fun t ht => s08_ZR_expMoment (p := p) (by linarith) ht
  -- the random-depth moments (uniform in `N` and `λ`)
  obtain ⟨MY, hMY, hMYb⟩ := t131mb_randomDepth_moments (P := srcP)
    (ι := ℕ × Icc (1 / 2 : ℝ) 1) hZrm hZexp (Y := fun i L => Y i.1 L i.2)
    (fun i L => hYm _ _ _) (L₀ := L₀)
    (fun q' hq' => by
      obtain ⟨Cq, h⟩ := hYmom q' hq'
      exact ⟨Cq, fun i L hL => h i.1 L i.2 i.2.2 hL⟩)
    hα (L₁ := L₁) (by omega) hq
  -- the exponential factor's moments
  set MZ : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (Real.exp ((q * p.ξ.1 + 1) * Zr ω)) ∂srcP + 1 with hMZ
  have hMZtop : MZ < ⊤ := ENNReal.add_lt_top.mpr ⟨hZexp _ (by positivity), ENNReal.one_lt_top⟩
  have hexpZ : ∫⁻ ω, ENNReal.ofReal (Real.exp (p.ξ.1 * t131mbZ p Rρ ω)) ^ q ∂srcP ≤ MZ := by
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (p.ξ.1 * t131mbZ p Rρ ω)) ^ q ∂srcP
        ≤ ∫⁻ ω, (ENNReal.ofReal (Real.exp ((q * p.ξ.1 + 1) * Zr ω)) + 1) ∂srcP := by
          refine lintegral_mono fun ω => ?_
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hq.le, ← Real.exp_mul,
            ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (Real.exp_pos _).le zero_le_one]
          apply ENNReal.ofReal_le_ofReal
          have h := t131mb_exp_max_le (Z := Zr ω) (u := q * p.ξ.1) (u' := q * p.ξ.1 + 1)
            (by positivity) (by linarith)
          calc Real.exp (p.ξ.1 * t131mbZ p Rρ ω * q) = Real.exp (q * p.ξ.1 * max (Zr ω) 0) := by
                show Real.exp (p.ξ.1 * max (Zr ω) 0 * q) = _
                ring_nf
            _ ≤ _ := h
      _ = MZ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  have hexpm : Measurable fun ω => ENNReal.ofReal (Real.exp (p.ξ.1 * t131mbZ p Rρ ω)) ^ q :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((t131mb_measurable_Z p Rρ).const_mul _))).pow_const q
  refine ⟨MZ + MY, ENNReal.add_lt_top.mpr ⟨hMZtop, hMY⟩, fun z R h8 => ?_⟩
  filter_upwards [hY z R h8 trivial] with j hj
  filter_upwards [hj] with N hN lam hlam
  -- the pathwise bound on the source model
  have hpath : ∀ ω, t131mDilCore p z R ε j N lam (srcField p.d ω) ≤
      ENNReal.ofReal (Real.exp (p.ξ.1 * t131mbZ p Rρ ω)) *
        Y N (L₁ + ⌈α * max (Zr ω) 0⌉₊) lam ω := by
    intro ω
    set Zp := t131mbZ p Rρ ω with hZp
    have hZpe : Zp = max (Zr ω) 0 := rfl
    have hZp0 : 0 ≤ Zp := le_max_right _ _
    set L : ℕ := L₁ + ⌈α * max (Zr ω) 0⌉₊ with hL
    have hcoef : C * Real.exp (-(c * Real.log 2) * L) ≤ ε / Real.exp (2 * p.ξ.1 * Zp) := by
      rw [le_div_iff₀ (Real.exp_pos _)]
      have hCe : C = Real.exp (Real.log C) := (Real.exp_log hC).symm
      have hεe : ε = Real.exp (Real.log ε) := (Real.exp_log hε).symm
      rw [hCe, ← Real.exp_add, ← Real.exp_add]
      conv_rhs => rw [hεe]
      apply Real.exp_le_exp.mpr
      have h1 : Real.log (C / ε) / (c * Real.log 2) ≤
          (⌈Real.log (C / ε) / (c * Real.log 2)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : α * Zp ≤ (⌈α * max (Zr ω) 0⌉₊ : ℝ) := by rw [hZpe]; exact Nat.le_ceil _
      have hLr : (L : ℝ) = (L₀ : ℝ) + ⌈Real.log (C / ε) / (c * Real.log 2)⌉₊ +
          ⌈α * max (Zr ω) 0⌉₊ := by
        rw [hL, hL₁]; push_cast; ring
      have hL0 : (0 : ℝ) ≤ L₀ := Nat.cast_nonneg _
      have hLb : Real.log (C / ε) / (c * Real.log 2) + α * Zp ≤ (L : ℝ) := by
        rw [hLr]; linarith
      have hmul := mul_le_mul_of_nonneg_left hLb hcl.le
      have hexp : c * Real.log 2 * (Real.log (C / ε) / (c * Real.log 2) + α * Zp) =
          Real.log C - Real.log ε + 2 * p.ξ.1 * Zp := by
        rw [Real.log_div hC.ne' hε.ne', hαdef]
        field_simp
      rw [hexp] at hmul
      nlinarith
    have h := hN L lam (ε / Real.exp (2 * p.ξ.1 * Zp)) ω hlam (by omega) hcoef
    refine (t131mb_dilCore_src_le p z R ε j N hlam hRρ0.le hRρv ω).trans ?_
    rw [← hZp]
    calc ENNReal.ofReal ((a p (dyadicScale (N : ℝ≥0)))⁻¹ * Real.exp (p.ξ.1 * Zp)) *
          t131mSrcDilCore p z R (ε / Real.exp (2 * p.ξ.1 * Zp)) j N lam ω
        ≤ ENNReal.ofReal ((a p (dyadicScale (N : ℝ≥0)))⁻¹ * Real.exp (p.ξ.1 * Zp)) *
          (ENNReal.ofReal (i07cNormalizer p N) * Y N L lam ω) := mul_le_mul' le_rfl h
      _ = ENNReal.ofReal (Real.exp (p.ξ.1 * Zp)) * Y N L lam ω := by
          rw [t08vx_normalizer_eq, ← mul_assoc, ← ENNReal.ofReal_mul (by
            have := a_pos p (dyadicScale (N : ℝ≥0)); positivity)]
          congr 2
          have := a_pos p (dyadicScale (N : ℝ≥0))
          field_simp
  -- moments
  have hlaw : srcP.map (srcField p.d) = normLGFLaw p.d := srcField_law p
  have hqm : (2 : ℝ) * (m : ℝ) = q := rfl
  calc ∫⁻ h, t131mDilCore p z R ε j N lam h ^ (m : ℝ) ∂normLGFLaw p.d
      = ∫⁻ h, t131mDilCore p z R ε j N lam h ^ (m : ℝ) ∂(srcP.map (srcField p.d)) := by
        rw [hlaw]
    _ ≤ ∫⁻ ω, t131mDilCore p z R ε j N lam (srcField p.d ω) ^ (m : ℝ) ∂srcP :=
        lintegral_map_le _ (srcField_measurable p.d).aemeasurable
    _ ≤ ∫⁻ ω, (ENNReal.ofReal (Real.exp (p.ξ.1 * t131mbZ p Rρ ω)) *
          Y N (L₁ + ⌈α * max (Zr ω) 0⌉₊) lam ω) ^ (m : ℝ) ∂srcP :=
        lintegral_mono fun ω => ENNReal.rpow_le_rpow (hpath ω) (Nat.cast_nonneg m)
    _ ≤ ∫⁻ ω, (ENNReal.ofReal (Real.exp (p.ξ.1 * t131mbZ p Rρ ω)) ^ q +
          Y N (L₁ + ⌈α * max (Zr ω) 0⌉₊) lam ω ^ q) ∂srcP :=
        lintegral_mono fun ω => t131mb_mul_rpow_le _ _ (Nat.cast_nonneg m)
    _ = ∫⁻ ω, ENNReal.ofReal (Real.exp (p.ξ.1 * t131mbZ p Rρ ω)) ^ q ∂srcP +
          ∫⁻ ω, Y N (L₁ + ⌈α * max (Zr ω) 0⌉₊) lam ω ^ q ∂srcP := lintegral_add_left hexpm _
    _ ≤ MZ + MY := add_le_add hexpZ (hMYb (N, ⟨lam, hlam⟩))

/-- **P1-T131MBridge, the packet's target in the source form.** From `0 < Q p` and the source-form
input (fine model, pinned units, explicit depth, templates dilated by `λ⁻¹ ∈ [1, 2]`), the prelimit
clipped-core moments `T131MPrelimitCoreMoments p` at every real cutoff. -/
theorem t131m_prelimitCoreMoments_of_src (p : Parameters) (hQ : 0 < Q p)
    (hsrc : T131MSrcDilatedCoreInput p) : T131MPrelimitCoreMoments p :=
  t131m_prelimitCoreMoments_of_dyadicMoments p hQ (t131m_dyadicMoments_of_src p hsrc)

/-- `(a + b)^q ≤ 2^q (a^q + b^q)`. -/
theorem t131mb_add_rpow_le (a b : ℝ≥0∞) {q : ℝ} (hq : 0 ≤ q) :
    (a + b) ^ q ≤ 2 ^ q * (a ^ q + b ^ q) := by
  rcases le_total a b with h | h
  · calc (a + b) ^ q ≤ (2 * b) ^ q := by
          gcongr; rw [two_mul]; exact add_le_add h le_rfl
      _ = 2 ^ q * b ^ q := ENNReal.mul_rpow_of_nonneg _ _ hq
      _ ≤ 2 ^ q * (a ^ q + b ^ q) := by gcongr; exact le_add_self
  · calc (a + b) ^ q ≤ (2 * a) ^ q := by
          gcongr; rw [two_mul]; exact add_le_add le_rfl h
      _ = 2 ^ q * a ^ q := ENNReal.mul_rpow_of_nonneg _ _ hq
      _ ≤ 2 ^ q * (a ^ q + b ^ q) := by gcongr; exact le_self_add

/-- Monotonicity of the source-form input in the set of clips. -/
theorem t131m_srcDilatedCoreOn_mono (p : Parameters) {S S' : Space p.d → ℝ → Prop}
    (h : T131MSrcDilatedCoreOn p S) (hS : ∀ z R, S' z R → S z R) : T131MSrcDilatedCoreOn p S' := by
  obtain ⟨L₀, C, c, hC, hc, Y, hYm, hYmom, hY⟩ := h
  exact ⟨L₀, C, c, hC, hc, Y, hYm, hYmom, fun z R h8 hz => hY z R h8 (hS z R hz)⟩

/-- **Two clip families combine** (`Y = Y₁ + Y₂`, `L₀ = max(L₀¹, L₀², 1)`, `C = max`, `c = min`). -/
theorem t131m_srcDilatedCoreOn_or (p : Parameters) {S₁ S₂ : Space p.d → ℝ → Prop}
    (h₁ : T131MSrcDilatedCoreOn p S₁) (h₂ : T131MSrcDilatedCoreOn p S₂) :
    T131MSrcDilatedCoreOn p fun z R => S₁ z R ∨ S₂ z R := by
  obtain ⟨M₁, C₁, c₁, hC₁, hc₁, Y₁, hY₁m, hY₁mom, hY₁⟩ := h₁
  obtain ⟨M₂, C₂, c₂, hC₂, hc₂, Y₂, hY₂m, hY₂mom, hY₂⟩ := h₂
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨max (max M₁ M₂) 1, max C₁ C₂, min c₁ c₂, lt_max_of_lt_left hC₁, lt_min hc₁ hc₂,
    fun N L lam ω => Y₁ N L lam ω + Y₂ N L lam ω,
    fun N L lam => (hY₁m N L lam).add (hY₂m N L lam), ?_, ?_⟩
  · intro q hq
    obtain ⟨D₁, hD₁⟩ := hY₁mom q hq
    obtain ⟨D₂, hD₂⟩ := hY₂mom q hq
    refine ⟨max D₁ D₂ + (q + 1) * Real.log 2, fun N L lam hlam hL => ?_⟩
    have hL1 : M₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
    have hL2 : M₂ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
    have hLone : (1 : ℝ) ≤ L := by
      have : 1 ≤ L := le_trans (le_max_right _ _) hL
      exact_mod_cast this
    have htwo : (2 : ℝ≥0∞) ^ q = ENNReal.ofReal (Real.exp (q * Real.log 2)) := by
      rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_rpow_of_nonneg (by norm_num) hq.le,
        Real.rpow_def_of_pos (by norm_num), mul_comm]
    calc ∫⁻ ω, (Y₁ N L lam ω + Y₂ N L lam ω) ^ q ∂srcP
        ≤ ∫⁻ ω, 2 ^ q * (Y₁ N L lam ω ^ q + Y₂ N L lam ω ^ q) ∂srcP :=
          lintegral_mono fun ω => t131mb_add_rpow_le _ _ hq.le
      _ = 2 ^ q * (∫⁻ ω, Y₁ N L lam ω ^ q ∂srcP + ∫⁻ ω, Y₂ N L lam ω ^ q ∂srcP) := by
          have hm : Measurable fun ω => Y₁ N L lam ω ^ q + Y₂ N L lam ω ^ q :=
            ((hY₁m N L lam).pow_const q).add ((hY₂m N L lam).pow_const q)
          rw [lintegral_const_mul _ hm, lintegral_add_left ((hY₁m N L lam).pow_const q)]
      _ ≤ 2 ^ q * (ENNReal.ofReal (Real.exp (D₁ * L)) + ENNReal.ofReal (Real.exp (D₂ * L))) := by
          gcongr
          · exact hD₁ N L lam hlam hL1
          · exact hD₂ N L lam hlam hL2
      _ ≤ ENNReal.ofReal (Real.exp ((max D₁ D₂ + (q + 1) * Real.log 2) * L)) := by
          rw [htwo, ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le]
          apply ENNReal.ofReal_le_ofReal
          have hL0 : (0 : ℝ) ≤ L := by linarith
          have e1 : Real.exp (D₁ * L) ≤ Real.exp (max D₁ D₂ * L) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hL0)
          have e2 : Real.exp (D₂ * L) ≤ Real.exp (max D₁ D₂ * L) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) hL0)
          have e3 : Real.exp (q * Real.log 2) * 2 = Real.exp ((q + 1) * Real.log 2) := by
            rw [add_mul, one_mul, Real.exp_add, Real.exp_log (by norm_num)]
          have e4 : Real.exp ((q + 1) * Real.log 2) ≤ Real.exp ((q + 1) * Real.log 2 * L) := by
            apply Real.exp_le_exp.mpr
            have : 0 ≤ (q + 1) * Real.log 2 := by positivity
            nlinarith
          calc Real.exp (q * Real.log 2) * (Real.exp (D₁ * L) + Real.exp (D₂ * L))
              ≤ Real.exp (q * Real.log 2) * (2 * Real.exp (max D₁ D₂ * L)) := by
                gcongr; linarith
            _ = Real.exp ((q + 1) * Real.log 2) * Real.exp (max D₁ D₂ * L) := by
                rw [← e3]; ring
            _ ≤ Real.exp ((q + 1) * Real.log 2 * L) * Real.exp (max D₁ D₂ * L) := by gcongr
            _ = Real.exp ((max D₁ D₂ + (q + 1) * Real.log 2) * L) := by
                rw [← Real.exp_add]; ring_nf
  · intro z R h8 hS
    have hcoef : ∀ {Ci ci : ℝ} (L : ℕ) (ε : ℝ), 0 < Ci → Ci ≤ max C₁ C₂ → min c₁ c₂ ≤ ci →
        max C₁ C₂ * Real.exp (-(min c₁ c₂ * Real.log 2) * L) ≤ ε →
        Ci * Real.exp (-(ci * Real.log 2) * L) ≤ ε := by
      intro Ci ci L ε hCi hCle hcle h
      refine le_trans ?_ h
      have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
      gcongr
    rcases hS with h | h
    · filter_upwards [hY₁ z R h8 h] with j hj
      filter_upwards [hj] with N hN L lam ε ω hlam hL hco
      have hL1 : M₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
      refine (hN L lam ε ω hlam hL1 (hcoef L ε hC₁ (le_max_left _ _) (min_le_left _ _) hco)).trans ?_
      exact mul_le_mul' le_rfl le_self_add
    · filter_upwards [hY₂ z R h8 h] with j hj
      filter_upwards [hj] with N hN L lam ε ω hlam hL hco
      have hL2 : M₂ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
      refine (hN L lam ε ω hlam hL2 (hcoef L ε hC₂ (le_max_right _ _) (min_le_right _ _) hco)).trans ?_
      exact mul_le_mul' le_rfl le_add_self

/-- **The source-form input from its two parts**: off the near-face clips and on them. -/
theorem t131m_srcDilatedCoreInput_of_parts (p : Parameters)
    (hoff : T131MSrcDilatedCoreOn p fun z R => ¬ s08NearFaceClip z R)
    (hnear : T131MSrcDilatedCoreOn p fun z R => s08NearFaceClip z R) :
    T131MSrcDilatedCoreInput p :=
  t131m_srcDilatedCoreOn_mono p (t131m_srcDilatedCoreOn_or p hoff hnear)
    fun z R _ => (em (s08NearFaceClip z R)).symm.imp id id

/-- **P1 from the two parts of the source form.** -/
theorem t131m_prelimitCoreMoments_of_srcParts (p : Parameters) (hQ : 0 < Q p)
    (hoff : T131MSrcDilatedCoreOn p fun z R => ¬ s08NearFaceClip z R)
    (hnear : T131MSrcDilatedCoreOn p fun z R => s08NearFaceClip z R) :
    T131MPrelimitCoreMoments p :=
  t131m_prelimitCoreMoments_of_src p hQ (t131m_srcDilatedCoreInput_of_parts p hoff hnear)

end SourceForm

end PositiveQMetric

#print axioms PositiveQMetric.t131mb_localCoreExcess_le
#print axioms PositiveQMetric.t131mb_localCoreExcess_le_sym
#print axioms PositiveQMetric.t131mb_prelimitCore_le_dilCore
#print axioms PositiveQMetric.t131m_prelimitCoreMoments_of_dilated
#print axioms PositiveQMetric.t131m_prelimitCoreMoments_of_dyadicMoments
#print axioms PositiveQMetric.t131m_dyadicMoments_iff
#print axioms PositiveQMetric.t131m_prelimitCoreMoments_of_src
#print axioms PositiveQMetric.t131m_dyadicMoments_of_src
#print axioms PositiveQMetric.t131mb_dilCore_src_le
#print axioms PositiveQMetric.t131mb_randomDepth_moments
#print axioms PositiveQMetric.t131m_prelimitCoreMoments_of_srcParts
