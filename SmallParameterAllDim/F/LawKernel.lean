import SmallParameterAllDim.Frozen.F.Defs.FirstOrderVar
import HigherDimLQGMetric.Sphere.Var
import HigherDimLQGContinuity.Rotation.Field
import HigherDimLFPP.TwoD.Plane
import HigherDimLFPP.Paths.DistOn
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# F's kernel `j_d` and the constant (1.11) (packet PF-LAW, deterministic part)

F: source/first-order-every-dimension-2026-10-26.pdf, p. 2 (1.1) and p. 3 (1.11).

* `jFun_map`, `jFun_of_norm_eq_one`: `j_d` is invariant under every linear isometry (the uniform sphere measure is,
  `HigherDimLQGContinuity.map_linearIsometry_unitSphereProb`), so `j_d(u) = c_d` on the unit sphere and
  `∫ j_d dσ_d = c_d` (`integral_jFun_unitSphereProb`).
* **Positivity of (1.11)** (`firstOrderVar_pos`, every `d ≥ 2`). F only says "the limit is nondegenerate". Our
  argument is elementary and dimension free. With the antipodal symmetry of `σ_d`,
  `2 j_d(x) = ∫ log(|x - u| |x + u|) dσ_d(u)`. For `|u| = 1`:
  - `|e₁ - u|² + |e₁ + u|² = 4`, so `|e₁ - u| |e₁ + u| ≤ 2` and `c_d ≤ (log 2)/2`;
  - for `0 ≤ t < 1`, `|te₁ - u|² |te₁ + u|² = (1 + t²)² - 4⟨te₁, u⟩² ≥ (1 - t²)²`, so `j_d(te₁) ≥ (1/2) log(1 - t)`
    and `∫₀¹ j_d(te₁) dt ≥ -1/2`.
  Hence `3/2 + 2 ∫₀¹ j_d(te₁) dt - c_d ≥ 1/2 - (log 2)/2 > 0`.
* **`d = 2`** (`jFun_two_eq_zero`, `cConst_two`, `firstOrderVar_two_eq`). For `|x| < 1`, `j₂(x) = 0`: identify
  `ℝ² = ℂ` (`HigherDimLFPP.cToR2`); for every `n ≥ 1` the rotations by the `n`-th roots of unity preserve `σ₂`, and
  `∏_ζ (z - ζ w) = zⁿ - wⁿ` (`IsPrimitiveRoot.pow_sub_pow_eq_prod_sub_mul`), so
  `n j₂(x) = ∫ log|zⁿ - wⁿ| dσ₂(w) ∈ [log(1 - |x|), log 2]` for every `n`, whence `j₂(x) = 0`. By continuity
  `c₂ = j₂(e₁) = 0`, and `firstOrderVar 2 = (1/4)(3/2) = 3/8`. (F asserts `j₂(x) = log max(1, |x|)`; only the
  closed unit disk is needed.)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
open HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)

namespace SmallParameterAllDim.FLaw

variable {d : ℕ}

/-! ### `j_d` as a potential; invariance -/

theorem jFun_eq_neg_sphPot (x : Rd d) : jFun d x = -sphPot d x := by
  rw [jFun, sphPot, logPotM, ← integral_neg]
  simp

theorem continuous_jFun (hd : 2 ≤ d) : Continuous (jFun d) := by
  have e : jFun d = fun x => -sphPot d x := funext jFun_eq_neg_sphPot
  rw [e]
  exact (continuous_sphPot hd).neg

theorem measurable_log_norm_sub (x : Rd d) : Measurable fun y : Rd d => Real.log ‖x - y‖ :=
  (measurable_const.sub measurable_id).norm.log

theorem integral_comp_linearIsometry (hd : 1 ≤ d) (O : Rd d ≃ₗᵢ[ℝ] Rd d) {f : Rd d → ℝ}
    (hf : Measurable f) : ∫ y, f (O y) ∂(unitSphereProb d) = ∫ y, f y ∂(unitSphereProb d) := by
  have hmap := HigherDimLQGContinuity.map_linearIsometry_unitSphereProb hd O
  calc ∫ y, f (O y) ∂(unitSphereProb d) = ∫ y, f y ∂((unitSphereProb d).map O) :=
        (integral_map O.continuous.measurable.aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ y, f y ∂(unitSphereProb d) := by rw [hmap]

theorem integrable_comp_linearIsometry (hd : 1 ≤ d) (O : Rd d ≃ₗᵢ[ℝ] Rd d) {f : Rd d → ℝ}
    (hf : Measurable f) (hi : Integrable f (unitSphereProb d)) :
    Integrable (fun y => f (O y)) (unitSphereProb d) := by
  have hmap := HigherDimLQGContinuity.map_linearIsometry_unitSphereProb hd O
  rw [← hmap] at hi
  exact (integrable_map_measure hf.aestronglyMeasurable O.continuous.measurable.aemeasurable).1 hi

/-- `j_d ∘ O = j_d` for every linear isometry `O`. -/
theorem jFun_map (hd : 2 ≤ d) (O : Rd d ≃ₗᵢ[ℝ] Rd d) (x : Rd d) : jFun d (O x) = jFun d x := by
  unfold jFun
  rw [← integral_comp_linearIsometry (by omega) O (measurable_log_norm_sub (O x))]
  simp_rw [← map_sub, LinearIsometryEquiv.norm_map]

/-- `j_d(u) = c_d` on the unit sphere (a reflection maps `e₁` to `u`). -/
theorem jFun_of_norm_eq_one (hd : 2 ≤ d) {u : Rd d} (hu : ‖u‖ = 1) : jFun d u = cConst d := by
  have h1 : ‖e₁ d‖ = ‖u‖ := by rw [HigherDimLFPP.norm_e₁ (by omega), hu]
  rw [cConst, ← Submodule.reflection_sub h1, jFun_map hd]

theorem integral_jFun_unitSphereProb (hd : 2 ≤ d) :
    ∫ u, jFun d u ∂(unitSphereProb d) = cConst d := by
  have := isProbabilityMeasure_unitSphereProb (show 1 ≤ d by omega)
  rw [integral_congr_ae (g := fun _ => cConst d)
    ((ae_unitSphereProb_norm_eq_one d).mono fun u hu => jFun_of_norm_eq_one hd hu),
    integral_const, probReal_univ, one_smul]

/-- `c_d = -I(σ, σ)`. -/
theorem sphEnergy_eq_neg_cConst (hd : 2 ≤ d) : sphEnergy d = -cConst d := by
  rw [sphEnergy, ← integral_jFun_unitSphereProb hd, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp [jFun_eq_neg_sphPot]

/-! ### Antipodal symmetrization -/

theorem integrable_log_norm_add (hd : 2 ≤ d) (x : Rd d) :
    Integrable (fun y => Real.log ‖x + y‖) (unitSphereProb d) := by
  have := integrable_comp_linearIsometry (by omega) (LinearIsometryEquiv.neg ℝ)
    (measurable_log_norm_sub x) (integrable_log_norm_sub_unitSphereProb hd x)
  refine this.congr (ae_of_all _ fun y => ?_)
  simp [sub_neg_eq_add]

theorem integral_log_norm_add (hd : 2 ≤ d) (x : Rd d) :
    ∫ y, Real.log ‖x + y‖ ∂(unitSphereProb d) = jFun d x := by
  have := integral_comp_linearIsometry (by omega) (LinearIsometryEquiv.neg ℝ)
    (measurable_log_norm_sub x)
  rw [jFun, ← this]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp [sub_neg_eq_add]

theorem two_mul_jFun (hd : 2 ≤ d) (x : Rd d) :
    2 * jFun d x = ∫ y, (Real.log ‖x - y‖ + Real.log ‖x + y‖) ∂(unitSphereProb d) := by
  rw [integral_add (integrable_log_norm_sub_unitSphereProb hd x) (integrable_log_norm_add hd x),
    integral_log_norm_add hd x, jFun]
  ring

/-! ### Pointwise bounds -/

theorem log_le_log_two_of_le {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 2) : Real.log b ≤ Real.log 2 := by
  rcases hb0.lt_or_eq with h | h
  · exact Real.log_le_log h hb
  · rw [← h, Real.log_zero]; exact Real.log_nonneg one_le_two

theorem log_norm_sub_add_le {v y : Rd d} (hv : ‖v‖ = 1) (hy : ‖y‖ = 1) :
    Real.log ‖v - y‖ + Real.log ‖v + y‖ ≤ Real.log 2 := by
  have hpar := parallelogram_law_with_norm ℝ v y
  rw [hv, hy] at hpar
  set a := ‖v - y‖
  set b := ‖v + y‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  have ha2 : a ≤ 2 := by nlinarith
  have hb2 : b ≤ 2 := by nlinarith
  rcases ha0.lt_or_eq with ha | ha
  · rcases hb0.lt_or_eq with hb | hb
    · rw [← Real.log_mul ha.ne' hb.ne']
      exact log_le_log_two_of_le (by positivity) (by nlinarith [sq_nonneg (a - b)])
    · rw [← hb, Real.log_zero, add_zero]; exact log_le_log_two_of_le ha0 ha2
  · rw [← ha, Real.log_zero, zero_add]; exact log_le_log_two_of_le hb0 hb2

theorem log_one_sub_le_log_norm_sub_add {v y : Rd d} (hv : ‖v‖ = 1) (hy : ‖y‖ = 1) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Real.log (1 - t) ≤ Real.log ‖t • v - y‖ + Real.log ‖t • v + y‖ := by
  have htv : ‖t • v‖ = t := by rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg ht0]
  have hs := abs_real_inner_le_norm (t • v) y
  rw [htv, hy, mul_one] at hs
  set s := ⟪t • v, y⟫
  have hA := norm_sub_sq_real (t • v) y
  have hB := norm_add_sq_real (t • v) y
  rw [htv, hy] at hA hB
  set a := ‖t • v - y‖
  set b := ‖t • v + y‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  have hs2 : s ^ 2 ≤ t ^ 2 := by
    have := abs_le.1 hs
    nlinarith
  have hprod : (1 - t ^ 2) ^ 2 ≤ (a * b) ^ 2 := by
    have : (a * b) ^ 2 = (t ^ 2 + 1) ^ 2 - 4 * s ^ 2 := by
      rw [mul_pow, hA, hB]; ring
    rw [this]; nlinarith
  have hab : 1 - t ^ 2 ≤ a * b :=
    (pow_le_pow_iff_left₀ (by nlinarith) (mul_nonneg ha0 hb0) two_ne_zero).1 hprod
  have h1t : 0 < 1 - t := by linarith
  have hab' : 1 - t ≤ a * b := le_trans (by nlinarith) hab
  have hpos : 0 < a * b := lt_of_lt_of_le h1t hab'
  have ha : 0 < a := by
    rcases ha0.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hpos; exact absurd hpos (lt_irrefl 0)
  have hb : 0 < b := by
    rcases hb0.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hpos; exact absurd hpos (lt_irrefl 0)
  rw [← Real.log_mul ha.ne' hb.ne']
  exact Real.log_le_log h1t hab'

/-! ### The two bounds and positivity of (1.11) -/

theorem cConst_le (hd : 2 ≤ d) : cConst d ≤ Real.log 2 / 2 := by
  have := isProbabilityMeasure_unitSphereProb (show 1 ≤ d by omega)
  have hv : ‖e₁ d‖ = 1 := HigherDimLFPP.norm_e₁ (by omega)
  have h2 := two_mul_jFun hd (e₁ d)
  have hle : ∫ y, (Real.log ‖e₁ d - y‖ + Real.log ‖e₁ d + y‖) ∂(unitSphereProb d) ≤
      ∫ _y, Real.log 2 ∂(unitSphereProb d) :=
    integral_mono_ae ((integrable_log_norm_sub_unitSphereProb hd _).add (integrable_log_norm_add hd _))
      (integrable_const _)
      ((ae_unitSphereProb_norm_eq_one d).mono fun y hy => log_norm_sub_add_le hv hy)
  rw [integral_const, probReal_univ, one_smul] at hle
  rw [cConst]
  linarith

theorem jFun_smul_e₁_ge (hd : 2 ≤ d) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    1 / 2 * Real.log (1 - t) ≤ jFun d (t • e₁ d) := by
  have := isProbabilityMeasure_unitSphereProb (show 1 ≤ d by omega)
  have hv : ‖e₁ d‖ = 1 := HigherDimLFPP.norm_e₁ (by omega)
  have h2 := two_mul_jFun hd (t • e₁ d)
  have hle : ∫ _y, Real.log (1 - t) ∂(unitSphereProb d) ≤
      ∫ y, (Real.log ‖t • e₁ d - y‖ + Real.log ‖t • e₁ d + y‖) ∂(unitSphereProb d) :=
    integral_mono_ae (integrable_const _)
      ((integrable_log_norm_sub_unitSphereProb hd _).add (integrable_log_norm_add hd _))
      ((ae_unitSphereProb_norm_eq_one d).mono fun y hy =>
        log_one_sub_le_log_norm_sub_add hv hy ht0 ht1)
  rw [integral_const, probReal_univ, one_smul] at hle
  linarith

theorem intervalIntegrable_jFun_smul_e₁ (hd : 2 ≤ d) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => jFun d (t • e₁ d)) volume a b :=
  ((continuous_jFun hd).comp (continuous_id.smul continuous_const)).intervalIntegrable a b

theorem integral_log_one_sub : ∫ t in (0 : ℝ)..1, Real.log (1 - t) = -1 := by
  rw [intervalIntegral.integral_comp_sub_left (fun x => Real.log x) 1]
  norm_num [integral_log]

theorem integral_jFun_smul_e₁_ge (hd : 2 ≤ d) :
    -(1 / 2) ≤ ∫ t in (0 : ℝ)..1, jFun d (t • e₁ d) := by
  have hg : IntervalIntegrable (fun t : ℝ => 1 / 2 * Real.log (1 - t)) volume 0 1 := by
    have h := (intervalIntegral.intervalIntegrable_log' (a := 1) (b := 0)).comp_sub_left 1
    simp only [sub_self, sub_zero] at h
    exact h.const_mul _
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hg
    (intervalIntegrable_jFun_smul_e₁ hd 0 1) fun t ht => jFun_smul_e₁_ge hd ht.1.le ht.2
  rw [intervalIntegral.integral_const_mul, integral_log_one_sub] at hmono
  linarith

/-- **(1.11) is positive** for every `d ≥ 2`. -/
theorem firstOrderVar_pos (hd : 2 ≤ d) : 0 < firstOrderVar d := by
  have h1 := cConst_le hd
  have h2 := integral_jFun_smul_e₁_ge hd
  have h3 := Real.log_two_lt_d9
  have hd0 : (0 : ℝ) < (d : ℝ) ^ 2 := by
    have : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    positivity
  unfold firstOrderVar
  have : 0 < 3 / 2 + 2 * (∫ t in (0 : ℝ)..1, jFun d (t • e₁ d)) - cConst d := by linarith
  positivity

/-! ### `d = 2` -/

open HigherDimLFPP (cToR2)

/-- Multiplication by a unit complex number, as a linear isometry of `ℝ²`. -/
def rotR2 (ζ : ℂ) (hζ : ‖ζ‖ = 1) : Rd 2 ≃ₗᵢ[ℝ] Rd 2 :=
  cToR2.symm.trans ((rotation (⟨ζ, mem_sphere_zero_iff_norm.2 hζ⟩ : Circle)).trans cToR2)

theorem rotR2_apply (ζ : ℂ) (hζ : ‖ζ‖ = 1) (y : Rd 2) :
    rotR2 ζ hζ y = cToR2 (ζ * cToR2.symm y) := by
  simp only [rotR2, LinearIsometryEquiv.trans_apply]
  congr 1

theorem norm_sub_rotR2 (ζ : ℂ) (hζ : ‖ζ‖ = 1) (x y : Rd 2) :
    ‖x - rotR2 ζ hζ y‖ = ‖cToR2.symm x - ζ * cToR2.symm y‖ := by
  rw [rotR2_apply, ← HigherDimLFPP.norm_cToR2_symm_sub, LinearIsometryEquiv.symm_apply_apply]

theorem jFun_two_eq_integral_rot (x : Rd 2) (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    jFun 2 x = ∫ y, Real.log ‖cToR2.symm x - ζ * cToR2.symm y‖ ∂(unitSphereProb 2) := by
  rw [jFun, ← integral_comp_linearIsometry (by norm_num) (rotR2 ζ hζ) (measurable_log_norm_sub x)]
  simp_rw [norm_sub_rotR2]

theorem integrable_log_rot (x : Rd 2) (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    Integrable (fun y => Real.log ‖cToR2.symm x - ζ * cToR2.symm y‖) (unitSphereProb 2) := by
  have := integrable_comp_linearIsometry (by norm_num) (rotR2 ζ hζ) (measurable_log_norm_sub x)
    (integrable_log_norm_sub_unitSphereProb le_rfl x)
  simpa only [norm_sub_rotR2] using this

/-- `n j₂(x) = ∫ log |zⁿ - wⁿ| dσ₂(w)` (`z = x`, `w = y` in `ℂ`), for `|x| < 1`, `n ≥ 1`. -/
theorem nsmul_jFun_two (x : Rd 2) (hx : ‖x‖ < 1) {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * jFun 2 x = ∫ y, Real.log ‖(cToR2.symm x) ^ n - (cToR2.symm y) ^ n‖ ∂(unitSphereProb 2) := by
  set S := Polynomial.nthRootsFinset n (1 : ℂ)
  have hprim := Complex.isPrimitiveRoot_exp n hn.ne'
  have hcard : S.card = n := hprim.card_nthRootsFinset
  have hnorm : ∀ ζ ∈ S, ‖ζ‖ = 1 := fun ζ hζ =>
    Complex.norm_eq_one_of_pow_eq_one ((Polynomial.mem_nthRootsFinset hn 1).1 hζ) hn.ne'
  set z := cToR2.symm x
  have hz : ‖z‖ < 1 := by rw [LinearIsometryEquiv.norm_map]; exact hx
  have e1 : (n : ℝ) * jFun 2 x = ∑ ζ ∈ S, jFun 2 x := by
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
  have e2 : ∑ ζ ∈ S, jFun 2 x =
      ∑ ζ ∈ S, ∫ y, (if h : ‖ζ‖ = 1 then Real.log ‖z - ζ * cToR2.symm y‖ else 0)
        ∂(unitSphereProb 2) := by
    refine Finset.sum_congr rfl fun ζ hζ => ?_
    simp only [dif_pos (hnorm ζ hζ)]
    exact jFun_two_eq_integral_rot x ζ (hnorm ζ hζ)
  have hint : ∀ ζ ∈ S, Integrable (fun y => if h : ‖ζ‖ = 1 then
      Real.log ‖z - ζ * cToR2.symm y‖ else 0) (unitSphereProb 2) := fun ζ hζ => by
    simp only [dif_pos (hnorm ζ hζ)]
    exact integrable_log_rot x ζ (hnorm ζ hζ)
  rw [e1, e2, ← integral_finsetSum S hint]
  refine integral_congr_ae ((ae_unitSphereProb_norm_eq_one 2).mono fun y hy => ?_)
  have hw : ‖cToR2.symm y‖ = 1 := by rw [LinearIsometryEquiv.norm_map]; exact hy
  have hne : ∀ ζ ∈ S, ‖z - ζ * cToR2.symm y‖ ≠ 0 := fun ζ hζ => by
    have h1 : ‖ζ * cToR2.symm y‖ = 1 := by rw [norm_mul, hnorm ζ hζ, hw, one_mul]
    have h2 := norm_sub_norm_le (ζ * cToR2.symm y) z
    rw [norm_sub_rev] at h2
    linarith
  simp only
  rw [Finset.sum_congr rfl fun ζ hζ => dif_pos (hnorm ζ hζ), ← Real.log_prod hne,
    ← norm_prod, ← hprim.pow_sub_pow_eq_prod_sub_mul z (cToR2.symm y) hn]

theorem abs_nsmul_jFun_two_le (x : Rd 2) (hx : ‖x‖ < 1) {n : ℕ} (hn : 0 < n) :
    |(n : ℝ) * jFun 2 x| ≤ Real.log 2 - Real.log (1 - ‖x‖) := by
  have := isProbabilityMeasure_unitSphereProb (show 1 ≤ 2 by norm_num)
  rw [nsmul_jFun_two x hx hn]
  set z := cToR2.symm x
  have hz : ‖z‖ = ‖x‖ := LinearIsometryEquiv.norm_map _ _
  have h1x : 0 < 1 - ‖x‖ := by linarith
  have hb : ∀ᵐ y ∂(unitSphereProb 2), Real.log (1 - ‖x‖) ≤ Real.log ‖z ^ n - (cToR2.symm y) ^ n‖ ∧
      Real.log ‖z ^ n - (cToR2.symm y) ^ n‖ ≤ Real.log 2 := by
    filter_upwards [ae_unitSphereProb_norm_eq_one 2] with y hy
    set w := cToR2.symm y
    have hw : ‖w‖ = 1 := by rw [LinearIsometryEquiv.norm_map]; exact hy
    have hzn : ‖z ^ n‖ ≤ ‖x‖ := by
      rw [norm_pow, hz]
      exact pow_le_of_le_one (norm_nonneg _) hx.le hn.ne'
    have hwn : ‖w ^ n‖ = 1 := by rw [norm_pow, hw, one_pow]
    have hlow : 1 - ‖x‖ ≤ ‖z ^ n - w ^ n‖ := by
      have := norm_sub_norm_le (w ^ n) (z ^ n)
      rw [norm_sub_rev (w ^ n), hwn] at this
      linarith
    have hup : ‖z ^ n - w ^ n‖ ≤ 2 := by
      have := norm_sub_le (z ^ n) (w ^ n)
      linarith
    exact ⟨Real.log_le_log h1x hlow, log_le_log_two_of_le (norm_nonneg _) hup⟩
  have hmeas : Measurable fun y : Rd 2 => Real.log ‖z ^ n - (cToR2.symm y) ^ n‖ :=
    (measurable_const.sub ((cToR2.symm.continuous.measurable).pow_const n)).norm.log
  have hI : Integrable (fun y : Rd 2 => Real.log ‖z ^ n - (cToR2.symm y) ^ n‖) (unitSphereProb 2) := by
    refine Integrable.mono' (integrable_const (Real.log 2 - Real.log (1 - ‖x‖)))
      hmeas.aestronglyMeasurable (hb.mono fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_le]
    have : Real.log (1 - ‖x‖) ≤ 0 := Real.log_nonpos h1x.le (by linarith [norm_nonneg x])
    have : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    constructor <;> linarith [hy.1, hy.2]
  have hlo := integral_mono_ae (integrable_const _) hI (hb.mono fun y hy => hy.1)
  have hhi := integral_mono_ae hI (integrable_const _) (hb.mono fun y hy => hy.2)
  rw [integral_const, probReal_univ, one_smul] at hlo hhi
  rw [abs_le]
  have : Real.log (1 - ‖x‖) ≤ 0 := Real.log_nonpos h1x.le (by linarith [norm_nonneg x])
  have : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  constructor <;> linarith

/-- `j₂ = 0` on the open unit disk. -/
theorem jFun_two_eq_zero {x : Rd 2} (hx : ‖x‖ < 1) : jFun 2 x = 0 := by
  by_contra hne
  set K := Real.log 2 - Real.log (1 - ‖x‖)
  obtain ⟨n, hn⟩ := exists_nat_gt (K / |jFun 2 x|)
  have hpos : 0 < |jFun 2 x| := abs_pos.2 hne
  have hn0 : 0 < n := by
    have hK : 0 ≤ K := by
      have : Real.log (1 - ‖x‖) ≤ 0 :=
        Real.log_nonpos (by linarith [norm_nonneg x]) (by linarith [norm_nonneg x])
      have : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
      simp only [K]; linarith
    have : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg hK hpos.le) hn
    exact_mod_cast this
  have hb := abs_nsmul_jFun_two_le x hx hn0
  rw [abs_mul, Nat.abs_cast] at hb
  rw [div_lt_iff₀ hpos] at hn
  linarith

theorem cConst_two : cConst 2 = 0 := by
  have hc : Continuous fun t : ℝ => jFun 2 (t • e₁ 2) :=
    (continuous_jFun le_rfl).comp (continuous_id.smul continuous_const)
  have hv : ‖e₁ 2‖ = 1 := HigherDimLFPP.norm_e₁ (by norm_num)
  have hlim : Tendsto (fun t : ℝ => jFun 2 (t • e₁ 2)) (𝓝[<] 1) (𝓝 (jFun 2 (e₁ 2))) := by
    have := hc.tendsto 1
    simp only [one_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hev : (fun t : ℝ => jFun 2 (t • e₁ 2)) =ᶠ[𝓝[<] 1] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
    refine jFun_two_eq_zero ?_
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos ht.1]
    exact ht.2
  rw [cConst]
  exact tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds

theorem jFun_two_smul_e₁ {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : jFun 2 (t • e₁ 2) = 0 := by
  have hv : ‖e₁ 2‖ = 1 := HigherDimLFPP.norm_e₁ (by norm_num)
  rcases ht.2.lt_or_eq with h | h
  · refine jFun_two_eq_zero ?_
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact h
  · rw [h, one_smul, ← cConst, cConst_two]

/-- **(1.11) at `d = 2`**: `firstOrderVar 2 = 3/8`. -/
theorem firstOrderVar_two_eq : firstOrderVar 2 = 3 / 8 := by
  have hI : ∫ t in (0 : ℝ)..1, jFun 2 (t • e₁ 2) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_]
    · simp
    · rw [uIcc_of_le zero_le_one] at ht
      exact jFun_two_smul_e₁ ht
  unfold firstOrderVar
  rw [hI, cConst_two]
  norm_num

end SmallParameterAllDim.FLaw
