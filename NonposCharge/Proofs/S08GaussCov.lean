import NonposCharge.Proofs.S08GaussLaw
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Lemma 8.4 (`lem:gauss`), Step 1: the covariance formula

For `Z` Lipschitz with gradient `G` almost everywhere and `φ` bounded measurable (no smoothness of `φ` is needed),
`∫φ ∫Z - ∫Zφ = ∫_0^{π/2} ∫∫ φ(cos θ x - sin θ y) ⟪G(x), y⟫ dγ dγ dθ`.
Proof: `Z(y) - Z(x)` is the integral of the derivative of `θ ↦ Z(cos θ x + sin θ y)`, which is Lipschitz; then rotate by `-θ`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open HigherDimLQGMetric.Gauss
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge.Proofs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem hasDerivAt_rot (x y : E) (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => Real.cos θ • x + Real.sin θ • y) (-Real.sin θ • x + Real.cos θ • y) θ :=
  ((Real.hasDerivAt_cos θ).smul_const x).add ((Real.hasDerivAt_sin θ).smul_const y)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_rot_le (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (x y : E) : ‖a • x + b • y‖ ≤ ‖x‖ + ‖y‖ := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) ha
  · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) hb

omit [MeasurableSpace E] [BorelSpace E] in
/-- The fundamental theorem of calculus along the rotation path, if the path meets the exceptional set in measure zero. -/
theorem ftc_rot {Z : E → ℝ} {L : ℝ≥0} (hZ : LipschitzWith L Z) {G : E → E} (x y : E)
    (h : ∀ᵐ θ : ℝ, HasGradientAt Z (G (Real.cos θ • x + Real.sin θ • y)) (Real.cos θ • x + Real.sin θ • y)) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), ⟪G (Real.cos θ • x + Real.sin θ • y), -Real.sin θ • x + Real.cos θ • y⟫ = Z y - Z x := by
  have hlip : LipschitzWith (‖x‖₊ + ‖y‖₊) (fun θ : ℝ => Real.cos θ • x + Real.sin θ • y) := by
    refine lipschitzWith_of_nnnorm_deriv_le (fun θ => (hasDerivAt_rot x y θ).differentiableAt) fun θ => ?_
    rw [(hasDerivAt_rot x y θ).deriv, ← NNReal.coe_le_coe]
    exact norm_rot_le _ _ (by rw [abs_neg]; exact Real.abs_sin_le_one _) (Real.abs_cos_le_one _) x y
  have hac := ((hZ.comp hlip).lipschitzOnWith (s := uIcc 0 (Real.pi / 2))).absolutelyContinuousOnInterval
  have hi := hac.integral_deriv_eq_sub
  simp only [Function.comp, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero, zero_smul, one_smul,
    zero_add, add_zero] at hi
  rw [← hi]
  refine intervalIntegral.integral_congr_ae (h.mono fun θ hθ _ => ?_)
  have hd := hθ.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_rot x y θ)
  rw [InnerProductSpace.toDual_apply_apply] at hd
  exact hd.deriv.symm

theorem integrable_lip {Z : E → ℝ} {L : ℝ≥0} (hZ : LipschitzWith L Z) : MemLp Z 2 (stdGaussian E) := by
  have h0 : MemLp (fun x : E => ‖x‖) 2 (stdGaussian E) := (IsGaussian.memLp_two_id (μ := stdGaussian E)).norm
  have h1 : MemLp (fun x : E => (L : ℝ) * ‖x‖) 2 (stdGaussian E) := h0.const_mul _
  have h2 : MemLp (fun x : E => ‖Z 0‖ + L * ‖x‖) 2 (stdGaussian E) := (memLp_const ‖Z 0‖).add h1
  refine h2.mono' hZ.continuous.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have h := hZ.dist_le_mul x 0
  rw [dist_zero_right, dist_eq_norm] at h
  linarith [norm_le_norm_add_norm_sub' (Z x) (Z 0)]

/-- **The covariance formula.** -/
theorem cov_formula {Z : E → ℝ} {L : ℝ≥0} (hZ : LipschitzWith L Z) {G : E → E} (hG : Measurable G) {C : ℝ}
    (hGb : ∀ x, ‖G x‖ ≤ C) (hgrad : ∀ᵐ x ∂(stdGaussian E), HasGradientAt Z (G x) x) {φ : E → ℝ} (hφ : Measurable φ)
    (hφb : ∀ x, |φ x| ≤ 1) :
    (∫ x, φ x ∂(stdGaussian E)) * (∫ x, Z x ∂(stdGaussian E)) - ∫ x, Z x * φ x ∂(stdGaussian E) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), ∫ q, φ (Real.cos θ • q.1 + (-Real.sin θ) • q.2) * ⟪G q.1, q.2⟫
        ∂((stdGaussian E).prod (stdGaussian E)) := by
  set γ := stdGaussian E with hγ
  set μ := γ.prod γ with hμ
  have hC : 0 ≤ C := (norm_nonneg _).trans (hGb 0)
  have hpi : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  let f : ℝ → E × E → ℝ := fun θ p =>
    φ p.1 * ⟪G (Real.cos θ • p.1 + Real.sin θ • p.2), -Real.sin θ • p.1 + Real.cos θ • p.2⟫
  have hfm : Measurable (Function.uncurry f) :=
    (hφ.comp (by fun_prop)).mul ((hG.comp (by fun_prop)).inner (by fun_prop))
  have hfb : ∀ θ p, ‖f θ p‖ ≤ C * (‖p.1‖ + ‖p.2‖) := fun θ p => by
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hφb _)).trans ((norm_inner_le_norm _ _).trans ?_)
    exact mul_le_mul (hGb _) (norm_rot_le _ _ (by rw [abs_neg]; exact Real.abs_sin_le_one _) (Real.abs_cos_le_one _) _ _)
      (norm_nonneg _) hC
  have hdom : Integrable (fun p : E × E => C * (‖p.1‖ + ‖p.2‖)) μ := integrable_norm_add_norm_prod.const_mul C
  -- A: the fundamental theorem of calculus, for almost every pair
  have hA : ∀ᵐ p ∂μ, ∫ θ in (0 : ℝ)..(Real.pi / 2), f θ p = φ p.1 * (Z p.2 - Z p.1) := by
    set N := toMeasurable γ {x | ¬ HasGradientAt Z (G x) x} with hN
    have hN0 : γ N = 0 := by rw [hN, measure_toMeasurable]; exact hgrad
    have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
    have h1 : ∀ θ : ℝ, ∀ᵐ p ∂μ, Real.cos θ • p.1 + Real.sin θ • p.2 ∉ N := fun θ => by
      have hq := (Measure.quasiMeasurePreserving_fst (μ := γ) (ν := γ)).comp
        (measurePreserving_rotation (E := E) θ).quasiMeasurePreserving
      exact hq.ae (p := fun x => x ∉ N) (measure_eq_zero_iff_ae_notMem.1 hN0)
    have hset : MeasurableSet {z : ℝ × (E × E) | Real.cos z.1 • z.2.1 + Real.sin z.1 • z.2.2 ∉ N} :=
      (hNm.compl.preimage (by fun_prop :
        Measurable fun z : ℝ × (E × E) => Real.cos z.1 • z.2.1 + Real.sin z.1 • z.2.2))
    have h2 := (Measure.ae_ae_comm (μ := (volume : Measure ℝ)) (ν := μ)
      (p := fun θ p => Real.cos θ • p.1 + Real.sin θ • p.2 ∉ N) hset).1 (ae_of_all _ h1)
    filter_upwards [h2] with p hp
    rw [← ftc_rot (G := G) hZ p.1 p.2 (hp.mono fun θ hθ => ?_), ← intervalIntegral.integral_const_mul]
    by_contra hc
    exact hθ (subset_toMeasurable _ _ hc)
  -- B: Fubini
  have hB : ∫ p, (∫ θ in (0 : ℝ)..(Real.pi / 2), f θ p) ∂μ = ∫ θ in (0 : ℝ)..(Real.pi / 2), ∫ p, f θ p ∂μ := by
    simp only [intervalIntegral.integral_of_le hpi]
    refine integral_integral_swap (f := fun p θ => f θ p) ?_
    refine Integrable.mono' (g := fun z : (E × E) × ℝ => C * (‖z.1.1‖ + ‖z.1.2‖)) (hdom.comp_fst _)
      (hfm.comp measurable_swap).aestronglyMeasurable (ae_of_all _ fun z => hfb _ _)
  -- C: rotation
  have hR : ∀ θ, ∫ p, f θ p ∂μ = ∫ q, φ (Real.cos θ • q.1 + (-Real.sin θ) • q.2) * ⟪G q.1, q.2⟫ ∂μ := fun θ => by
    have hr := measurePreserving_rotation (E := E) (-θ)
    have hfθ : AEStronglyMeasurable (f θ) μ := (hfm.comp measurable_prodMk_left).aestronglyMeasurable
    have h := integral_map hr.measurable.aemeasurable (f := f θ) (μ := μ) (by rw [hr.map_eq]; exact hfθ)
    rw [hr.map_eq] at h
    rw [h]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    have h' := rotation_rotation_neg θ q
    simp only [f]
    rw [← rotation_apply_fst θ (ContinuousLinearMap.rotation (-θ) q),
      ← rotation_apply_snd θ (ContinuousLinearMap.rotation (-θ) q), h', rotation_apply_fst, Real.cos_neg, Real.sin_neg]
  -- D: the left side
  have hZ1 : Integrable Z γ := (integrable_lip hZ).integrable (by norm_num)
  have hφi : Integrable φ γ := Integrable.of_bound hφ.aestronglyMeasurable 1 (ae_of_all _ hφb)
  have hφZ : Integrable (fun x => Z x * φ x) γ := hZ1.mul_bdd (c := 1) hφ.aestronglyMeasurable (ae_of_all _ hφb)
  have hD : ∫ p, φ p.1 * (Z p.2 - Z p.1) ∂μ = (∫ x, φ x ∂γ) * (∫ x, Z x ∂γ) - ∫ x, Z x * φ x ∂γ := by
    have e : ∀ p : E × E, φ p.1 * (Z p.2 - Z p.1) = φ p.1 * Z p.2 - Z p.1 * φ p.1 := fun p => by ring
    simp only [e]
    rw [integral_sub (hφi.mul_prod hZ1) (hφZ.comp_fst γ), integral_prod_mul]
    congr 1
    rw [integral_fun_fst (f := fun x => Z x * φ x)]; simp
  rw [← hD, ← integral_congr_ae hA, hB]
  exact intervalIntegral.integral_congr fun θ _ => hR θ

end NonposCharge.Proofs
