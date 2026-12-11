import LBMHigherDim.GMC.L1Phase.SphereHyp

/-!
# Spherical averages against the mollifier, same scale (packet LBM-GMC1; blueprint L1, Theorem L1.7, Cor L1.9 (a))

* `toReal_regM_sph`: the engine's sphere mass is `∫ f(x) r^{α²/2} e^{α h_r(x)} dx`;
* **`HigherDimLQGMetric.IsNormalizedLGF.tendsto_lintegral_abs_sphere_sub_gmcInt`**: for `0 < α`, `α² < 2d` and
  `f ≥ 0` in `C_c`, `E|∫ f r^{α²/2} e^{α h_r} − µ^r(f)| → 0` as `r ↓ 0` (the engine on the joint process with the
  spheres and the mollifier at the same scale; the diagonal filter).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings
open HigherDimLFPP (Rd)

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}

theorem measurable_sphereAvg_right (hH : IsNormalizedLGF h P) (hd : 2 ≤ d) (r : ℝ) (ω : Ω) :
    Measurable fun x => sphereAvg (h ω) r x :=
  Measurable.comp (g := fun p : Ω × ℝ × Rd d => sphereAvg (h p.1) p.2.1 p.2.2)
    (f := fun x : Rd d => ((ω, (r, x)) : Ω × ℝ × Rd d)) (IsNormalizedLGF.measurable_sphereAvg_joint hH hd)
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))

/-- The engine's sphere mass is `∫ f(x) r^{α²/2} e^{α h_r(x)} dx`. -/
theorem toReal_regM_sph (hH : IsNormalizedLGF h P) (hd : 2 ≤ d) (α : ℝ) {f : Rd d → ℝ} (hf : Continuous f)
    (hf0 : ∀ x, 0 ≤ f x) {r : ℝ} (hr : 0 < r) (ω : Ω) :
    (regM P (jointProc h) α sphFam (sphW d α) f r ω).toReal =
      ∫ x, f x * (r ^ (α ^ 2 / 2) * Real.exp (α * sphereAvg (h ω) r x)) := by
  have hm : Measurable fun x => f x * (r ^ (α ^ 2 / 2) * Real.exp (α * sphereAvg (h ω) r x)) :=
    hf.measurable.mul (measurable_const.mul ((measurable_sphereAvg_right hH hd r ω).const_mul α).exp)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => mul_nonneg (hf0 x)
    (mul_nonneg (Real.rpow_nonneg hr.le _) (Real.exp_pos _).le)) hm.aestronglyMeasurable]
  congr 1
  unfold regM
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.ofReal_mul (show 0 ≤ f x * sphW d α r x from mul_nonneg (hf0 x) (Real.exp_pos _).le), mul_assoc]
  congr 2
  have hcov : cov[jointProc h (sphFam r x), jointProc h (sphFam r x); P] =
      -Real.log r + 2 * kappaSphere d - 2 * lrS r x := by
    unfold sphFam
    rw [cov_jointProc_inl_self hH hd, sclamp_of_pos hr]
  have hZ : jointProc h (sphFam r x) ω = sphereAvg (h ω) r x := by
    show sphereAvg (h ω) (sclamp r : ℝ) x = _
    rw [sclamp_of_pos hr]
  unfold wickZ sphW
  rw [hcov, hZ, Real.rpow_def_of_pos hr, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- **Spheres against the mollifier at the same scale**: `E|∫ f r^{α²/2} e^{α h_r} − µ^r(f)| → 0` (`0 < α`,
`α² < 2d`, `f ≥ 0` in `C_c`). -/
theorem _root_.HigherDimLQGMetric.IsNormalizedLGF.tendsto_lintegral_abs_sphere_sub_gmcInt (hH : IsNormalizedLGF h P)
    (hd : 2 ≤ d) {α : ℝ} (hα : 0 < α) (hα2 : α ^ 2 < 2 * d) {f : Rd d → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x) :
    Tendsto (fun r => ∫⁻ ω, ENNReal.ofReal |(∫ x, f x * (r ^ (α ^ 2 / 2) * Real.exp (α * sphereAvg (h ω) r x))) -
      gmcInt α (h ω) r f| ∂P) (𝓝[>] 0) (𝓝 0) := by
  have hC := IsNormalizedLGF.isCovField hd hH
  obtain ⟨gb, hgb1, hgb2, he0⟩ := exists_gb hα hα2
  obtain ⟨R₀, hR₀⟩ := hfc.isCompact.isBounded.subset_closedBall (0 : Rd d)
  set R := max 1 R₀ with hRdef
  have hR1 : 1 ≤ R := le_max_left _ _
  have hfR : ∀ x : Rd d, R < ‖x‖ → f x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun hm =>
    (not_le.2 (lt_of_le_of_lt (le_max_right 1 R₀) hx)) (by simpa using hR₀ hm)
  set l : Filter (ℝ × ℝ) := (𝓝[>] (0 : ℝ)).map fun r => (r, r) with hl
  have hll : l ≤ 𝓝[>] 0 ×ˢ 𝓝[>] 0 := tendsto_id.prodMk tendsto_id
  have hKAB : ∀ x y : Rd d, x ≠ y → Tendsto (fun p : ℝ × ℝ => cov[jointProc h (sphFam p.1 x),
      jointProc h (molFam p.2 y); P]) l (𝓝 (mollK d x y)) := by
    intro x y hxy
    refine tendsto_map'_iff.2 ?_
    have h1 := (((tendsto_potS_mollTest hd hxy).sub (tendsto_lrS hd x)).sub (tendsto_sphA_mollTest hd y)).add_const
      (kappaSphere d)
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp only [Function.comp_apply]
    rw [cov_sphFam_molFam hH hd hr hr x y]
  have hKAA : ∀ x y : Rd d, x ≠ y → Tendsto (fun p : ℝ × ℝ => cov[jointProc h (sphFam p.1 x),
      jointProc h (sphFam p.1 y); P]) l (𝓝 (mollK d x y)) := by
    intro x y hxy
    refine tendsto_map'_iff.2 ?_
    have h1 := (((tendsto_logEnergy_sphMeas hd hxy).sub (tendsto_lrS hd x)).sub (tendsto_lrS hd y)).add_const
      (kappaSphere d)
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp only [Function.comp_apply]
    rw [cov_sphFam_sphFam hH hd hr hr x y]
  have hKBB : ∀ x y : Rd d, x ≠ y → Tendsto (fun p : ℝ × ℝ => cov[jointProc h (molFam p.2 x),
      jointProc h (molFam p.2 y); P]) l (𝓝 (mollK d x y)) := by
    intro x y hxy
    refine tendsto_map'_iff.2 ?_
    have h1 := (tendsto_covBil_mollTest_two hd hxy).comp
      (tendsto_id.prodMk tendsto_id : Tendsto (fun r : ℝ => (r, r)) (𝓝[>] 0) (𝓝[>] 0 ×ˢ 𝓝[>] 0))
    refine h1.congr fun r => ?_
    simp only [Function.comp_apply]
    exact (hC.cov _ _).symm
  have hE := tendsto_lintegral_abs_regM_sub (by omega : 1 ≤ d) (isGaussianProcess_jointProc hH hd)
    (measurable_jointProc hH hd) (integral_jointProc hH hd) (jointGoodVarHyp hH hd R)
    (jointSphRegHyp hH hd (by linarith)) (jointMolRegHyp hH hd R) (sphWGoodWeightHyp hd α R)
    (nnKGoodWeightHyp' hd α R) hR1 hα.le hgb1 hgb2 he0 (jointPairUp_sph_mol hH hd) (jointPairUp_sph_sph hH hd)
    (jointPairUp_mol_mol hH hd) hll hKAB hKAA hKBB hf hfc hf0 hfR
  have hE' := tendsto_map'_iff.1 hE
  refine hE'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp only [Function.comp_apply]
  refine lintegral_congr fun ω => ?_
  rw [toReal_regM_sph hH hd α hf hf0 hr ω]
  congr 3
  exact toReal_regM_moll hd hC α hf hf0 hr ω

end LBMHigherDim
