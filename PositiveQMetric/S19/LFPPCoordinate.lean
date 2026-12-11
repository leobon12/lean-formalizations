import PositiveQMetric.S19.Inputs
import HigherDimLFPP.Paths.Compare
import HigherDimLQGMetric.Field.Affine

/-!
# U7: the exact convolution LFPP dilation identity

Blueprint `SV-19` conventions, input U7: "the exact convolution LFPP identity,
for fixed `r>0,z`, is `D_h^ε(rx+z,ry+z; rU+z)=r D_[h(r·+z)]^(ε/r)(x,y;U)`."
Here at `z = 0`, which is the case used by SV-19.12. It has two parts:

* `s19_mollify_affineComp`: `(h(r·) * ρ_{ε/r})(u) = (h * ρ_ε)(ru)`, by the
  change of variables in the test function (`testAffinePull`) and linearity of
  the distribution;
* `s19_fieldDistIn_smul`: dilating admissible piecewise-`C¹` paths by `r`
  multiplies their speed, hence their weighted length, by `r` (the ENNReal
  version of HigherDimLFPP's `lfppDistOn_comp_of_scales`).

`s19_lfpp_coordinate_change` proves `S19LFPPCoordinateChangeInput p` for every
parameter set, so that input is discharged.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal Pointwise

namespace PositiveQMetric

/-- Mollifier change of variables: `(h(r·) * ρ_{ε/r})(u) = (h * ρ_ε)(ru)`. -/
theorem s19_mollify_affineComp {d : ℕ} (ρ : Mollifier d) (ε r : Scale) (h : Distribution d)
    (u : Space d) :
    mollify ρ ⟨ε.1 / r.1, div_pos ε.2 r.2⟩ (HigherDimLQGMetric.affineComp r.1 0 h) u =
      mollify ρ ε h (r.1 • u) := by
  have hr := r.2
  have hε := ε.2
  unfold mollify
  rw [HigherDimLQGMetric.affineComp_apply]
  have htest : HigherDimLQGMetric.testAffinePull r.1 0
      (mollifierTest ρ ⟨ε.1 / r.1, div_pos ε.2 r.2⟩ u) =
        (r.1 ^ d) • mollifierTest ρ ε (r.1 • u) := by
    ext y
    rw [HigherDimLQGMetric.testAffinePull_apply hr.ne', TestFunction.coe_smul, Pi.smul_apply,
      smul_eq_mul, mollifierTest_apply, mollifierTest_apply, sub_zero]
    have harg : (ε.1 / r.1)⁻¹ • (u - r.1⁻¹ • y) = ε.1⁻¹ • (r.1 • u - y) := by
      have c1 : (ε.1 / r.1)⁻¹ = ε.1⁻¹ * r.1 := by field_simp
      have c2 : ε.1⁻¹ * r.1 * r.1⁻¹ = ε.1⁻¹ := by field_simp
      rw [smul_sub, smul_sub, smul_smul, smul_smul, c1, c2]
    simp only
    rw [harg, div_pow]
    field_simp
  rw [htest, map_smul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (pow_pos hr d).ne', one_mul]

/-- Dilation of admissible paths: the weighted path infimum transforms with the
factor `r`, including empty families and infinite values. -/
theorem s19_fieldDistIn_smul {d : ℕ} (ξ : ℝ) (φ : Space d → ℝ) {r : ℝ} (hr : 0 < r)
    (U : Set (Space d)) (x y : Space d) :
    HigherDimLQGMetric.fieldDistIn ξ φ (r • U) (r • x) (r • y) =
      ENNReal.ofReal r * HigherDimLQGMetric.fieldDistIn ξ (fun z => φ (r • z)) U x y := by
  have hT : ContDiff ℝ 1 (fun z : Space d => r • z) := contDiff_id.const_smul r
  have hTinv : ContDiff ℝ 1 (fun z : Space d => r⁻¹ • z) := contDiff_id.const_smul r⁻¹
  unfold HigherDimLQGMetric.fieldDistIn
  rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top]
  symm
  refine Function.Surjective.iInf_congr
    (fun γ : {γ : ℝ → Space d // HigherDimLQGMetric.IsPiecewiseC1Path γ x y ∧
        MapsTo γ (Icc 0 1) U} =>
      (⟨fun t => r • γ.1 t, γ.2.1.comp_contDiff hT, fun t ht => Set.smul_mem_smul_set (γ.2.2 ht)⟩ :
        {γ : ℝ → Space d // HigherDimLQGMetric.IsPiecewiseC1Path γ (r • x) (r • y) ∧
          MapsTo γ (Icc 0 1) (r • U)})) ?_ ?_
  · intro γ'
    have hp : HigherDimLQGMetric.IsPiecewiseC1Path (fun t => r⁻¹ • γ'.1 t) x y := by
      have := γ'.2.1.comp_contDiff hTinv
      simp only [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at this
      exact this
    refine ⟨⟨fun t => r⁻¹ • γ'.1 t, hp, fun t ht => ?_⟩, ?_⟩
    · exact (Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne' _ _).mp (γ'.2.2 ht)
    · apply Subtype.ext
      funext t
      exact smul_inv_smul₀ hr.ne' _
  · intro γ
    unfold HigherDimLQGMetric.lfppLen
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Icc (fun t _ => ?_)
    rw [deriv_fun_const_smul_field, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
      ← ENNReal.ofReal_mul hr.le]
    congr 1
    ring

/-- **U7 (dilation part), proved.** `D_h^ε(rx,ry; rU) = r D^{ε/r}_{h(r·)}(x,y;U)`. -/
theorem s19_lfpp_coordinate_change (p : Assembly.Parameters) : S19LFPPCoordinateChangeInput p := by
  intro r ε h U x y
  unfold lfppDistanceIn weightedDistanceIn
  rw [s19_fieldDistIn_smul p.ξ.1 _ r.2]
  congr 2
  funext z
  exact (s19_mollify_affineComp p.ρ ε r h z).symm

end PositiveQMetric

#print axioms PositiveQMetric.s19_mollify_affineComp
#print axioms PositiveQMetric.s19_fieldDistIn_smul
#print axioms PositiveQMetric.s19_lfpp_coordinate_change
