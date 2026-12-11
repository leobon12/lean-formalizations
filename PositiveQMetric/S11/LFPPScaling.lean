import PositiveQMetric.Field.ExponentBounds
import PositiveQMetric.Field.LFPP
import PositiveQMetric.Field.WholeSpace
import PositiveQMetric.S12.RationalCube
import HigherDimLFPP.Paths.Compare

/-!
# Exact LFPP scaling of cube crossings (Lemma 2.1 for SV-11.4)

SV-11.4 (Lemma 12.2), paper p. 41, text lines 2209–2215: "the scaling law gives the joint
representation `X_(n,j) = (r a_(ε/r)/a_ε) e^(ξ h_r(0)) Y_(n,j)`".

This file proves that representation pathwise for the actual LFPP, from F-0's Lemma 2.1 objects:
for `r > 0`, a centre `z` and any constant `c`,

`D_h^ε(r x + z, r y + z) = r e^(ξ c) D_(h̃)^(ε/r)(x, y)`, `h̃ = h(r · + z) − c`,

(`lfppDistance_affine`), hence the same identity for the frontier set distance of concentric
cubes (`cubeCrossing_affine`). With `c = h_r(z)` the law of `h̃` is the law of `h`
(F-0 `wholeSpace_scaling`). Ingredients: the generalized F-0 identity `mollify_affine`
(F-0 proves the unit case `mollify_affine_unit`), F-0 `mollify_addConst`, and the library
`HigherDimLFPP.lfppDistOn_sim_image`, `HigherDimLFPP.lfppDistOn_add_const`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.S11

/-- The positive scale `ε / r`. -/
def divScale (ε r : Scale) : Scale := ⟨ε.1 / r.1, div_pos ε.2 r.2⟩

/-- Mollification commutes with dilation and translation at the rescaled cutoff. -/
theorem mollify_affine {d : ℕ} (ρ : Mollifier d) (ε r : Scale) (h : Distribution d)
    (z x : Space d) :
    mollify ρ ε h (r.1 • x + z) =
      mollify ρ (divScale ε r) (HigherDimLQGMetric.affineComp r.1 z h) x := by
  change h (mollifierTest ρ ε (r.1 • x + z)) =
    HigherDimLQGMetric.affineComp r.1 z h (mollifierTest ρ (divScale ε r) x)
  rw [HigherDimLQGMetric.affineComp_apply, ← smul_eq_mul, ← map_smul]
  congr 1
  apply TestFunction.ext
  intro y
  change (ε.1 ^ d)⁻¹ * ρ.1 (ε.1⁻¹ • ((r.1 • x + z) - y)) =
    (r.1 ^ d)⁻¹ * (HigherDimLQGMetric.testAffinePull r.1 z
      (mollifierTest ρ (divScale ε r) x)) y
  rw [HigherDimLQGMetric.testAffinePull_apply r.2.ne', mollifierTest_apply]
  have hr := r.2
  have he := ε.2
  have hc : ((divScale ε r).1 ^ d)⁻¹ = r.1 ^ d * (ε.1 ^ d)⁻¹ := by
    simp only [divScale, div_pow]
    field_simp
  rw [hc, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero d hr.ne'), one_mul]
  congr 2
  simp only [divScale, inv_div, smul_sub, smul_add, smul_smul]
  rw [show ε.1⁻¹ * r.1 = r.1 / ε.1 by field_simp,
    show r.1 / ε.1 * r.1⁻¹ = ε.1⁻¹ by field_simp]
  abel

/-- The unconstrained LFPP distance as the real path infimum. -/
theorem lfppDistance_eq_ofReal {d : ℕ} (ξ : ℝ) (ρ : Mollifier d) (ε : Scale)
    (h : Distribution d) (x y : Space d) :
    lfppDistance ξ ρ ε h x y =
      ENNReal.ofReal (HigherDimLFPP.lfppDistOn ξ (mollify ρ ε h) univ x y) :=
  weightedDistanceIn_eq_ofReal ξ (continuous_mollify ρ ε h)
    (HigherDimLFPP.PcwJoined.of_convex convex_univ (mem_univ x) (mem_univ y))

/-- Exact LFPP scaling: `D_h^ε(r x + z, r y + z) = r e^(ξ c) D_(h(r·+z) − c)^(ε/r)(x,y)`. -/
theorem lfppDistance_affine {d : ℕ} (ξ : ℝ) (ρ : Mollifier d) (ε r : Scale)
    (h : Distribution d) (z : Space d) (c : ℝ) (x y : Space d) :
    lfppDistance ξ ρ ε h (r.1 • x + z) (r.1 • y + z) =
      ENNReal.ofReal (r.1 * Real.exp (ξ * c)) *
        lfppDistance ξ ρ (divScale ε r)
          (HigherDimLQGMetric.addConst (HigherDimLQGMetric.affineComp r.1 z h) (-c)) x y := by
  rw [lfppDistance_eq_ofReal, lfppDistance_eq_ofReal,
    ← ENNReal.ofReal_mul (mul_nonneg r.2.le (Real.exp_pos _).le)]
  congr 1
  have hsim := HigherDimLFPP.lfppDistOn_sim_image (LinearIsometryEquiv.refl ℝ (Space d)) z
    r.2 ξ (mollify ρ ε h) univ x y
  simp only [LinearIsometryEquiv.coe_refl, id_eq] at hsim
  have himg : (fun w : Space d => z + r.1 • w) '' univ = univ := by
    refine eq_univ_of_forall fun w => ⟨r.1⁻¹ • (w - z), mem_univ _, ?_⟩
    simp only [smul_smul, mul_inv_cancel₀ r.2.ne', one_smul, add_sub_cancel]
  rw [himg, add_comm z, add_comm z] at hsim
  rw [hsim]
  have hfun : (fun w : Space d => mollify ρ ε h (z + r.1 • w)) =
      fun w => mollify ρ (divScale ε r)
        (HigherDimLQGMetric.addConst (HigherDimLQGMetric.affineComp r.1 z h) (-c)) w + c := by
    funext w
    rw [mollify_addConst, add_comm z, mollify_affine]
    ring
  rw [hfun, HigherDimLFPP.lfppDistOn_add_const]
  ring

/-- Dilation-translation `w ↦ r w + z` as a homeomorphism. -/
def affineHomeo {d : ℕ} (r : Scale) (z : Space d) : Space d ≃ₜ Space d :=
  (Homeomorph.smulOfNeZero r.1 r.2.ne').trans (Homeomorph.addRight z)

theorem affineHomeo_apply {d : ℕ} (r : Scale) (z w : Space d) :
    affineHomeo r z w = r.1 • w + z := rfl

/-- A concentric cube scaled by `r` about `z`. -/
theorem affineHomeo_image_obox {d : ℕ} (r : Scale) (z : Space d) (s : ℝ) :
    affineHomeo r z '' HigherDimLFPP.DGZ.obox 0 s = HigherDimLFPP.DGZ.obox z (r.1 * s) := by
  ext w
  constructor
  · rintro ⟨u, hu, rfl⟩ i
    have hi := hu i
    simp only [affineHomeo_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      add_sub_cancel_right]
    simp only [PiLp.zero_apply, sub_zero] at hi
    rw [abs_mul, abs_of_pos r.2]
    exact mul_lt_mul_of_pos_left hi r.2
  · intro hw
    refine ⟨r.1⁻¹ • (w - z), fun i => ?_, ?_⟩
    · have hi := hw i
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, PiLp.zero_apply, sub_zero]
      rw [abs_mul, abs_inv, abs_of_pos r.2, inv_mul_lt_iff₀ r.2]
      exact hi
    · simp only [affineHomeo_apply, smul_smul, mul_inv_cancel₀ r.2.ne', one_smul,
        sub_add_cancel]

/-- Frontiers of concentric cubes are carried by the dilation-translation. -/
theorem frontier_obox_affine {d : ℕ} (r : Scale) (z : Space d) (s : ℝ) :
    frontier (HigherDimLFPP.DGZ.obox z (r.1 * s)) =
      affineHomeo r z '' frontier (HigherDimLFPP.DGZ.obox 0 s) := by
  rw [← affineHomeo_image_obox, (affineHomeo r z).image_frontier]

/-- The set distance between the frontiers of two concentric cubes. -/
def cubeCrossing {d : ℕ} (D : Space d → Space d → ℝ≥0∞) (z : Space d) (s₁ s₂ : ℝ) :
    ℝ≥0∞ :=
  ⨅ u ∈ frontier (HigherDimLFPP.DGZ.obox z s₁), ⨅ v ∈ frontier (HigherDimLFPP.DGZ.obox z s₂),
    D u v

/-- Exact scaling of concentric cube crossings for the actual LFPP. -/
theorem cubeCrossing_affine {d : ℕ} (ξ : ℝ) (ρ : Mollifier d) (ε r : Scale)
    (h : Distribution d) (z : Space d) (c : ℝ) (s₁ s₂ : ℝ) :
    cubeCrossing (lfppDistance ξ ρ ε h) z (r.1 * s₁) (r.1 * s₂) =
      ENNReal.ofReal (r.1 * Real.exp (ξ * c)) *
        cubeCrossing (lfppDistance ξ ρ (divScale ε r)
          (HigherDimLQGMetric.addConst (HigherDimLQGMetric.affineComp r.1 z h) (-c))) 0 s₁ s₂ := by
  unfold cubeCrossing
  rw [frontier_obox_affine, frontier_obox_affine]
  simp only [iInf_image, affineHomeo_apply, lfppDistance_affine ξ ρ ε r h z c]
  rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr (mul_pos r.2 (Real.exp_pos _))).ne'
    ENNReal.ofReal_ne_top]
  refine iInf_congr fun u => ?_
  rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr (mul_pos r.2 (Real.exp_pos _))).ne'
    ENNReal.ofReal_ne_top]
  refine iInf_congr fun hu => ?_
  rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr (mul_pos r.2 (Real.exp_pos _))).ne'
    ENNReal.ofReal_ne_top]
  refine iInf_congr fun v => ?_
  rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr (mul_pos r.2 (Real.exp_pos _))).ne'
    ENNReal.ofReal_ne_top]

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.mollify_affine
#print axioms PositiveQMetric.S11.lfppDistance_affine
#print axioms PositiveQMetric.S11.cubeCrossing_affine
