import PositiveQMetric.Field.ExponentBounds
import PositiveQMetric.S01.StationarySplit
import HigherDimLFPP.Paths.Compare

/-!
# The exact LFPP coordinate change (2.7), for constrained distances

For `r > 0`, a center `z`, an open or arbitrary constraint `V`, and any real constant `c`,

`D_h^ε(z + r x, z + r y; z + rV) = r e^{ξ c} D_{h̃}^{ε/r}(x, y; V)`,  `h̃ = h(r · + z) − c`,

for the literal compact-mollifier approximant `lfppDistanceIn` of (2.7), including the value `∞`
when no path exists. With `c = h_r(z)` the field `h̃` has the law of `h` (F-0 `wholeSpace_scaling`).
Ingredients: the general compact-mollifier scaling `mollify_affine` (F-0 proves the case `ε = r`,
`mollify_affine_unit`), F-0 `mollify_addConst`, PR-SV-01's `weightedDistanceIn_similarity`, and
the library `HigherDimLFPP.lfppDistOn_add_const`. (PR-SV-11's uncommitted `S11/LFPPScaling.lean`
proves the unconstrained version; this file does not depend on it.)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace PositiveQMetric.Bridges

open HigherDimLQGMetric

variable {d : ℕ}

/-- The rescaled cutoff `ε / r`. -/
def divScaleF (ε r : Scale) : Scale := ⟨ε.1 / r.1, div_pos ε.2 r.2⟩

/-- Exact change of scale and center for the compact convolution:
`(h * ρ_ε)(z + r u) = (h(r · + z) * ρ_{ε/r})(u)`. -/
theorem mollify_affine (ρ : Mollifier d) (ε r : Scale) (h : Distribution d) (z u : Space d) :
    mollify ρ ε h (z + r.1 • u) = mollify ρ (divScaleF ε r) (affineComp r.1 z h) u := by
  change h (mollifierTest ρ ε (z + r.1 • u)) =
    affineComp r.1 z h (mollifierTest ρ (divScaleF ε r) u)
  rw [affineComp_apply, ← smul_eq_mul, ← map_smul]
  congr 1
  apply TestFunction.ext
  intro y
  change (ε.1 ^ d)⁻¹ * ρ.1 (ε.1⁻¹ • ((z + r.1 • u) - y)) =
    (r.1 ^ d)⁻¹ * (testAffinePull r.1 z (mollifierTest ρ (divScaleF ε r) u)) y
  rw [testAffinePull_apply r.2.ne', mollifierTest_apply]
  have hr := r.2.ne'
  have he := ε.2.ne'
  have harg : (divScaleF ε r).1⁻¹ • (u - r.1⁻¹ • (y - z)) = ε.1⁻¹ • (z + r.1 • u - y) := by
    simp only [divScaleF, inv_div]
    have h1 : r.1 / ε.1 * r.1⁻¹ = ε.1⁻¹ := by field_simp
    have h2 : r.1 / ε.1 = ε.1⁻¹ * r.1 := by ring
    rw [smul_sub, smul_smul, h1, h2, mul_smul]
    module
  rw [harg]
  have hpow : ((divScaleF ε r).1 ^ d)⁻¹ = r.1 ^ d * (ε.1 ^ d)⁻¹ := by
    simp only [divScaleF, div_pow, inv_div]
    field_simp
  rw [hpow]
  field_simp

/-- A constant shift of the field multiplies the constrained LFPP distance by `e^{ξc}`. -/
theorem weightedDistanceIn_add_const (ξ : ℝ) {φ : Space d → ℝ} (hφ : Continuous φ) (c : ℝ)
    (U : Set (Space d)) (x y : Space d) :
    weightedDistanceIn ξ (fun u => φ u + c) U x y =
      ENNReal.ofReal (Real.exp (ξ * c)) * weightedDistanceIn ξ φ U x y := by
  have hφc : Continuous fun u => φ u + c := hφ.add continuous_const
  by_cases hj : HigherDimLFPP.PcwJoined U x y
  · rw [weightedDistanceIn_eq_ofReal ξ hφc hj, weightedDistanceIn_eq_ofReal ξ hφ hj,
      HigherDimLFPP.lfppDistOn_add_const, ENNReal.ofReal_mul (Real.exp_pos _).le]
  · rw [weightedDistanceIn_eq_top ξ _ hj, weightedDistanceIn_eq_top ξ _ hj,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne']

/-- **(2.7), exact coordinate change for the constrained approximants.** -/
theorem lfppDistanceIn_affine (ξ : ℝ) (ρ : Mollifier d) (ε r : Scale) (h : Distribution d)
    (z : Space d) (c : ℝ) (V : Set (Space d)) (x y : Space d) :
    lfppDistanceIn ξ ρ ε h ((fun u => z + r.1 • u) '' V) (z + r.1 • x) (z + r.1 • y) =
      ENNReal.ofReal r.1 * ENNReal.ofReal (Real.exp (ξ * c)) *
        lfppDistanceIn ξ ρ (divScaleF ε r) (addConst (affineComp r.1 z h) (-c)) V x y := by
  rw [lfppDistanceIn, S01.weightedDistanceIn_similarity ξ (continuous_mollify ρ ε h) z r.2 V x y,
    mul_assoc]
  congr 1
  have hf : (fun u => mollify ρ ε h (z + r.1 • u)) = fun u =>
      mollify ρ (divScaleF ε r) (addConst (affineComp r.1 z h) (-c)) u + c := by
    funext u
    rw [mollify_affine, mollify_addConst]
    ring
  rw [hf, weightedDistanceIn_add_const ξ (continuous_mollify ρ _ _)]
  rfl

end PositiveQMetric.Bridges
