import StrongConfluence.PlaneFieldMap
import StrongConfluence.PlaneMetricMap

/-!
# The hypotheses (M1) to (M3) under a linear isometry `A : E ≃ F`

If `D` on `E` satisfies (M1) to (M3) with the pin `ρ`, then `g ↦ D_{g∘A}(A⁻¹x, A⁻¹y)` on `F` satisfies them with the pin `ρ ∘ A⁻¹`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter
open PositiveQMetric AllChargeCovariance
open scoped Distributions ENNReal

namespace StrongConfluence.Plane

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasureSpace F] [BorelSpace F]

omit [MeasureSpace E] [BorelSpace E] [MeasureSpace F] [BorelSpace F] in
/-- The assignment `g ↦ D_{g∘A}(A⁻¹·, A⁻¹·)`. -/
def carry (A : E ≃ₗᵢ[ℝ] F) (D : Dist E → LSCMetric E) (g : Dist F) : LSCMetric F := pullM A.symm (D (rot A g))

omit [MeasureSpace E] [BorelSpace E] [MeasureSpace F] [BorelSpace F] in
theorem carry_apply (A : E ≃ₗᵢ[ℝ] F) (D : Dist E → LSCMetric E) (g : Dist F) (x y : F) : carry A D g (x, y) = D (rot A g) (A.symm x, A.symm y) := rfl

omit [MeasureSpace E] [BorelSpace E] [MeasureSpace F] [BorelSpace F] in
theorem toExtMetric_carry (A : E ≃ₗᵢ[ℝ] F) (D : Dist E → LSCMetric E) (g : Dist F) : (carry A D g).toExtMetric = pullE A.symm (D (rot A g)).toExtMetric := rfl

omit [MeasureSpace E] [BorelSpace E] [MeasureSpace F] [BorelSpace F] in
theorem rot_similar_symm (A : E ≃ₗᵢ[ℝ] F) {r : ℝ} (hr : 0 < r) (z : F) (g : Dist F) : rot A (similar hr z g) = similar hr (A.symm z) (rot A g) := by
  have h := rot_similar A hr (A.symm z) g
  rwa [A.apply_symm_apply] at h

theorem similar_pushPin {A : E ≃ₗᵢ[ℝ] F} (hA : MeasurePreserving A) (ρ : PinDensity E) {r : ℝ} (hr : 0 < r) (z : F) (g : Dist F) :
    similar hr z g (pushPin hA ρ).toFun = similar hr (A.symm z) (rot A g) ρ.toFun := by
  rw [← rot_similar_symm, rot_apply]; rfl

theorem carry_shift [IsLocallyFiniteMeasure (volume : Measure E)] [IsLocallyFiniteMeasure (volume : Measure F)] {A : E ≃ₗᵢ[ℝ] F} (hA : MeasurePreserving A) (D : Dist E → LSCMetric E) (g : Dist F) (c : ℝ)
    {r : ℝ} (hr : 0 < r) (z u v : F) :
    carry A D (addF (similar hr z g) fun _ => c) (u, v) = D (addF (similar hr (A.symm z) (rot A g)) fun _ => c) (A.symm u, A.symm v) := by
  rw [carry_apply, rot_addF hA _ continuous_const, rot_similar_symm]

section Clauses
variable {A : E ≃ₗᵢ[ℝ] F} (hA : MeasurePreserving A) {ξ q : ℝ} {ρ : PinDensity E} {D : Dist E → LSCMetric E} (hD : IsExponentialMetric ξ q ρ D)
  {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → Dist F} (hh : IsPinnedField (pushPin hA ρ) h P)
include hD hh

theorem carry_measurable : AEMeasurable (fun ω => carry A D (h ω)) P := by
  have h1 : AEMeasurable (fun ω => D (rot A (h ω))) P := hD.measurable P (fun ω => rot A (h ω)) (isPinnedField_rot hA ρ hh)
  exact (measurable_pullM A.symm).comp_aemeasurable h1

theorem carry_length : ∀ᵐ ω ∂P, (carry A D (h ω)).toExtMetric.IsLength := by
  filter_upwards [hD.length P (fun ω => rot A (h ω)) (isPinnedField_rot hA ρ hh)] with ω hω
  rw [toExtMetric_carry]; exact isLength_pullE A.symm hω

theorem carry_curves : ∀ᵐ ω ∂P, ∀ (γ : ℝ → F) (a b : ℝ), (carry A D (h ω)).toExtMetric.IsCurve γ a b → (carry A D (h ω)).toExtMetric.len γ a b ≠ ∞ → ContinuousOn γ (Icc a b) := by
  filter_upwards [hD.curves P (fun ω => rot A (h ω)) (isPinnedField_rot hA ρ hh)] with ω hω
  rw [toExtMetric_carry]; exact curves_pullE A.symm hω

theorem carry_component : ∀ᵐ ω ∂P, OneFiniteComponent (carry A D (h ω)).toExtMetric := by
  filter_upwards [hD.component P (fun ω => rot A (h ω)) (isPinnedField_rot hA ρ hh)] with ω hω
  rw [toExtMetric_carry]; exact oneFiniteComponent_pullE A.symm hω

variable [IsLocallyFiniteMeasure (volume : Measure E)] [IsLocallyFiniteMeasure (volume : Measure F)]

theorem carry_const (c : ℝ) : ∀ᵐ ω ∂P, ∀ x y : F, carry A D (addF (h ω) fun _ => c) (x, y) = ENNReal.ofReal (Real.exp (ξ * c)) * carry A D (h ω) (x, y) := by
  filter_upwards [hD.add_const P (fun ω => rot A (h ω)) (isPinnedField_rot hA ρ hh) c] with ω hω x y
  rw [carry_apply, carry_apply, rot_addF hA _ continuous_const]
  exact hω _ _

theorem carry_smooth (f : 𝓓((⊤ : Opens F), ℝ)) : ∀ᵐ ω ∂P, ∀ x y : F,
    carry A D (addF (h ω) f) (x, y) = NonposCharge.weyl (carry A D (h ω)).toExtMetric (fun z => Real.exp (ξ * f z)) (x, y) := by
  filter_upwards [hD.add_smooth P (fun ω => rot A (h ω)) (isPinnedField_rot hA ρ hh) (push A.symm f)] with ω hω x y
  rw [carry_apply, toExtMetric_carry, weyl_pullE, rot_addF hA _ f.contDiff.continuous]
  exact hω _ _

theorem carry_scaling (z : F) (r : ℝ) (hr : 0 < r) : ∀ᵐ ω ∂P, ∀ u v : F,
    carry A D (h ω) (z + r • u, z + r • v) = ENNReal.ofReal (r ^ (ξ * q) * Real.exp (ξ * similar hr z (h ω) (pushPin hA ρ).toFun)) *
      carry A D (addF (similar hr z (h ω)) fun _ => -(similar hr z (h ω) (pushPin hA ρ).toFun)) (u, v) := by
  have h1 := hD.scaling P (fun ω => rot A (h ω)) (isPinnedField_rot hA ρ hh) (A.symm z) r hr
  refine h1.mono fun ω hω u v => ?_
  have h2 := hω (A.symm u) (A.symm v)
  have h3 : ∀ w : F, A.symm (z + r • w) = A.symm z + r • A.symm w := fun w => by rw [map_add, map_smul]
  rw [carry_shift hA, similar_pushPin, carry_apply, h3, h3]
  exact h2

end Clauses

/-- **(M1) to (M3) are carried along a linear isometry.** -/
theorem isExponentialMetric_carry [IsLocallyFiniteMeasure (volume : Measure E)] [IsLocallyFiniteMeasure (volume : Measure F)] {A : E ≃ₗᵢ[ℝ] F} (hA : MeasurePreserving A) {ξ q : ℝ} {ρ : PinDensity E}
    {D : Dist E → LSCMetric E} (hD : IsExponentialMetric ξ q ρ D) : IsExponentialMetric ξ q (pushPin hA ρ) (carry A D) := by
  constructor
  · intro Ω _ P _ h hh; exact carry_measurable hA hD P hh
  · intro Ω _ P _ h hh; exact carry_length hA hD P hh
  · intro Ω _ P _ h hh; exact carry_curves hA hD P hh
  · intro Ω _ P _ h hh; exact carry_component hA hD P hh
  · intro Ω _ P _ h hh; exact carry_const hA hD P hh
  · intro Ω _ P _ h hh; exact carry_smooth hA hD P hh
  · intro Ω _ P _ h hh; exact carry_scaling hA hD P hh

end StrongConfluence.Plane
