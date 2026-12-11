import PositiveQMetric.S03.Decomposition

/-!
# Stationarity and orthogonal symmetry of the entire fine process

SV-03.1, paper (3.1), text lines 662–669 (PDF p. 13). This is an adapter
from the exact translated scaling law and the stationary convolution symmetries
of §2. Equality is equality of laws in the continuous-function space.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PositiveQMetric

/-- The fine field at every ordered cutoff pair is stationary and invariant
under every orthogonal spatial map; signed coordinate permutations are included. -/
theorem fine_convolution_stationary_isometry {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ρ : Mollifier d} {H X : ℝ≥0 → Ω → C(Space d, ℝ)}
    {F : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X F)
    (hsym : ConvolutionSymmetryInput P X) {m n : ℕ} (hmn : m ≤ n)
    (z : Space d) (O : Space d ≃ₗᵢ[ℝ] Space d) :
    IdentDistrib (fun ω => (F (natCutoffs m n hmn) ω).comp
      ⟨fun x => z + O x, continuous_const.add O.continuous⟩)
      (F (natCutoffs m n hmn)) P P := by
  let T : C(Space d, Space d) := ⟨O, O.continuous⟩
  let U : C(Space d, Space d) :=
    ⟨fun x => (rscale m)⁻¹ • x, by fun_prop⟩
  have hrot := (fine_convolution_scaling h210 hmn z).comp
    (ContinuousMap.continuous_precomp T).measurable
  have hsym' : IdentDistrib
      (fun ω => (X ((n - m : ℕ) : ℝ≥0) ω).comp T)
      (X ((n - m : ℕ) : ℝ≥0)) P P := by
    simpa only [T, ContinuousMap.comp_apply, zero_add] using
      convolution_stationary_isometry hsym (n - m) 0 O
  have h := ((hrot.trans hsym').trans (fine_convolution_scaling h210 hmn 0).symm).comp
    (ContinuousMap.continuous_precomp U).measurable
  convert h using 1
  · funext ω
    ext x
    simp only [Function.comp_apply, ContinuousMap.comp_apply, fieldPullback, T, U, ContinuousMap.coe_mk,
      map_smul, smul_smul, mul_inv_cancel₀ (rscale_pos m).ne', one_smul]
  · funext ω
    ext x
    simp only [Function.comp_apply, ContinuousMap.comp_apply, fieldPullback, U, ContinuousMap.coe_mk,
      zero_add, smul_smul, mul_inv_cancel₀ (rscale_pos m).ne', one_smul]

#print axioms fine_convolution_stationary_isometry

end PositiveQMetric
