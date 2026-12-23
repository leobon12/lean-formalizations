import NonposCharge.Proofs.S04Law
import NonposCharge.Defs.S05

/-! # lem:Alaw, and the transfer of upper profiles between setups -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs
variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem Setup.A_eq (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (S : NonposCharge.Setup K P) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    (S' : NonposCharge.Setup K P') (t : ℝ≥0) : S.A ξ t = S'.A ξ t := Setup_A_eq hd hξ S S' t

theorem IsUpperProfile.transfer (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {S : NonposCharge.Setup K P} {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} (S' : NonposCharge.Setup K P') {Θ : Set ℝ≥0} {K₀ : ℝ} {B : ℝ≥0 → ℝ} (h : NonposCharge.IsUpperProfile S ξ Θ K₀ B) :
    NonposCharge.IsUpperProfile S' ξ Θ K₀ B :=
  ⟨h.index, h.pos, fun t ht => (Setup_A_eq hd hξ S' S t).trans_le (h.A_le t ht), h.sub_le⟩

end NonposCharge.Proofs
