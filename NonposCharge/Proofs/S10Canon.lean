import NonposCharge.Proofs.S10CanJ
import NonposCharge.Proofs.S10CanL
import NonposCharge.Proofs.S10Scl
import NonposCharge.Proofs.S10Lcl
import NonposCharge.Proofs.S10Crt
import NonposCharge.Proofs.S10Shl

/-!
# Proposition 10.5 (`prop:canonsystem`): the canonical scale family

The five parts (limit laws with functions of the noise, scaling, locality, certificates, shell inequality) put together.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

/-- **Proposition 10.5** (`prop:canonsystem`). -/
theorem canonical_scaleFamily (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (S : Setup K P) :
    IsScaleFamily K ξ (S.canon ξ) ∧
    (∀ Pi : Measure (S.limitSet ξ), IsProbabilityMeasure Pi → MeasurePreserving (S.canon ξ).shift Pi Pi →
      IsScaleSystem K ξ (S.canon ξ) Pi) ∧
    ∀ ω : S.limitSet ξ,
      (∃ ω' : S.limitSet ξ, (S.canon ξ).law ω' = ((S.canon ξ).law ω).map (fun p => (p.1, p.2.2, p.2.1)) ∧
        ∀ j, (S.canon ξ).kD j ω' = (S.canon ξ).kE j ω ∧ (S.canon ξ).kE j ω' = (S.canon ξ).kD j ω) ∧
      ∀ X : Triple d → ExtMetric (Space d), (X = fun p => p.2.1) ∨ (X = fun p => p.2.2) →
        (∀ᵐ p ∂(S.canon ξ).law ω, 0 < shellDist (X p) ∧ shellDist (X p) < ∞) ∧
        ∫⁻ p, (shellDist (X p))⁻¹ ∂(S.canon ξ).law ω = 1 :=
  S10Can.canonical_scaleFamily_of_parts S10Can.part_key (S10Can.part_scaling K ξ) S10Can.part_local S10Can.part_cert
    (S10Can.part_shell d ξ) hd hξ hq S

end NonposCharge.Proofs
