import SubcriticalLimit.Proofs.SubcriticalLimitOf
import SubcriticalLimit.Bridge

/-!
# Theorem B (The subcritical limit)

`Proofs.subcritical_limit` is Theorem B. The continuity in the parameter is
`ChargeContinuity.Proofs.canonical_continuous_modification`.
-/

set_option autoImplicit false
open MeasureTheory Set
open PositiveQMetric AllChargeCovariance
open HigherDimLQGMetric (IsNormalizedLGF ContMetric)

namespace SubcriticalLimit.Proofs

theorem subcritical_limit {d : ℕ} (hd : 3 ≤ d) :
    ∃ (Dhat : ℝ → Distribution d → ContMetric d) (ε : ℝ → ℝ), IsModification d Dhat ∧ (∀ θ ∈ Ioo 0 (zetaC d / (2 * √(2 * d))), 0 < ε θ ∧ ε θ < zetaC d) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P →
        ∀ᵐ ω ∂P, HasSubcriticalLimit ε fun ζ => Dhat ζ (h ω) :=
  have : NeZero d := ⟨by omega⟩
  subcritical_limit_of_B00 hd (B00Bridge.stB00a hd fun h => ChargeContinuity.Proofs.exists_canonical_normalized h)
    (B00Bridge.stB00 hd fun h => ChargeContinuity.Proofs.canonical_continuous_modification h)

end SubcriticalLimit.Proofs
