import NonposCharge.Proofs.S16CrsBar
import NonposCharge.Proofs.S16SmaGeo

/-!
# Proposition 16.11 (`prop:zero`): the case `q = 0`
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- **Proposition 16.11** (`prop:zero`), the case `q = 0`. -/
theorem charge_zero [NeZero d] (hd : 3 ≤ d) {K : NoiseKernel d} {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ = 0)
    {X : Distribution d → LSCMetric (Space d)} (hX : IsStrongExpMetric ξ (charge K ξ) X)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (pin : Pinning d) :
    ∀ᵐ ω ∂P, ComponentComplete (X (S.hp pin ω)).toExtMetric ∧ FinitePairsGeodesic (X (S.hp pin ω)).toExtMetric ∧
      BoundedSetsBounded (X (S.hp pin ω)).toExtMetric := by
  filter_upwards [(barriers hd hξ hq.le hX S pin).2 hq, ae_locallyRegular_h hd hξ hX S pin] with ω h1 h2
  obtain ⟨h3, h4⟩ := complete_geodesic hd h2 (X (S.hp pin ω)).lowerSemicontinuous h1
  exact ⟨h3, h4, h1⟩

end NonposCharge.Proofs
