import SubcriticalLimit.SkelJoinT1
import SubcriticalLimit.A16Join
import SubcriticalLimit.A06Main
import SubcriticalLimit.A09Main

/-!
# Theorem A (Critical topology)

`Proofs.critical_topology` is Theorem A.
-/

set_option autoImplicit false
open MeasureTheory
open PositiveQMetric AllChargeCovariance
open HigherDimLQGMetric (IsNormalizedLGF)

namespace SubcriticalLimit.Proofs

/-- **Theorem A (Critical topology).** Let `d ≥ 3` and let `D` be a strong exponential metric with the critical parameter `c`. Almost surely `D_h` is finite, induces the Euclidean topology, has the logarithmic modulus (1.2) on
every compact set for every `0 < θ < c/(2√(2d))`, and has no singular points. -/
theorem critical_topology {d : ℕ} (hd : 3 ≤ d) {D : Distribution d → LSCMetric (Space d)} (hD : IsStrongMetric (zetaC d) (Q d (zetaC d)) D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, HasCriticalTopology (D (h ω)) :=
  Skel.critical_topology_of hd (A16.of_A06_A09 hd (A06.main hd) (A09.main hd)) hD P h hh

end SubcriticalLimit.Proofs
