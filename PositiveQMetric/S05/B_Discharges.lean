import PositiveQMetric.S05.Inputs
import PositiveQMetric.S04.PathApproximation
import PositiveQMetric.S04.Erasure

/-!
# Discharge of `FiniteCutoffDistanceInput` (SV-04.1) from §4 (second prover)

`FiniteCutoffDistanceInput d` (declared in `S05/Inputs.lean`, producing step SV-04.1,
paper text lines 864–868) says that the shared LFPP distance `weightedDistanceIn`
in an open connected domain equals the generic weighted length distance
`HigherDimLQGMetric.weylDistOn` of the density `exp(ξφ)`. Both directions are
already proved in `PositiveQMetric/S04`:

* `S04.weightedDistanceIn_eq_euclidean_weightedDistOn` (PathApproximation, SV-04.1):
  for every OPEN `U`, the literal piecewise-`C¹` infimum equals the Euclidean
  extended-metric weighted distance;
* `S04.euclidean_weightedDistOn` (Erasure): the Euclidean extended-metric weighted
  distance is `weylDistOn`.

The connectedness hypothesis of the input is not needed.
-/

set_option autoImplicit false
noncomputable section

namespace PositiveQMetric

/-- **`FiniteCutoffDistanceInput` holds in every dimension** (SV-04.1). -/
theorem finiteCutoffDistanceInput_holds (d : ℕ) : FiniteCutoffDistanceInput d := by
  intro xi φ U hU _ x _ y _
  rw [S04.weightedDistanceIn_eq_euclidean_weightedDistOn xi φ hU x y,
    S04.euclidean_weightedDistOn]

end PositiveQMetric

#print axioms PositiveQMetric.finiteCutoffDistanceInput_holds
