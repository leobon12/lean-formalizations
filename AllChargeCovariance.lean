import AllChargeCovariance.ProofFinal
import AllChargeCovariance.StatementCheckDiffeo

/-!
# Conformal covariance of exponential metrics at every set-to-set charge, in every dimension `d ≥ 2`

* `AllChargeCovariance.Proofs.coordinate_change`: Theorem 1.1 of "Conformal covariance of exponential metrics at every set-to-set charge" for `d ≥ 3`, every `ψ > 0` and every sign of the charge.
* `AllChargeCovariance.Proofs.coordinate_change_plane`: Theorem 1.1 for `d = 2` and every `ψ > 0`.
* `StatementDefs`, `StatementField`, `StatementDiffeo`, `StatementInversion`: the definitions on which the two statements rest. The assertion is `CoordinateChange D q`, with (4), (5) and (6).
* `StatementCheck*`: theorems which show that these definitions mean what they should, and are not empty.

"The paper" in the comments is the paper above. `results/all-charge-conformal-covariance/RESULTS.md` compares its numbered results with this library.
-/
