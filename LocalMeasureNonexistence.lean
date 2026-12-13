import LocalMeasureNonexistence.Frozen.Theorem12
import LocalMeasureNonexistence.Frozen.RepIndep

/-!
# Nonexistence of local Q-covariant measures in every dimension d ≥ 2

Library root written for the public release. It imports the two sealed frozen theorems of *A higher-dimensional
nonexistence theorem for local Q-covariant measures*, for every d ≥ 2:

* `LocalMeasureNonexistence.theorem12`: Theorem 1.2 and its corollary (0 < Q < √(2d)): a measurable, local,
  Q-covariant assignment of measures to admissible fields is either almost surely zero for every admissible field on
  every domain, or almost surely infinite on every nonempty open set; if it is almost surely locally finite, it is zero;
* `LocalMeasureNonexistence.repIndep`: the reference field Ĥ = H + C of §1 does not depend on the representative H
  of the log-correlated field (mutual absolute continuity of the laws), so Definition 1.1 gives one admissible class.

Each anchor's body is `by exact` its provider in `LocalMeasureNonexistence/Frozen/Provider/`. Everything else in the
`LocalMeasureNonexistence` folder is exactly the import closure of these two modules.
-/
