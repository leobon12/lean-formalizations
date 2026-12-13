import CriticalCase.Frozen.MK.Theorem11Crit
import CriticalCase.Frozen.CD.Theorem12Crit

/-!
# The critical case γ = √(2d): conformal dimension and Minkowski content

Library root written for the public release. It imports the two sealed frozen theorems at the critical value
γ = √(2d), for every d ≥ 2:

* `CriticalCase.MK.theorem11_crit`: Theorem 1.1 of *Almost sure Minkowski content for subcritical and critical
  exponential metrics in every dimension* at γ = √(2d), in the paper's white-noise form (the critical derivative
  measure is pinned down as an almost-sure vague limit inside the statement);
* `CriticalCase.CD.theorem12_crit`: Theorem 1.2 of *Conformal dimension of subcritical and critical exponential
  metrics* at γ = γ_c = √(2d) (Q = √(2d)).

Each anchor's body is `by exact` its provider in `CriticalCase/Frozen/Provider/`. Both theorems are proved for every
strong exponential metric at Q = √(2d); no such continuous metric is constructed in Lean, so they are conditional on
an existence result for the critical metric (see `results/conformal-dimension-exponential-metrics/README.md` and `results/minkowski-content/README.md`). Everything else in the
`CriticalCase` folder is exactly the import closure of these two modules.
-/
