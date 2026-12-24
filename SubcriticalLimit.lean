import SubcriticalLimit.Proofs

/-!
# Critical exponential metrics in higher dimensions: Euclidean topology and the subcritical limit

"The paper" in the comments is "Critical exponential metrics in higher dimensions: Euclidean topology and the subcritical limit". For every `d ≥ 3`:

* `SubcriticalLimit.Proofs.critical_topology`: Theorem A.
* `SubcriticalLimit.Proofs.subcritical_limit`: Theorem B.
* `StatementDefs`: the definitions on which the two statements rest; `StatementCheck*`: theorems which show that they mean what they should.

The propositions `Skel.StA01`, …, `Skel.StB07` are the exact statements of the steps of the proof of Theorem A (`StA..`) and of Theorem B (`StB..`); the numbers in these names have no meaning in the paper.
`results/critical-metric-subcritical-limit/RESULTS.md` compares the numbered results of the paper with this library.
-/
