import ChargeContinuity.Proofs

/-!
# Almost sure continuity of log-correlated metrics in the Weyl parameter, in every dimension `d ≥ 2`

"The paper" in the comments is "Almost sure continuity of log-correlated metrics in the Weyl parameter". The theorems are in `ChargeContinuity.Proofs`:

* `continuous_modification`: the Main theorem.
* `continuousAt_values`: Corollary 8.3, on the whole axis `ψ > 0`.
* `canonical_continuous_modification`: Corollary 9.2, with no assumption, for every sign of the charge; `canonical_continuousAt_values`: Corollary 8.3 for the canonical metrics.
* `canonical_isMetricAssignment`, `exists_canonical_normalized`: the canonical metrics satisfy Definition 1.1, and they exist with the normalization (N) for all `ψ > 0`.

`StatementAssignment`, `StatementModification`, `StatementCanonical` have the definitions on which these statements rest; `StatementCheck*` has theorems which show that the definitions mean what they should.

The proof is cut into steps. A proposition `Skel.StB5` (or `Skel.NdB7`) is the exact statement of a step, the files `B5*.lean` prove it, and `Closing.lean`, `Proofs.lean` put all steps together.
The letters go through the paper: `A` tools, `B` Section 2, `C` Section 3, `D` Section 4, `P` Section 5, `Q` Section 6, `R` Section 7, `S` Section 8, `U` and `X` Section 9, `CH` the chaos. The numbers in these names have no meaning in the paper.
`results/charge-parameter-continuity/RESULTS.md` compares the numbered results of the paper with this library.
-/
