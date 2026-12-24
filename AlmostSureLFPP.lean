import AlmostSureLFPP.Proofs

/-!
# Almost sure convergence of Liouville first passage percolation, in every dimension `d ≥ 2`

"The paper" in the comments is "Almost sure convergence of Liouville first passage percolation to the LQG metric". The theorems are in `AlmostSureLFPP.Proofs`:

* `lfpp_tendsto_ae`: the Theorem of page 1.
* `lfppCharge_eq`, `lfppCharge_eq_setCharge`, `lfppCharge_plane`: the charge.
* `isLQGMetric_unique`, `exists_normalizedBy`, `normalizedBy_unique`, `convolution_converges`, `heat_converges`, `sharp_converges`: Corollary 1.1.
* `exists_isHeatConvolution`, `exists_hasJointSharpField`: the regularizations exist.

`StatementField`, `StatementMetric`, `StatementCutoffs` have the definitions on which these statements rest; `StatementCheck*` has theorems which show that the definitions mean what they should.

The proof is cut into steps. A proposition `Skel.StB5` is the exact statement of a step; the files `Skel*` have these statements, and `JoinRest.lean` has a table with their labels, their content, the section of the paper and the files with the proof. `SkelTopC`, `SkelTopNow`, `JoinRest` and `Proofs` put all steps together.
`results/almost-sure-lfpp/RESULTS.md` compares the numbered results of the paper with this library.
-/
