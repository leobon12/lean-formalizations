import NonposCharge.Proofs.Final

/-!
# LQG metrics at nonpositive charge, in dimension `d ≥ 3`

* `NonposCharge.Proofs.TheoremA`, `NonposCharge.Proofs.TheoremB`: Theorems A and B of "Existence and uniqueness of LQG metrics
  at nonpositive charge", all clauses.
* `NonposCharge.Proofs.main_theorem`: existence, convergence and uniqueness for the sharp cutoffs `h_t` of the white-noise
  decomposition, for the field pinned by the average over the unit sphere (Theorem 1.10 in the numbering explained below).

**Numbering in the comments.** "The paper" is the paper above. "The text" is the written proof which the formalization follows. It has its
own numbering: numbers such as "Theorem 1.10" or "Lemma 11.7" and labels such as `lem:restore` refer to it, unless the comment
says "the paper". `results/nonpositive-charge-metric/RESULTS.md` lists all numbered results of the text with their Lean names.
-/
