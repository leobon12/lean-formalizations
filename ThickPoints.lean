import ThickPoints.Proofs
import ThickPoints.StatementBCheckChaos

/-!
# Critical percolation of thick points in every dimension at least three

"The paper" in the comments is "Critical percolation of thick points in every dimension at least three" (24 December 2026). The 35 main theorems are in `ThickPoints.Proofs`:

* Theorem 1.1, (1.2) and the paragraph after it: `alphaC_bounds`, `critical_connectivity`, `four_suprema`, `max_uniform_slope`, `approximation`, `box_crossings`, `supersets`.
* The two formulas for the threshold: `first_formula`, `first_formula_kernel`, `second_formula`.
* Theorem 1.2 and Theorem 12.1: `alphaC_two`, `alphaC_strictMono`, `geometry_of_level_sets`, `no_embedded_disk`, `strict_comparison`, `critical_dimension_one`; the plane: `planar_disconnection`, `planar_negative_levels`.
* Theorem 11.1: `graphs_in_thick_sets`, `alphaC_order`.
* Theorem 10.1: `lfppExponent_spec`, `distance_exponents`, `alphaC_add_lfppExponent`, `point_to_point`, `point_to_point_exponent`, for every kernel `distance_exponents_kernel`, `point_to_point_kernel`; `lfppExponent_eq_setCharge`.
* Corollaries 9.1 and 9.2: `endpoint_strengths`, `endpoint_strengths_fixed`, for every kernel `endpoint_strengths_kernel`, `endpoint_strengths_fixed_kernel`; `typical_chaos_points`; `exists_field_of_bands`, `exists_field_of_bands_kernel`.

`StatementDefs`, `StatementDim`, `StatementBDefs`, `StatementBKernels` have the definitions on which these statements rest; `StatementCheck*`, `StatementBCheck*` have theorems which show that the definitions mean what they should.

The proof is cut into steps. The exact statement of the step `X` (for example `S1` or `P13`) is the proposition `StX` in one of the files `Skel*`. `JnInputs.lean` has the theorem `Jn.X` for every step, in the order of dependence, and names its proof; `JnMain.lean` puts the steps together. Files with the same two letters belong together.
`results/critical-thick-point-percolation/RESULTS.md` compares the numbered results of the paper with this library.
-/
