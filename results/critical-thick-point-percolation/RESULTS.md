# The numbered results of the paper and their Lean counterparts

"The paper" is *Critical percolation of thick points in every dimension at least three*, 24 December 2026, 42 pages.
Theorems 1.1, 1.2, 10.1, 11.1 and 12.1, Corollaries 9.1 and 9.2, display (1.2) and the two formulas for α_c(d) are formalized in full. The intermediate results are proved in the form which the Lean proof uses. The last column says how that form is related to the text:
"as stated", "another form" (a Lean theorem with the same role; the difference is named), "not used" (the Lean proof goes another way there; nothing is asserted about the statement of the paper), or "not formalized".

The proof is cut into steps. The exact statement of a step is a definition `St… : Prop` in one of the files `Skel*`; the link "proof" leads to the theorem in [`JnInputs.lean`](../../ThickPoints/JnInputs.lean) which proves it, without a hypothesis, and which names the file of the proof.
[`JnMain.lean`](../../ThickPoints/JnMain.lean) puts the steps together. A *routes package* below means the output of Sections 5 and 6 which Section 7 needs: connections between nearby points at all scales with an error o(n).

## Main results

| Paper | Content | Lean | Relation |
|---|---|---|---|
| **Theorem 1.1**, the number, p. 1 | 0 < α_c(d) ≤ √(2(d−1)), d ≥ 3 | [`Proofs.alphaC_bounds`](../../ThickPoints/Proofs.lean#L23) | **in full** |
| **Theorem 1.1**(i)–(iii), p. 1 | joining inside every connected open set at the critical level; density, path connectedness and paths to infinity up to it; total disconnection above it | [`Proofs.critical_connectivity`](../../ThickPoints/Proofs.lean#L33) | **in full** |
| p. 1, after Theorem 1.1 | the four suprema agree and are attained | [`Proofs.four_suprema`](../../ThickPoints/Proofs.lean#L45) | **in full**: the set of levels with each property is (−∞, α_c(d)] |
| **(1.2)**, p. 2 | the largest uniform lower slope of a curve from x to y, attained by a curve as in (i) | [`Proofs.max_uniform_slope`](../../ThickPoints/Proofs.lean#L55) | **in full** |
| p. 2, "Even more, …" | uniform approximation of every curve with distinct endpoints | [`Proofs.approximation`](../../ThickPoints/Proofs.lean#L65) | **in full** |
| p. 2, "Thus every box …" | crossings of boxes between opposite faces | [`Proofs.box_crossings`](../../ThickPoints/Proofs.lean#L73) | **in full** |
| p. 2, "every superset …" | supersets of T_(α_c(d)) are path connected and locally path connected | [`Proofs.supersets`](../../ThickPoints/Proofs.lean#L79) | **in full** |
| p. 2, first formula | α_c(d) = lim (n log 2)⁻¹ sup min H_n almost surely | [`Proofs.first_formula`](../../ThickPoints/Proofs.lean#L87), [`first_formula_kernel`](../../ThickPoints/Proofs.lean#L94) | **in full**, for d ≥ 2 and every kernel of Section 2 (p. 21) |
| p. 2, second formula | α_c(d) = −lim_(ξ→∞) Q̃_d(ξ) | [`Proofs.second_formula`](../../ThickPoints/Proofs.lean#L195) | **in full** |
| **Theorem 1.2**, first display, p. 2 | α_c(2) = 0; α_c(2) < α_c(3) < ⋯ | [`Proofs.alphaC_two`](../../ThickPoints/Proofs.lean#L102), [`alphaC_strictMono`](../../ThickPoints/Proofs.lean#L111) | **in full** |
| **Theorem 1.2**, (1.3), (1.4) and the three sentences after them, p. 2 | Hausdorff dimension, covering dimension, the interval of dimension one, the union of the positive levels, simple closed curves | [`Proofs.geometry_of_level_sets`](../../ThickPoints/Proofs.lean#L123) | **in full** |
| p. 2, embedded disks | no embedded (d−1)-disk at a positive level | [`Proofs.no_embedded_disk`](../../ThickPoints/Proofs.lean#L133) | **in full** |
| p. 2, "α_c(d) has order √d" | bounds of both sides for large d | [`Proofs.alphaC_order`](../../ThickPoints/Proofs.lean#L162) | **in full** |
| p. 21, planar endpoint | in the plane T_α is totally disconnected for every α > 0 | [`Proofs.planar_disconnection`](../../ThickPoints/Proofs.lean#L106) | **in full** |
|  | in the plane every negative level has a nonsingleton component | [`Proofs.planar_negative_levels`](../../ThickPoints/Proofs.lean#L168) | not in the paper |
| **Corollary 9.1**, (9.1), p. 24 | inserted endpoint strengths, all β ≥ 0 at once, one curve for all β | [`Proofs.endpoint_strengths`](../../ThickPoints/Proofs.lean#L217), [`endpoint_strengths_kernel`](../../ThickPoints/Proofs.lean#L274) | **in full**, for every kernel |
| **Corollary 9.1**, (9.2), p. 24 | a fixed pair of points, all real β and all U at once | [`Proofs.endpoint_strengths_fixed`](../../ThickPoints/Proofs.lean#L226), [`endpoint_strengths_fixed_kernel`](../../ThickPoints/Proofs.lean#L284) | **in full**, for every kernel |
| **Corollary 9.2**, p. 24 | typical points of the chaos of parameter b, 0 < b < √(2d) | [`Proofs.typical_chaos_points`](../../ThickPoints/Proofs.lean#L235) | **in full** |
| **Theorem 10.1**(i), p. 27 | the exponent exists; heights almost surely and medians, for the crossing and for two compact sets | [`Proofs.lfppExponent_spec`](../../ThickPoints/Proofs.lean#L175), [`distance_exponents`](../../ThickPoints/Proofs.lean#L182), [`distance_exponents_kernel`](../../ThickPoints/Proofs.lean#L252) | **in full**, for d ≥ 3 and every kernel; the paper gives no range of d |
| **Theorem 10.1**(i), (10.1), p. 27 | 0 ≤ α_c(d) + Q̃_d(ξ) ≤ d/ξ | [`Proofs.alphaC_add_lfppExponent`](../../ThickPoints/Proofs.lean#L191) | **in full**, for d ≥ 3 |
| **Theorem 10.1**(ii), (10.2), p. 27 | point-to-point distances with inserted strengths, all real β at once; the point-to-point exponent max{Q̃_d(ξ), 0} | [`Proofs.point_to_point`](../../ThickPoints/Proofs.lean#L200), [`point_to_point_exponent`](../../ThickPoints/Proofs.lean#L207), [`point_to_point_kernel`](../../ThickPoints/Proofs.lean#L264) | **in full**, for d ≥ 3 and every kernel |
|  | Q̃_d(ξ) is the set-to-set charge of the released metrics | [`Proofs.lfppExponent_eq_setCharge`](../../ThickPoints/Proofs.lean#L246) | not in the paper |
| **Theorem 11.1**, p. 30 | graphs over cubes of dimension up to c₀d in T_(c₁√d); dim_top ≥ ⌊c₀d⌋ | [`Proofs.graphs_in_thick_sets`](../../ThickPoints/Proofs.lean#L152) | **in full** |
| **Theorem 12.1**, (12.1), p. 32 | α_c(d) > α_c(d−1), d ≥ 3; covering dimension one at the critical level | [`Proofs.strict_comparison`](../../ThickPoints/Proofs.lean#L138), [`critical_dimension_one`](../../ThickPoints/Proofs.lean#L142) | **in full** |

## Section 2: Fields and Gaussian estimates

| Paper | Content | Lean | Relation |
|---|---|---|---|
| p. 3, (2.1) | the kernels K; the ball kernel; H_(s,t), H_n | [`IsBandKernel`](../../ThickPoints/StatementDefs.lean#L117), [`isBandKernel_ballKernel`](../../ThickPoints/StatementCheckBall.lean#L105), [`IsBand`](../../ThickPoints/StatementDefs.lean#L135), [`exists_bands`](../../ThickPoints/StatementBCheckNoise.lean#L45) | definitions; the ball kernel is admissible, and the fields exist |
| p. 4 | independence of scales, similarity, finite range | [`StF6`](../../ThickPoints/SkelRT1.lean#L58) ([proof](../../ThickPoints/JnInputs.lean#L170)) | as stated |
| (2.2), (2.3), p. 4 | covariance and increments of H_n | [`StF7`](../../ThickPoints/SkelRT1.lean#L77) ([proof](../../ThickPoints/JnInputs.lean#L172)) | as stated |
| **Lemma 2.1**, p. 4 | uniform estimates for all H_k up to N | [`StF8`](../../ThickPoints/SkelRT1.lean#L85) ([proof](../../ThickPoints/JnInputs.lean#L173)), [`StF8as`](../../ThickPoints/SkelRT1.lean#L95) ([proof](../../ThickPoints/JnInputs.lean#L174)) | as stated, and an almost sure form for all n |
| (2.4), p. 4 | Gaussian concentration |  | from the released libraries |
| **Lemma 2.2**, (2.5), p. 4 | a field h with (h ∗ ρ_ε)(x) − H_n(x) = O(√n) | [`StF9b`](../../ThickPoints/SkelRT1.lean#L110) ([proof](../../ThickPoints/JnInputs.lean#L176)); [`Proofs.exists_field_of_bands`](../../ThickPoints/Proofs.lean#L241), [`exists_field_of_bands_kernel`](../../ThickPoints/Proofs.lean#L291) | as stated for n ≥ 1, for every kernel; one field for all ρ |
| **Lemma 2.2**, traces, p. 5 | the trace on an affine plane is a log-correlated field with the same thick points | [`StF9a`](../../ThickPoints/SkelRT1.lean#L101) ([proof](../../ThickPoints/JnInputs.lean#L175)), [`StF10a`](../../ThickPoints/SkelRT1.lean#L117) ([proof](../../ThickPoints/JnInputs.lean#L177)), [`StF10b`](../../ThickPoints/SkelRT1.lean#L124) ([proof](../../ThickPoints/JnInputs.lean#L178)), [`StD15a`](../../ThickPoints/SkelRT5.lean#L95) ([proof](../../ThickPoints/JnInputs.lean#L276)) | as stated |
| p. 5, last paragraph | transfer between realizations | [`StP9`](../../ThickPoints/SkelRT4.lean#L151) ([proof](../../ThickPoints/JnInputs.lean#L259)), [`StH0`](../../ThickPoints/SkelRT7.lean#L76) ([proof](../../ThickPoints/JnInputs.lean#L289)), [`StD10`](../../ThickPoints/SkelRT5.lean#L68) ([proof](../../ThickPoints/JnInputs.lean#L179)) | another form: a property of almost every realization holds for the law of the field, measurable or not |

## Section 3: The height of an annular crossing

| Paper | Content | Lean | Relation |
|---|---|---|---|
| **Lemma 3.1**, p. 6 | fine heights in all small boxes |  | not used |
| **Proposition 3.2**, p. 7 | the annular heights have a deterministic slope a ∈ [0, √(2(d−1))] | [`StS1`](../../ThickPoints/SkelX.lean#L16) ([proof](../../ThickPoints/JnInputs.lean#L198)), [`StS2`](../../ThickPoints/SkelX.lean#L20) ([proof](../../ThickPoints/JnInputs.lean#L199)), [`StS3`](../../ThickPoints/SkelX.lean#L27) ([proof](../../ThickPoints/JnInputs.lean#L200)), [`StS4`](../../ThickPoints/SkelX.lean#L30) ([proof](../../ThickPoints/JnInputs.lean#L201)) | another form: the slope exists as the limit of exponents of path lengths; the rate for the medians (3.3)–(3.5) is not formalized |
| p. 7, d = 2 and the sign of a | two colours on the square | [`StF4`](../../ThickPoints/SkelRT1.lean#L50) ([proof](../../ThickPoints/JnInputs.lean#L169)), [`StG1`](../../ThickPoints/SkelRT2.lean#L65) ([proof](../../ThickPoints/JnInputs.lean#L212)) | as stated |
| **Corollary 3.3**, p. 7 | dimension at most zero above the slope | [`StS5`](../../ThickPoints/SkelX.lean#L33) ([proof](../../ThickPoints/JnInputs.lean#L202)) | as stated |

## Section 4: A positive crossing height

| Paper | Content | Lean | Relation |
|---|---|---|---|
| **Lemma 4.1**, p. 8 | localized Gaussian directions | [`StG2`](../../ThickPoints/SkelRT2.lean#L71) ([proof](../../ThickPoints/JnInputs.lean#L213)), [`StG8`](../../ThickPoints/SkelRT2.lean#L127) ([proof](../../ThickPoints/JnInputs.lean#L227)) | another form: averages of bounded local functions are directions of the field, and a finite Gaussian vector is made from adapted directions |
| **Lemma 4.2**, p. 9 | the moving surface | [`StG5`](../../ThickPoints/SkelRT2.lean#L97) ([proof](../../ThickPoints/JnInputs.lean#L216)), [`StG6`](../../ThickPoints/SkelRT2.lean#L103) ([proof](../../ThickPoints/JnInputs.lean#L219)), [`StG6b`](../../ThickPoints/SkelRT2.lean#L113) ([proof](../../ThickPoints/JnInputs.lean#L222)), [`StG9`](../../ThickPoints/SkelRT2.lean#L138) ([proof](../../ThickPoints/JnInputs.lean#L228)) | another form: a deterministic statement for all values of the truncated coefficients |
| **Lemma 4.3**, p. 10 | uniform gain; the centered remainder | [`StG3`](../../ThickPoints/SkelRT2.lean#L84) ([proof](../../ThickPoints/JnInputs.lean#L214)), [`StG4`](../../ThickPoints/SkelRT2.lean#L91) ([proof](../../ThickPoints/JnInputs.lean#L215)), [`StG7`](../../ThickPoints/SkelRT2.lean#L118) ([proof](../../ThickPoints/JnInputs.lean#L226)) | another form: small balls of adapted sums |
| **Proposition 4.4**, p. 11 | a > 0 for d ≥ 3 | [`StG10`](../../ThickPoints/SkelRT2.lean#L154) ([proof](../../ThickPoints/JnInputs.lean#L229)), [`StG11`](../../ThickPoints/SkelRT2.lean#L160) ([proof](../../ThickPoints/JnInputs.lean#L230)), [`StG12`](../../ThickPoints/SkelRT2.lean#L166) ([proof](../../ThickPoints/JnInputs.lean#L231)) | as stated, and for every kernel |

## Sections 5 and 6: Prescribed endpoints, equality of the two slopes

These sections compare free crossings with crossings between prescribed endpoints, with a rate. The Lean proof uses instead the routes of the library on [nonpositive charge](../nonpositive-charge-metric/) for the weight e^(−ξH_n), with an error of order n/ξ, and lets ξ → ∞.

| Paper | Content | Lean | Relation |
|---|---|---|---|
| **Lemma 5.1**, p. 12 | mass estimates for finite chaos measures |  | not used in this form; the chaos of Corollary 9.2 is treated with [`StD8`](../../ThickPoints/SkelRT5.lean#L55) ([proof](../../ThickPoints/JnInputs.lean#L163)), [`StD9`](../../ThickPoints/SkelRT5.lean#L62) ([proof](../../ThickPoints/JnInputs.lean#L164)) |
| **Lemma 5.2**, p. 13 | probability of a good edge | [`StE1`](../../ThickPoints/SkelRT3.lean#L69) ([proof](../../ThickPoints/JnInputs.lean#L237)), [`StE2`](../../ThickPoints/SkelRT3.lean#L77) ([proof](../../ThickPoints/JnInputs.lean#L238)) | another form: at one outcome, an edge which is cheap at its scale stays good at all later depths |
| **Lemma 5.3**, p. 13 | simultaneous local connections | [`StE3a`](../../ThickPoints/SkelRT3.lean#L90) ([proof](../../ThickPoints/JnInputs.lean#L239)), [`StE3b`](../../ThickPoints/SkelRT3.lean#L101) ([proof](../../ThickPoints/JnInputs.lean#L240)) | another form: routes and chains almost surely for all large n |
| **Theorem 6.1**, (6.1), p. 15 | free and prescribed crossings, with a rate | [`StE4`](../../ThickPoints/SkelRT3.lean#L110) ([proof](../../ThickPoints/JnInputs.lean#L241)), [`StE5`](../../ThickPoints/SkelRT3.lean#L114) ([proof](../../ThickPoints/JnInputs.lean#L242)), [`StE6`](../../ThickPoints/SkelRT3.lean#L118) ([proof](../../ThickPoints/JnInputs.lean#L243)), [`StE6b`](../../ThickPoints/SkelRT3.lean#L123) ([proof](../../ThickPoints/JnInputs.lean#L244)) | another form: the error is o(n); the rate (6.1) is not formalized |
| **Lemmas 6.2, 6.3**, p. 15 | the constraints distributed over many boxes |  | not used |
| **Corollary 6.4**, (6.12), (6.13), p. 17 | two finite-scale bounds |  | not formalized |

## Section 7: Critical paths with arbitrary endpoints

| Paper | Content | Lean | Relation |
|---|---|---|---|
| (7.1), p. 18 | the estimates on one edge | [`StE2`](../../ThickPoints/SkelRT3.lean#L77) ([proof](../../ThickPoints/JnInputs.lean#L238)), [`StP1`](../../ThickPoints/SkelRT4.lean#L72) ([proof](../../ThickPoints/JnInputs.lean#L248)) | another form |
| **Lemma 7.1**, p. 19 | a common refinement rule | [`StP2a`](../../ThickPoints/SkelRT4.lean#L80) ([proof](../../ThickPoints/JnInputs.lean#L249)), [`StP4a`](../../ThickPoints/SkelRT4.lean#L100) ([proof](../../ThickPoints/JnInputs.lean#L252)) | another form: each point of the new curve is compared with one near point of the old one |
| (7.8), pp. 19–20 | the connections to the original endpoints | [`StP2b`](../../ThickPoints/SkelRT4.lean#L86) ([proof](../../ThickPoints/JnInputs.lean#L250)), [`StP2c`](../../ThickPoints/SkelRT4.lean#L93) ([proof](../../ThickPoints/JnInputs.lean#L251)), [`StP4b`](../../ThickPoints/SkelRT4.lean#L109) ([proof](../../ThickPoints/JnInputs.lean#L253)) | as stated |
| **Proposition 7.2**, (7.7), p. 19 | accessibility and uniform height | [`StP5`](../../ThickPoints/SkelRT4.lean#L118) ([proof](../../ThickPoints/JnInputs.lean#L254)) | as stated, from the routes package |
| (7.9), (7.10), p. 20 | the slope along the curve, with an added potential | [`StP6`](../../ThickPoints/SkelRT4.lean#L121) ([proof](../../ThickPoints/JnInputs.lean#L255)) | as stated, one curve for all β ≥ 0 |
| pp. 20–21, proof of Theorem 1.1 | topology of the thick sets, boxes, the field from the H_n | [`StP7a`](../../ThickPoints/SkelRT4.lean#L130) ([proof](../../ThickPoints/JnInputs.lean#L256)), [`StP7b`](../../ThickPoints/SkelRT4.lean#L137) ([proof](../../ThickPoints/JnInputs.lean#L257)), [`StP8`](../../ThickPoints/SkelRT4.lean#L142) ([proof](../../ThickPoints/JnInputs.lean#L258)), [`StP10`](../../ThickPoints/SkelRT4.lean#L157) ([proof](../../ThickPoints/JnInputs.lean#L260)), [`StP13`](../../ThickPoints/SkelRT4.lean#L174) ([proof](../../ThickPoints/JnInputs.lean#L262)), [`StP14`](../../ThickPoints/SkelRT4.lean#L178) ([proof](../../ThickPoints/JnInputs.lean#L263)) | as stated |
| p. 21, other kernels | the slope does not depend on the kernel | [`StP15`](../../ThickPoints/SkelRT4.lean#L181) ([proof](../../ThickPoints/JnInputs.lean#L264)) | another route: every kernel has the same exponents of path lengths |
| p. 21, planar endpoint | α_c(2) = 0 | [`StL8bPlane`](../../ThickPoints/SkelRT6.lean#L139) ([proof](../../ThickPoints/JnInputs.lean#L205)), [`StP16`](../../ThickPoints/SkelRT4.lean#L184) ([proof](../../ThickPoints/JnInputs.lean#L265)), [`StP18`](../../ThickPoints/SkelRT4.lean#L191) ([proof](../../ThickPoints/JnInputs.lean#L267)), [`StS6`](../../ThickPoints/SkelX.lean#L40) ([proof](../../ThickPoints/JnInputs.lean#L203)), [`StP17`](../../ThickPoints/SkelRT4.lean#L187) ([proof](../../ThickPoints/JnInputs.lean#L266)) | another route: the planar charge is positive for every ξ (a theorem of the planar libraries); negative levels by paths of finite length |
| **Proposition 7.3**, (7.11), p. 21 | a connected subset with a sharper uniform error |  | not formalized |

## Section 8: Geometry and dimensions

| Paper | Content | Lean | Relation |
|---|---|---|---|
| 8.1, p. 22 | simple closed curves | [`StD3`](../../ThickPoints/SkelRT5.lean#L35) ([proof](../../ThickPoints/JnInputs.lean#L159)), [`StD4`](../../ThickPoints/SkelRT5.lean#L38) ([proof](../../ThickPoints/JnInputs.lean#L160)) | as stated; that a path contains an arc is proved here |
| 8.1, pp. 22–23 | sections with rational coordinate planes, (1.4), the union of the positive levels | [`StC3`](../../ThickPoints/DbDefs.lean#L19) ([proof](../../ThickPoints/JnInputs.lean#L141)), [`StC4`](../../ThickPoints/DbDefs.lean#L24) ([proof](../../ThickPoints/JnInputs.lean#L142)), [`StSlices`](../../ThickPoints/DcDefs.lean#L23) ([proof](../../ThickPoints/JnInputs.lean#L143)), [`StD1b`](../../ThickPoints/SkelRT5.lean#L27) ([proof](../../ThickPoints/JnInputs.lean#L145)), [`StD15b`](../../ThickPoints/SkelRT5.lean#L99) ([proof](../../ThickPoints/JnInputs.lean#L277)), [`StD15`](../../ThickPoints/SkelRT5.lean#L103) ([proof](../../ThickPoints/JnInputs.lean#L278)) | as stated; the theorems of dimension theory are proved here |
| 8.1 | a connected set with two points has dimension at least one | [`StD2`](../../ThickPoints/SkelRT5.lean#L32) ([proof](../../ThickPoints/JnInputs.lean#L157)) | as stated |
| 8.2, (8.1), p. 23 | the upper bound in (1.3) | [`StD6`](../../ThickPoints/SkelRT5.lean#L47) ([proof](../../ThickPoints/JnInputs.lean#L162)), [`StD13a`](../../ThickPoints/SkelRT5.lean#L86) ([proof](../../ThickPoints/JnInputs.lean#L274)) | as stated |
| 8.2, p. 23 | the lower bound in (1.3) | [`StD5`](../../ThickPoints/SkelRT5.lean#L43) ([proof](../../ThickPoints/JnInputs.lean#L161)), [`StD9`](../../ThickPoints/SkelRT5.lean#L62) ([proof](../../ThickPoints/JnInputs.lean#L164)), [`StD11`](../../ThickPoints/SkelRT5.lean#L78) ([proof](../../ThickPoints/JnInputs.lean#L272)), [`StD12`](../../ThickPoints/SkelRT5.lean#L82) ([proof](../../ThickPoints/JnInputs.lean#L273)) | as stated: the points of slope α carry the chaos of parameter α, which has local dimension at least d − α²/2 |
| **Theorem 1.2**, p. 2 | for one outcome | [`StD14`](../../ThickPoints/SkelRT5.lean#L91) ([proof](../../ThickPoints/JnInputs.lean#L275)), [`StD17`](../../ThickPoints/SkelRT5.lean#L107) ([proof](../../ThickPoints/JnInputs.lean#L279)) | as stated |

## Section 9: Insertions and finite approximations

| Paper | Content | Lean | Relation |
|---|---|---|---|
| **Corollary 9.1**, p. 24 | upper bound; the curve for all β | [`StD18p`](../../ThickPoints/SkelRT5.lean#L119) ([proof](../../ThickPoints/JnInputs.lean#L180)), [`StD18a`](../../ThickPoints/SkelRT5.lean#L123) ([proof](../../ThickPoints/JnInputs.lean#L280)), [`StD18b`](../../ThickPoints/SkelRT5.lean#L130) ([proof](../../ThickPoints/JnInputs.lean#L281)), [`StD18`](../../ThickPoints/SkelRT5.lean#L136) ([proof](../../ThickPoints/JnInputs.lean#L282)), [`StD18c`](../../ThickPoints/SkelRT5.lean#L144) ([proof](../../ThickPoints/JnInputs.lean#L283)) | as stated |
| **Corollary 9.2**, p. 24 | slope of typical points; every version of the chaos | [`StD11`](../../ThickPoints/SkelRT5.lean#L78) ([proof](../../ThickPoints/JnInputs.lean#L272)), [`StD19a`](../../ThickPoints/SkelRT5.lean#L151) ([proof](../../ThickPoints/JnInputs.lean#L284)), [`StD19`](../../ThickPoints/SkelRT5.lean#L155) ([proof](../../ThickPoints/JnInputs.lean#L285)) | as stated |
| **Proposition 9.3**, p. 25 | a procedure which computes α_c(d) to a given accuracy |  | not formalized |

## Section 10: Relation to first passage percolation

| Paper | Content | Lean | Relation |
|---|---|---|---|
| **Theorem 10.1**(i), p. 27 | set-to-set distances | [`StL1`](../../ThickPoints/SkelRT6.lean#L44) ([proof](../../ThickPoints/JnInputs.lean#L184)), [`StL6`](../../ThickPoints/SkelRT6.lean#L102) ([proof](../../ThickPoints/JnInputs.lean#L193)), [`StL8a`](../../ThickPoints/SkelRT6.lean#L128) ([proof](../../ThickPoints/JnInputs.lean#L197)), [`StL8d`](../../ThickPoints/SkelRT6.lean#L149) ([proof](../../ThickPoints/JnInputs.lean#L207)) | as stated; the exponents come from the released libraries for smooth kernels, and a change of the kernel gives every other one |
| (10.1), pp. 27–28 | heights and lengths | [`StL7a`](../../ThickPoints/SkelRT6.lean#L111) ([proof](../../ThickPoints/JnInputs.lean#L194)), [`StL7b`](../../ThickPoints/SkelRT6.lean#L116) ([proof](../../ThickPoints/JnInputs.lean#L195)), [`StL8b`](../../ThickPoints/SkelRT6.lean#L135) ([proof](../../ThickPoints/JnInputs.lean#L204)) | as stated |
| **Theorem 10.1**(ii), charge ≤ 0, pp. 28–29 | inserted endpoints | [`StL2a`](../../ThickPoints/SkelRT6.lean#L51) ([proof](../../ThickPoints/JnInputs.lean#L185)), [`StL2`](../../ThickPoints/SkelRT6.lean#L55) ([proof](../../ThickPoints/JnInputs.lean#L186)) | another form |
| **Theorem 10.1**(ii), charge > 0, pp. 28–29 | the edges at an endpoint, all depths | [`StL3a`](../../ThickPoints/SkelRT6.lean#L61) ([proof](../../ThickPoints/JnInputs.lean#L187)), [`StL3b`](../../ThickPoints/SkelRT6.lean#L70) ([proof](../../ThickPoints/JnInputs.lean#L188)), [`StL3`](../../ThickPoints/SkelRT6.lean#L75) ([proof](../../ThickPoints/JnInputs.lean#L189)) | another form |
| (10.2), pp. 28–29 | all real β at once | [`StL4`](../../ThickPoints/SkelRT6.lean#L89) ([proof](../../ThickPoints/JnInputs.lean#L190)), [`StL5a`](../../ThickPoints/SkelRT6.lean#L81) ([proof](../../ThickPoints/JnInputs.lean#L191)), [`StL5b`](../../ThickPoints/SkelRT6.lean#L95) ([proof](../../ThickPoints/JnInputs.lean#L192)), [`StL8c`](../../ThickPoints/SkelRT6.lean#L142) ([proof](../../ThickPoints/JnInputs.lean#L206)), [`StL8e`](../../ThickPoints/SkelRT6.lean#L153) ([proof](../../ThickPoints/JnInputs.lean#L208)) | as stated |
| p. 27, rectifiable paths | the distances are those of the libraries | [`StL9`](../../ThickPoints/SkelRT6.lean#L121) ([proof](../../ThickPoints/JnInputs.lean#L196)) | as stated |

## Section 11: Higher-dimensional subsets at positive levels

| Paper | Content | Lean | Relation |
|---|---|---|---|
| 11.1, p. 30 | a kernel with derivative bounds uniform in the dimension | [`StH1`](../../ThickPoints/SkelRT7.lean#L80) ([proof](../../ThickPoints/JnInputs.lean#L290)), [`StH2`](../../ThickPoints/SkelRT7.lean#L85) ([proof](../../ThickPoints/JnInputs.lean#L291)) | another form: a smooth kernel on the unit ball in place of the Gaussian kernel |
| **Lemma 11.2**, p. 31 | the derivative of a band | [`StH3`](../../ThickPoints/SkelRT7.lean#L96) ([proof](../../ThickPoints/JnInputs.lean#L292)), [`StH4`](../../ThickPoints/SkelRT7.lean#L103) ([proof](../../ThickPoints/JnInputs.lean#L293)) | replaced: exponential moments of the norm of the gradient at one point |
| 11.2, (11.1), pp. 31–32 | moving the graph at every scale | [`StH5`](../../ThickPoints/SkelRT7.lean#L107) ([proof](../../ThickPoints/JnInputs.lean#L294)), [`StH6`](../../ThickPoints/SkelRT7.lean#L115) ([proof](../../ThickPoints/JnInputs.lean#L295)), [`StH7`](../../ThickPoints/SkelRT7.lean#L121) ([proof](../../ThickPoints/JnInputs.lean#L296)), [`StH8`](../../ThickPoints/SkelRT7.lean#L127) ([proof](../../ThickPoints/JnInputs.lean#L297)), [`StH9`](../../ThickPoints/SkelRT7.lean#L132) ([proof](../../ThickPoints/JnInputs.lean#L298)) | another form: a walk in independent stationary environments |
| p. 32 | from the bands to the field | [`StH10`](../../ThickPoints/SkelRT7.lean#L140) ([proof](../../ThickPoints/JnInputs.lean#L299)), [`StH11a`](../../ThickPoints/SkelRT7.lean#L146) ([proof](../../ThickPoints/JnInputs.lean#L300)), [`StH11`](../../ThickPoints/SkelRT7.lean#L152) ([proof](../../ThickPoints/JnInputs.lean#L301)) | as stated |
| **Theorem 11.1**, p. 30 | graphs, dimension, order √d | [`StH12`](../../ThickPoints/SkelRT7.lean#L158) ([proof](../../ThickPoints/JnInputs.lean#L302)), [`StH13`](../../ThickPoints/SkelRT7.lean#L164) ([proof](../../ThickPoints/JnInputs.lean#L303)), [`StH14`](../../ThickPoints/SkelRT7.lean#L169) ([proof](../../ThickPoints/JnInputs.lean#L304)) | as stated |

## Sections 12 to 14: Strict comparison

The plan is that of the paper: a hypersurface moves with the field, its metric is corrected so that the field on it keeps the law of the field in one dimension less, and the motion gives a gain of order n. The Lean proof moves the hypersurface by diffeomorphisms of the whole space.

| Paper | Content | Lean | Relation |
|---|---|---|---|
| **Lemma 12.2**, (12.2)–(12.6), p. 33 | a finite correction of the metric | [`StM1`](../../ThickPoints/SkelRT8.lean#L164) ([proof](../../ThickPoints/JnInputs.lean#L308)), [`StM8`](../../ThickPoints/SkelRT8.lean#L205) ([proof](../../ThickPoints/JnInputs.lean#L315)) | another form: a corrugation in two scales, with bounds for the derivatives of all orders |
| **Lemma 12.3**, (12.7)–(12.12), p. 35 | iteration over a group of scales | [`StM7`](../../ThickPoints/SkelRT8.lean#L217) ([proof](../../ThickPoints/JnInputs.lean#L314)), [`StM9`](../../ThickPoints/SkelRT8.lean#L225) ([proof](../../ThickPoints/JnInputs.lean#L316)) | another form |
| (12.13), p. 35 | the expansion of the evaluation vector | [`StM13w`](../../ThickPoints/QkDefs.lean#L26) ([proof](../../ThickPoints/JnInputs.lean#L321)) | another form: the part which is not odd is at most Cη^(3/2), in place of η² |
| 13.1, (13.1), (13.2), p. 36 | the kernel and the directions | [`StM3`](../../ThickPoints/SkelRT8.lean#L178) ([proof](../../ThickPoints/JnInputs.lean#L310)), [`StM11`](../../ThickPoints/SkelRT8.lean#L243) ([proof](../../ThickPoints/JnInputs.lean#L318)) | another form: the kernel c(1 − \|x\|²)⁶ on the unit ball |
| **Lemma 13.1**, p. 37 | the terminal surface seen from an earlier block | [`StM10`](../../ThickPoints/SkelRT8.lean#L232) ([proof](../../ThickPoints/JnInputs.lean#L317)) | another form |
| **Lemma 13.2**, p. 37 | mean gain in all blocks | [`StM5`](../../ThickPoints/SkelRT8.lean#L192) ([proof](../../ThickPoints/JnInputs.lean#L312)), [`StM6`](../../ThickPoints/SkelRT8.lean#L199) ([proof](../../ThickPoints/JnInputs.lean#L313)), [`StM17`](../../ThickPoints/SkelRT8.lean#L285) ([proof](../../ThickPoints/JnInputs.lean#L324)) | another form |
| **Lemmas 14.1, 14.2**, pp. 38–39 | two families of vectors; norm and operator bounds | [`StM14`](../../ThickPoints/SkelRT8.lean#L251) ([proof](../../ThickPoints/JnInputs.lean#L320)) | another form |
| **Lemma 14.3**, p. 39 | coupling one block: an orthogonal change of the white noise | [`StM2`](../../ThickPoints/SkelRT8.lean#L171) ([proof](../../ThickPoints/JnInputs.lean#L309)), [`StM4`](../../ThickPoints/SkelRT8.lean#L184) ([proof](../../ThickPoints/JnInputs.lean#L311)), [`StM12`](../../ThickPoints/SkelRT8.lean#L211) ([proof](../../ThickPoints/JnInputs.lean#L319)), [`StM15`](../../ThickPoints/SkelRT8.lean#L257) ([proof](../../ThickPoints/JnInputs.lean#L322)) | another form |
| 14.3, (14.7), (14.8), p. 40 | matching the scales | [`StM16`](../../ThickPoints/SkelRT8.lean#L267) ([proof](../../ThickPoints/JnInputs.lean#L323)), [`StM17`](../../ThickPoints/SkelRT8.lean#L285) ([proof](../../ThickPoints/JnInputs.lean#L324)), [`StM18`](../../ThickPoints/SkelRT8.lean#L299) ([proof](../../ThickPoints/JnInputs.lean#L325)) | as stated, in the form which the Lean proof uses |
| p. 40 | the trace on a hyperplane has the slope α_c(d−1) | [`StM19`](../../ThickPoints/SkelRT8.lean#L302) ([proof](../../ThickPoints/JnInputs.lean#L326)) | as stated |
| **Theorem 12.1**, p. 32 | (12.1) | [`StM20`](../../ThickPoints/SkelRT8.lean#L305) ([proof](../../ThickPoints/JnInputs.lean#L327)) | as stated |

## Imprecise places of the paper

No main statement had to be changed. The formalization states the following points more precisely than the text:

| Page | Point |
|---|---|
| 4, (2.5) | the bound O(√n) is for n ≥ 1; at n = 0 the right side is zero |
| 19–20, Lemma 7.1 and (7.7) | the comparison has to be pointwise along the curves |
| 23, (1.4) | Corollary 3.3 is applied to the law of the trace on the plane, and the planar endpoint is needed for the maximum |
| 27, Theorem 10.1 | the range d ≥ 3 |
| 32 | "for all large n" is uniform over the starting points of the graph |
