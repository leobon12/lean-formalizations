# The numbered results of the paper and their Lean counterparts

"The paper" is *Critical exponential metrics in higher dimensions: Euclidean topology and the subcritical limit*, 26 October 2026, 28 pages. Theorems A and B are formalized in full.
The last column says how a Lean statement is related to the text: "as stated", "another form" (a Lean theorem with the same role; the difference is named), or "replaced": the proof here goes another way, the
result of the paper is not formalized, and it is neither confirmed nor refuted.

Names without a namespace are in `SubcriticalLimit` or one of its sub-namespaces. The exact statement of an intermediate result is in some cases a definition `St… : Prop` in [`SkelT1.lean`](../../SubcriticalLimit/SkelT1.lean) or
[`SkelT2.lean`](../../SubcriticalLimit/SkelT2.lean); the theorem named next to it proves it. The [files](../../SubcriticalLimit/Proofs) in `Proofs` put them together, so that no hypothesis is left in the two theorems.

## Main results

| Paper | Content | Lean | Relation |
|---|---|---|---|
| **Theorem A**, (1.2), p. 2 | the critical metric is finite, induces the Euclidean topology and has a logarithmic modulus; no singular points | [`Proofs.critical_topology`](../../SubcriticalLimit/Proofs/CriticalTopology.lean#L21) | **in full**, for every normalization |
| **Theorem B**, (1.3), (1.4), p. 2 | locally uniform convergence of D^ζ_h as ζ ↑ c, with a common modulus | [`Proofs.subcritical_limit`](../../SubcriticalLimit/Proofs/SubcriticalLimit.lean#L18) | **in full**, with continuity on all of (0, c) |
| (1.1), p. 1 | the metric with median one exists and is unique | [`exists_isMedianMetric`](../../SubcriticalLimit/StatementCheckMetric.lean#L144), [`isMedianMetric_unique`](../../SubcriticalLimit/StatementCheckMetric.lean#L95) | as stated |
| p. 1 | Q_d(c) = √(2d) | [`Q_zetaC`](../../SubcriticalLimit/StatementCheckQ.lean#L41) | as stated |
| p. 2 | the modification is unique up to one null set | [`modification_unique`](../../SubcriticalLimit/StatementCheckUse.lean#L50) | consequence |
| (1.5), p. 3 | normalization by the mean of the logarithm | | not used and not stated |

## Section 2: The field and its height

| Paper | Content | Lean | Relation |
|---|---|---|---|
| (2.1)–(2.4), p. 4 | decomposition of the field into scales | [`Ht`](../../SubcriticalLimit/MxDef.lean#L44), [`Setup`](../../NonposCharge/Defs/Field.lean#L41) | definitions; scales as in the paper |
| **Lemma 2.1**, p. 4 | oscillation near z, given the height at z | [`osc_given_statement`](../../SubcriticalLimit/MxMain.lean#L149), [`osc_cond_statement`](../../SubcriticalLimit/MxMain.lean#L168), [`osc_cont_statement`](../../SubcriticalLimit/MxMain.lean#L189) | as stated for countably many times, and for all real times for a version of the field which is continuous in the time |
| **Lemma 2.2**, (2.5), p. 5 | logarithmic lower bound for the height on a grid; bound for \|H_n\| | [`height`](../../SubcriticalLimit/MxHeight.lean#L152), [`height_abs`](../../SubcriticalLimit/MxHeight.lean#L170) | as stated; the ballot estimate is proved ([`line_ballot`](../../SubcriticalLimit/MxBallot.lean#L201)) |

## Section 3: From the field to distances

| Paper | Content | Lean | Relation |
|---|---|---|---|
| **Lemma 3.1**, p. 5 | the critical metric is finite on boundaries of cubes, with finite diameter | | **replaced** by good edges of a lattice: [`A01.main`](../../SubcriticalLimit/A01Main.lean#L220) (scaling), [`A02.locality`](../../SubcriticalLimit/A02Main.lean#L199) (range of dependence) |
| **Proposition 3.2**, (3.2)–(3.4), p. 6 | tail of the cost of a separating surface and of a crossing | | **replaced** by clusters of good edges: [`A03.main`](../../SubcriticalLimit/A03Main.lean#L211) (holes), [`A05.meet`](../../SubcriticalLimit/A05Skel.lean#L78) (clusters meet), [`A06.main`](../../SubcriticalLimit/A06Main.lean#L226) (chains), [`A09.main`](../../SubcriticalLimit/A09Main.lean#L50) (exponential moments of every order) |
| (3.5), p. 7 | cost of a separator and a crossing in terms of the height | [`A07.ae_edge_height`](../../SubcriticalLimit/A07Main.lean#L101), [`A08.main`](../../SubcriticalLimit/A08Main.lean#L103) | another form: for good edges and chains of them |
| **Lemma 3.3**, (3.6), (3.7), pp. 7–8 | the height is at least logarithmic; oscillation and random costs are small compared with it | [`A11.osc_height`](../../SubcriticalLimit/A11Main.lean#L43), [`A11.height_all`](../../SubcriticalLimit/A11Main.lean#L30), [`A10.main`](../../SubcriticalLimit/A10Main.lean#L130) | (2.5), (3.6), (3.7) as stated; the bound for the random costs is for the quantity which replaces them here, with a small multiple of V_n in place of V_n^p |

## Section 4: Theorem A

| Paper | Content | Lean | Relation |
|---|---|---|---|
| **Lemma 4.1**, p. 8 | visits of a bridge near a logarithmic barrier | [`bridge_visits`](../../SubcriticalLimit/BrBridge.lean#L88) | as stated, at integer times |
| **Proposition 4.2**, p. 8 | the height is of order log N at only polylogarithmically many scales, at all points | [`visits_polylog`](../../SubcriticalLimit/BrProp.lean#L111) | as stated |
| **Corollary 4.3**, (4.1), p. 9 | Σ_(n ≥ m) e^(−ηV_n) ≤ C m^(−θ) | [`tail_sum_uniform'`](../../SubcriticalLimit/BrProp.lean#L155), [`A11.tail_sum`](../../SubcriticalLimit/A11Main.lean#L88) | as stated |
| Proof of Theorem A, p. 9 | joining the scales; the end points | [`A13.chain_end`](../../SubcriticalLimit/A13Chain.lean#L79), [`A15.main`](../../SubcriticalLimit/A15Skel.lean#L31), [`A16.main`](../../SubcriticalLimit/A16Main.lean#L142) | another form: for a countable family of parameters at once, with constants which do not depend on the family |
| Proof of Theorem A, p. 9 | finiteness and topology | [`A17.ae_finite_and_topology`](../../SubcriticalLimit/A17Topology.lean#L122) | as stated |

## Sections 5 to 9: Theorem B

| Paper | Content | Lean | Relation |
|---|---|---|---|
| before Proposition 5.1, p. 10 | finite metric with the Euclidean topology at each fixed parameter | [`fixed_parameter`](../../SubcriticalLimit/StatementCheckUse.lean#L113) | as stated, for 0 < ζ ≤ c |
| **Proposition 5.1**, p. 10; **Proposition 5.2**, (5.12), p. 13 | moment and tail bounds, uniform in the parameter near c; convergence in probability | | **replaced** |
| **Lemma 6.1**, p. 15; **Lemma 6.2**, p. 17; **Proposition 6.3**, p. 18 | regularity along geodesics; comparison of two parameters | | **replaced** |
| **Proposition 7.1**, p. 19 | comparison of two parameters below c, with explicit constants | | **replaced** |
| **Proposition 8.2**, p. 24 | almost sure convergence at c on fixed surfaces | [`stB00`](../../SubcriticalLimit/Bridge.lean#L48), [`B01.main`](../../SubcriticalLimit/B01Main.lean#L81) | **replaced**: the continuity theorem of [`ChargeContinuity`](../charge-parameter-continuity/) gives convergence of the closed epigraphs, which is weaker than locally uniform convergence |
| **Lemma 8.1**, p. 23 | a modification below c which is continuous in ζ | [`exists_modification_Ioo`](../../SubcriticalLimit/Cn1Mod.lean#L67) | another form: on all of (0, c); that the metrics are proper and geodesic is not included |
| **Lemma 9.1**, p. 25 | boundaries of cubes have bounded diameters, uniformly in ζ near c | [`B02.main`](../../SubcriticalLimit/B02Main.lean#L132), [`B03.main`](../../SubcriticalLimit/B03Main.lean#L169) | **replaced**: the middle of an edge, then absorption of the end parts |
| (9.2), p. 26 | common modulus near c | [`B04.main`](../../SubcriticalLimit/B04Main.lean#L67) | another form: for the rational parameters in an interval [c − a, c) |
| end of Section 9 | convergence and a common modulus give locally uniform convergence | [`epigraph_modulus_uniform_scaled`](../../SubcriticalLimit/B05Epigraph.lean#L88) | another form: from convergence of epigraphs |
| (1.3), (1.4) for all real ζ | from rational to real parameters | [`join_B07`](../../SubcriticalLimit/SkelJoinB07.lean#L34) | as stated |

## Section 10: The normalization

| Paper | Content | Lean | Relation |
|---|---|---|---|
| **Lemma 10.1**, p. 27 | D^ζ_h(0, e₁) has full support, so its median is unique | [`N2`](../../SubcriticalLimit/Cn2Full.lean#L61), [`median_unique`](../../SubcriticalLimit/Cn2Median.lean#L48) | as stated, for 0 < ζ ≤ c |
| p. 27 | the medians converge as ζ ↑ c | [`lowerMed_tendsto_of_ae`](../../SubcriticalLimit/Cn2Median.lean#L92), [`join_B06`](../../SubcriticalLimit/SkelJoinB06.lean#L62) | as stated, first along the rational parameters |
