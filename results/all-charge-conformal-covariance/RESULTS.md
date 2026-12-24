# The numbered results of the paper and their Lean counterparts

"The paper" is *Conformal covariance of exponential metrics at every set-to-set charge*, 11 December 2026, 14 pages. Theorem 1.1 is
formalized as stated, without its hypotheses on the construction. In d ≥ 3 its proof follows another route in most steps, so several
intermediate results of the paper have **no** Lean statement of the same form. The table says which: "as stated", "another form"
(a Lean theorem with the same role), or "replaced" (the route does not need the result; it is neither proved nor refuted here).

Names without a namespace are in `AllChargeCovariance` or one of its sub-namespaces.

## Section 1: Statement

| Paper | Content | Lean | Relation |
|---|---|---|---|
| (1), p. 1 | the whole-space field modulo constants | [`IsWholeSpaceField`](../../AllChargeCovariance/StatementField.lean#L54) | definition |
| (2), p. 1 | Weyl law | [`IsStrongExpMetric.weyl`](../../NonposCharge/Defs/Axioms.lean#L102) | part of the definition of the metric; it holds for the constructed metric, [`exists_isStrongMetric`](../../AllChargeCovariance/StatementCheckMetric.lean#L133) |
| (3), p. 1 | similarity law | [`IsStrongExpMetric.covariance`](../../NonposCharge/Defs/Axioms.lean#L102) | part of the definition of the metric, as above |
| p. 1 | covariance under orthogonal maps, with reflections | [`orthogonal_covariance`](../../AllChargeCovariance/RotFinal.lean#L90), [`similarity_covariance`](../../AllChargeCovariance/RotFinal.lean#L95) (d ≥ 3); [`ae_conj_covariance`](../../AllChargeCovariance/PlaneConjStrong.lean#L107) (d = 2, conjugation) | as stated; proved from the uniqueness of the metric instead of radial approximations |
| p. 1 | locally admissible fields; their domain metrics | [`IsLocallyAdmissible`](../../AllChargeCovariance/StatementField.lean#L82), [`IsDomainMetric`](../../AllChargeCovariance/StatementField.lean#L102) | definitions |
| **Theorem 1.1**, (4) and (5), p. 2 | conformal coordinate change, at every charge | [`Proofs.coordinate_change`](../../AllChargeCovariance/ProofFinal.lean#L22) (d ≥ 3), [`Proofs.coordinate_change_plane`](../../AllChargeCovariance/ProofFinal.lean#L30) (d = 2); clauses `eq4`, `eq5` | **in full, with no conditional hypothesis** |
| p. 2 | "a prescribed countable family can be intersected" | clause `countable` | as stated, for maps and fields; ψ, D and q are fixed |
| p. 2 | for d ≥ 3 conformal maps are restrictions of Möbius maps | [`liouville_theorem`](../../AllChargeCovariance/MoebiusFinal.lean#L48) | proved, for C⁴ maps on connected open sets |
| (6), p. 2 | inversion | clause `eq6` of the two theorems | as stated, also for d = 2 |
| p. 2 | Q_d(ψ) = 0 would contradict (3) | | a remark; not stated |

## Section 2: Inputs

The paper assumes these. In Lean nothing is assumed.

| Paper | Content | Lean | Relation |
|---|---|---|---|
| p. 2 | local assignment, Borel restriction rules | [`ae_internal_eq`](../../AllChargeCovariance/StatementCheckInternal.lean#L85), [`exists_functional_all`](../../AllChargeCovariance/PlaneFunctional.lean#L46) | another form: one Borel function for countably many laws |
| (7), p. 2 | \|x − y\| ≤ C D(x, y)^α | [`inverseTail`](../../AllChargeCovariance/CerTail.lean#L224), [`IsLocallyRegular`](../../NonposCharge/Defs/S09.lean#L111) | another form: a tail bound for small distances, and local regularity |
| (8), p. 3 | annular connectors with positive density | [`targetE`](../../AllChargeCovariance/CerFinal.lean#L26) ([`CertifiedWindows`](../../AllChargeCovariance/CerDefs.lean#L43)) | another form: at most scales around every point the label is certified, for every sign of q |
| (9), p. 3 | occupation bound for geodesics | | replaced |
| (10), p. 3 | excess of connections at every level | [`targetE`](../../AllChargeCovariance/CerFinal.lean#L26) | another form: part of the certificate |
| (11), p. 3 | the unit r^(ψq) e^(ψ h_r(z)) by smooth averages | [`coarseAverage`](../../AllChargeCovariance/CoaVec.lean#L162), [`coarseOsc`](../../AllChargeCovariance/CoaVec.lean#L189) | another form: comparison of smooth averages with the white-noise field |
| (12), p. 3 | span cap | | replaced |
| (13), p. 4 | annular Gaussian estimate | [`label_density`](../../NonposCharge/Proofs/S09Den.lean#L86) | another form: independence of white noise in disjoint space-time blocks |

## Sections 3 and 4: Domain metrics, compact constraints, Gaussian coordinates

| Paper | Content | Lean | Relation |
|---|---|---|---|
| Section 3, p. 4 | the domain metric exists, is local and does not depend on the cover | [`exists_domainMetric_of_nice`](../../AllChargeCovariance/PlaneExists.lean#L73); clauses `exists_domainMetric`, `unique` | as stated; the Borel function may depend on the law of the field |
| Section 3, pp. 4–5 | locally admissible fields are preserved by conformal maps | [`Adm.admissible`](../../AllChargeCovariance/AdmFinal.lean#L80) (d ≥ 3), [`transportAdmissible_plane`](../../AllChargeCovariance/PlaneFinal.lean#L84) (d = 2); clause `admissible` | as stated |
| Lemma 3.1, p. 5 | compact constrained metrics are lower semicontinuous and Borel | [`lsc_intDist`](../../AllChargeCovariance/PlaneCompact.lean#L118), [`exists_functional_all`](../../AllChargeCovariance/PlaneFunctional.lean#L46) | lower semicontinuity as stated; measurability through one Borel function |
| Lemma 4.1, p. 5 | convergence in probability passes through a Borel map | [`Clo.transfer`](../../AllChargeCovariance/CloTr.lean#L74) | another form: real sequences of equal law; no total variation |
| Lemma 4.2, p. 5 | Möbius identity; the field modulo constants has the same law | [`moebius_identity`](../../AllChargeCovariance/MoebiusFinal.lean#L58), [`logCov_push`](../../AllChargeCovariance/AdmCov.lean#L87), [`map_nrm_eq`](../../AllChargeCovariance/AdmLaw.lean#L89) | as stated, on connected open sets |
| Lemma 4.2, p. 5 | convergence of the pullbacks for maps tending to the identity | [`push_L2`](../../AllChargeCovariance/CloPush.lean#L139), [`push_prob`](../../AllChargeCovariance/CloPush.lean#L165) | as stated, in L² and in probability, for each test function |

## Sections 5 to 9: The comparison

| Paper | Content | Lean | Relation |
|---|---|---|---|
| Prop. 5.1, (14), pp. 6–8 | the two metrics are comparable, with a constant that is uniform over charts | [`Ske.exists_le`](../../AllChargeCovariance/SkeOpt.lean#L49) | another form: one inequality, D̄ ≤ c · M, for all charts near an isometry; the other one is this inequality for the inverse map |
| (15), p. 6 | the units of the two metrics match | [`zoom_isPullMet`](../../AllChargeCovariance/CoaZoom.lean#L42), [`chart_bounds`](../../AllChargeCovariance/ChaFinal.lean#L80) | another form |
| (16), p. 7 | maxima of relative residuals | [`labelTail`](../../AllChargeCovariance/CoaLower.lean#L231) | another form: a tail bound at one label |
| (17), p. 7 | attaching arms of the other metric | [`lowerWindows`](../../AllChargeCovariance/LowFinal.lean#L85) | replaced: only lower bounds for the pulled-back metric are proved |
| Lemma 6.1, (18), pp. 8–9; Remark 6.2 | sewing at prescribed endpoints | [`Den.not_far`](../../AllChargeCovariance/DenSide.lean#L152) | replaced by a one-sided argument for sequences of metrics |
| Prop. 7.1, pp. 9–10 | no bounded discrepancy near a similarity | [`Den.far_rare'`](../../AllChargeCovariance/DenRare.lean#L70) | another form: a deep label is far with small probability |
| (19), p. 10 | the same, uniformly over centres and scales | [`Den.gridRare`](../../AllChargeCovariance/DenFinal.lean#L138), [`Few.fewFar`](../../AllChargeCovariance/FewFinal.lean#L120) | another form: at most half of the labels are far, at every point |
| Prop. 8.1, (20), (21), pp. 10–12 | the comparison constant is one | [`Ske.improve`](../../AllChargeCovariance/SkeOpt.lean#L70), [`Ske.le_one`](../../AllChargeCovariance/SkeOpt.lean#L123) | another form, for D̄ ≤ M; with [`Ske.localBound_of`](../../AllChargeCovariance/SkeFinal.lean#L194) for all conformal maps |
| Section 9, p. 12 | extension to continuous corrections and to all locally admissible fields; the inverse map | [`Glu.coordinate_change_of_localBound`](../../AllChargeCovariance/GluSpace.lean#L79), [`confPush_symm_confPush`](../../AllChargeCovariance/StatementCheckMap.lean#L118) | as stated |
| Section 9, p. 12 | components, completions, the point at infinity | | not stated in Lean |

## Appendix A

| Paper | Content | Lean | Relation |
|---|---|---|---|
| Lemma A.1, p. 13 | planar Gaussian continuity in total variation | | replaced. d ≥ 3 does not need it. The case d = 2 is deduced from [`conformal_covariance_all_xi`](../../SupercriticalConformalCovariance/Root/AllXi.lean#L98) of the [release on the supercritical metric](../supercritical-conformal-covariance/) |
