# The numbered results of the written proof, with their Lean names

The comments in `NonposCharge/` refer to a written proof ("the text") which the formalization follows. It is not part of this
release; its numbering is not that of the paper. This table lists its numbered results, so that a reference such as "Lemma 11.7"
or `lem:restore` in a comment can be looked up: each link leads to the Lean theorem or definition, whose doc-comment and
statement are the content. Theorems without a longer name are in the namespaces `NonposCharge.Proofs` and `NonposCharge`.

"[P, ...]" is the paper on the case Q > 0 of this repository's [positive-Q release](../positive-q-metric/); its Lean theorems are
used as they stand. The steps of long proofs have no number; they are in the files with the same prefix as the result.

## Section 1: The main theorem

| Number | Label | Content | Lean |
|---|---|---|---|
| Theorem 1.10 | `thm:main` | Main theorem | [`main_theorem`](../../NonposCharge/Proofs/S16Mai.lean#L74) |

## Section 2: Inputs and first lemmas

| Number | Label | Content | Lean |
|---|---|---|---|
| Theorem 2.1 | `inp:field` | [P, Lemma 2.1] (from the libraries) | [`PositiveQMetric.S01.exists_sourceField`](../../PositiveQMetric/S01/SourceField.lean#L166), [`PositiveQMetric.S01.sv01_7_largeScaleCorrection`](../../PositiveQMetric/S01/SourceField.lean#L123), [`PositiveQMetric.S01.sv01_9_spherePinning`](../../PositiveQMetric/S01/SourceField.lean#L209), [`PositiveQMetric.S01.sv01_11_correction_gaussianTail`](../../PositiveQMetric/S01/SourceField.lean#L281), [`PositiveQMetric.exists_smooth_coarseVersion`](../../PositiveQMetric/Field/CoarseSmooth.lean#L205), [`PositiveQMetric.wholeSpace_covariance`](../../PositiveQMetric/Field/WholeSpace.lean#L52), [`PositiveQMetric.wholeSpace_pinning`](../../PositiveQMetric/Field/WholeSpace.lean#L63), [`PositiveQMetric.wholeSpace_scaling`](../../PositiveQMetric/Field/WholeSpace.lean#L73), [`PositiveQMetric.wholeSpace_largeSphere_variance`](../../PositiveQMetric/Field/WholeSpace.lean#L102) |
| Theorem 2.2 | `inp:CM` | Cameron–Martin theorem for white noise | [`whiteNoise_cameronMartin`](../../NonposCharge/Proofs/S02CM.lean#L22) |
| Theorem 2.3 | `inp:conc` | [P, Lemma 2.4] (from the libraries) | [`PositiveQMetric.Lit.whiteNoise_concentration`](../../PositiveQMetric/Lit/LSIWhiteNoiseTail.lean#L14) |
| Theorem 2.4 | `inp:gausshoelder` | Gaussian Hölder inequality (from the libraries) | [`HigherDimLQGMetric.Gauss.gaussianHolder_geom_general`](../../HigherDimLQGMetric/Gauss/GaussianHolderApprox.lean#L342) |
| Theorem 2.5 | `inp:local` | [P, Lemma 2.5] (from the libraries) | [`PositiveQMetric.sharp_field_exp_sup_abs`](../../PositiveQMetric/Prelim/E21SharpMoment.lean#L19), [`PositiveQMetric.sharp_field_enlarged_exp_sup`](../../PositiveQMetric/Prelim/E21LocalMomentAll.lean#L16), [`PositiveQMetric.sharp_field_polynomial_oscillation_tail`](../../PositiveQMetric/Prelim/E21PolynomialOscillation.lean#L19) |
| Theorem 2.6 | `inp:density` | [P, Lemma 2.9], density of good annuli (from the libraries) | [`PositiveQMetric.e24_annular_density_prescribed`](../../PositiveQMetric/Prelim/E24PrescribedLemma.lean#L47) |
| Theorem 2.7 | `inp:cluster` | [P, Lemma 3.1] (from the libraries) | [`PositiveQMetric.finite_range_cluster_tail`](../../PositiveQMetric/S03/ClusterTail.lean#L227) |
| Lemma 2.8 | `lem:clusterk` | Clusters for distance at most k | [`cluster_tail_of_dist_le`](../../NonposCharge/Proofs/S11ProfCluster.lean#L100) |
| Theorem 2.9 | `inp:routing` | [P, Lemma 3.2], routing (from the libraries) | [`PositiveQMetric.unique_infinite_good_component`](../../PositiveQMetric/S03/Routing.lean#L25), [`PositiveQMetric.infinite_good_component_dense`](../../PositiveQMetric/S03/Routing.lean#L36), [`PositiveQMetric.good_route_box_real`](../../PositiveQMetric/S03/RoutingBounds.lean#L58), [`PositiveQMetric.good_route_near_real`](../../PositiveQMetric/S03/RoutingBounds.lean#L107) |
| Theorem 2.10 | `inp:erase` | [P, Lemma 4.3], erasing bad clusters (from the libraries) | [`PositiveQMetric.S04.B2.erase_bad_clusters_relative_lfpp`](../../PositiveQMetric/S04/B2_Erasure.lean#L534) |
| Theorem 2.11 | `inp:exponent` | [P, Proposition 4.4] (from the libraries) | [`PositiveQMetric.existsUnique_annularQ`](../../PositiveQMetric/S04/AnnularExponent.lean#L168) |
| Theorem 2.12 | `inp:appA` | [P, Appendix A] (from the libraries) | [`PositiveQMetric.Appendix.lemmaA8_borel_projection`](../../PositiveQMetric/Appendix/A78.lean#L116), [`PositiveQMetric.Appendix.lemmaA8_borel_selection`](../../PositiveQMetric/Appendix/A78.lean#L165), [`PositiveQMetric.Appendix.lemmaA8_selection_borel_version`](../../PositiveQMetric/Appendix/A78.lean#L187), [`PositiveQMetric.Appendix.lemmaA5_conditionalDistribution`](../../PositiveQMetric/Appendix/A56.lean#L28), [`PositiveQMetric.Appendix.lemmaA5_sampleKernel`](../../PositiveQMetric/Appendix/A56.lean#L82), [`PositiveQMetric.Appendix.lemmaA5_sampleKernel_independentUniform`](../../PositiveQMetric/Appendix/A56.lean#L92), [`PositiveQMetric.Appendix.lemmaA5_independentPairs`](../../PositiveQMetric/Appendix/A56.lean#L140), [`PositiveQMetric.Appendix.lemmaA6_coupledSubsequence`](../../PositiveQMetric/Appendix/A56.lean#L239), [`PositiveQMetric.Appendix.lemmaA6_coupledSubsequence_pi`](../../PositiveQMetric/Appendix/A56.lean#L259), [`PositiveQMetric.Appendix.lemmaA7_graph_limit`](../../PositiveQMetric/Appendix/A78.lean#L52), [`PositiveQMetric.Appendix.curveLength_eq_rational`](../../PositiveQMetric/Appendix/A9Partitions.lean#L216), [`PositiveQMetric.Appendix.curveLength_le_liminf_of_epigraph`](../../PositiveQMetric/Appendix/A9Limits.lean#L80), [`PositiveQMetric.Appendix.weightedLength_eq_rational`](../../PositiveQMetric/Appendix/A9Weighted.lean#L124), [`PositiveQMetric.Appendix.weightedLength_le_liminf_of_epigraph_fixedWeight`](../../PositiveQMetric/Appendix/A9Weighted.lean#L320), [`PositiveQMetric.Appendix.lemmaA1_complete_separable_model`](../../PositiveQMetric/Appendix/A12Field.lean#L23), [`PositiveQMetric.Appendix.lemmaA1_continuous_perturbation`](../../PositiveQMetric/Appendix/A12Field.lean#L57), [`PositiveQMetric.Appendix.lemmaA1_white_noise_model`](../../PositiveQMetric/Appendix/A12Field.lean#L65), [`PositiveQMetric.Appendix.epigraph_topology`](../../PositiveQMetric/Appendix/A34.lean#L81) |
| Theorem 2.13 | `inp:B8` | [P, Theorem B.8] (from the libraries) | [`PositiveQMetric.Appendix.theorem_B8`](../../PositiveQMetric/Appendix/B8.lean#L99) |
| Theorem 2.14 | `inp:B1` | [P, Lemma B.1] (from the libraries) | [`PositiveQMetric.Appendix.countable_closed_partition_Icc_unique`](../../PositiveQMetric/Appendix/B1.lean#L73) |
| Lemma 2.15 | `lem:bandsmooth` | Smooth versions | [`band_field_smooth`](../../NonposCharge/Proofs/S02Band.lean#L42) |
| Lemma 2.16 | `lem:cov` | Covariance | [`band_covariance`](../../NonposCharge/Proofs/S02BandCov.lean#L131) |
| Lemma 2.17 | `lem:covlog` | Logarithmic covariance | [`band_covariance_log`](../../NonposCharge/Proofs/S02BandCov.lean#L158) |
| Lemma 2.18 | `lem:scaling` | Scaling | [`noise_scaling`](../../NonposCharge/Proofs/S02IndScale.lean#L95) |
| Lemma 2.18 (last part) | `lem:scaling/pinned` | Scaling of the pinned fields | [`pinned_scaling`](../../NonposCharge/Proofs/S02Pin.lean#L90) |
| Lemma 2.19 | `lem:indep` | Independence | [`noise_independence`](../../NonposCharge/Proofs/S02Ind.lean#L35) |
| Lemma 2.20 | `lem:noiselocal` | Locality in the noise | [`band_field_local`](../../NonposCharge/Proofs/S02IndLocal.lean#L143) |
| Lemma 2.21 | `lem:polygonal` | Polygonal paths | [`polygonal_paths_suffice`](../../NonposCharge/Proofs/S02Path.lean#L235) |
| Lemma 2.22 | `lem:inputclass` | The class of admissible inputs | [`_root_.HigherDimLQGMetric.IsLGFPlusCont.affine`](../../NonposCharge/Defs/Axioms.lean#L69) |
| Lemma 2.23 | `lem:lip` | Lipschitz constants | [`lipschitz_constants`](../../NonposCharge/Proofs/S02Lip.lean#L77) |
| Lemma 2.24 | `lem:coarsefield` | Coarse fields at a label | [`coarse_field_at_label`](../../NonposCharge/Proofs/S02PinCoarse.lean#L179) |
| Lemma 2.25 | `lem:arms` | Arms | [`exists_arm`](../../NonposCharge/Proofs/S02PathArm.lean#L72) |
| Lemma 2.26 | `lem:maximal` | Two facts from ergodic theory | [`two_ergodic_facts`](../../NonposCharge/Proofs/S11ProfErgodic.lean#L109) |

## Section 3: Ratios of the normalizer

| Number | Label | Content | Lean |
|---|---|---|---|
| Lemma 3.1 | `lem:upratio` | Upper ratio | [`normalizer_upper_ratio`](../../NonposCharge/Proofs/S03Rat.lean#L188) |
| Lemma 3.3 | `lem:shell` | Shell scaling | [`shell_scaling`](../../NonposCharge/Proofs/S03RatShell.lean#L36) |
| Lemma 3.4 | `lem:invtail` | Inverse tail | [`inverse_tail`](../../NonposCharge/Proofs/S03Inv.lean#L139) |
| Lemma 3.5 | `lem:cheap` | A cheap crossing with positive probability | [`cheap_crossing`](../../NonposCharge/Proofs/S03Che.lean#L20) |
| Lemma 3.6 | `lem:lowratio` | Lower ratio and exponent | [`normalizer_lower_ratio`](../../NonposCharge/Proofs/S03Low.lean#L98) |
| Lemma 3.7 | `lem:margins` | Parameters | [`parameter_margins`](../../NonposCharge/Proofs/S02LipMargins.lean#L85) |

## Section 4: Inserted distances and masses

| Number | Label | Content | Lean |
|---|---|---|---|
| Lemma 4.2 | `lem:Acomp` | Comparison of inserted distances | [`inserted_distance_comparison`](../../NonposCharge/Proofs/S04Aco.lean#L369) |
| Lemma 4.4 | `lem:negmom` | Negative moments of the masses | [`mesh_mass_negative_moments`](../../NonposCharge/Proofs/S04Neg.lean#L32) |
| Lemma 4.5 | `lem:palm` | Tilting by two mesh points | [`two_point_tilting`](../../NonposCharge/Proofs/S16TilTwo.lean#L59) |
| Lemma 4.7 | `lem:edges` | Edge moments | [`edge_moments`](../../NonposCharge/Proofs/S04Edg.lean#L221) |
| Lemma 4.8 | `lem:Alaw` | A_t does not depend on the noise | [`Setup.A_eq`](../../NonposCharge/Proofs/S04LawTop.lean#L14) |

## Section 5: Good labels, chains, arms

| Number | Label | Content | Lean |
|---|---|---|---|
| Lemma 5.3 | `lem:routes` | Routes | [`good_routes`](../../NonposCharge/Proofs/S11ProfRoutes.lean#L202) |
| Lemma 5.5 | `lem:Mtail` | Tail of the good depth | [`good_depth_tail`](../../NonposCharge/Proofs/S05Mta.lean#L24) |
| Proposition 5.6 | `prop:chain` | Chains | [`chains`](../../NonposCharge/Proofs/S05Cha.lean#L73) |
| Proposition 5.7 | `prop:cone` | Chains inside cubes and along connected sets | [`chains_in_cubes`](../../NonposCharge/Proofs/S08Con.lean#L141) |
| Proposition 5.8 | `prop:core` | Core | [`core_graph`](../../NonposCharge/Proofs/S05Cor.lean#L20) |
| Proposition 5.10 | `prop:level` | Level inequality | [`level_inequality`](../../NonposCharge/Proofs/S06InsLevel.lean#L131) |
| Proposition 5.11 | `prop:arm` | Arms attach to mesh points | [`arm_attachment`](../../NonposCharge/Proofs/S08Arm.lean#L52) |
| Lemma 5.12 | `lem:profilelaw` | Profiles do not depend on the noise | [`IsUpperProfile.transfer`](../../NonposCharge/Proofs/S04LawTop.lean#L17) |

## Section 6: Moments of inserted distances

| Number | Label | Content | Lean |
|---|---|---|---|
| Lemma 6.1 | `lem:insertlog` | Insertion near the inserted point | [`insertion_log_lower`](../../NonposCharge/Proofs/S06Ins.lean#L48) |
| Proposition 6.2 | `prop:moment` | Moments of inserted distances | [`inserted_distance_moments`](../../NonposCharge/Proofs/S06Mom.lean#L198) |
| Proposition 6.3 | `prop:tame` | Tame points attach to the inserted point | [`tame_attachment`](../../NonposCharge/Proofs/S06Tam.lean#L213) |
| Proposition 6.4 | `prop:coarse` | Coarse comparison | [`coarse_comparison`](../../NonposCharge/Proofs/S08Coa.lean#L256) |

## Section 7: Marked graphs and records

| Number | Label | Content | Lean |
|---|---|---|---|
| Lemma 7.2 | `lem:envelope` | Properties of the envelopes | [`envelope_properties`](../../NonposCharge/Proofs/S03Env.lean#L189) |
| Lemma 7.5 | `lem:marklip` | Countable reduction and Lipschitz constants | [`marked_functional_lipschitz`](../../NonposCharge/Proofs/S07Lip.lean#L128) |
| Proposition 7.6 | `prop:lowevent` | Cheap marked graphs | [`cheap_marked_graphs`](../../NonposCharge/Proofs/S07Low.lean#L201) |
| Proposition 7.7 | `prop:marktoinsert` | From cheap marked graphs to inserted distances | [`marked_to_inserted`](../../NonposCharge/Proofs/S06Mar.lean#L154) |
| Lemma 7.8 | `lem:nogap` | No exponential gap | [`no_exponential_gap`](../../NonposCharge/Proofs/S07Gap.lean#L129) |
| Lemma 7.9 | `lem:records` | Bounded deficit at records | [`record_deficit_bounded`](../../NonposCharge/Proofs/S08Rec.lean#L141) |

## Section 8: The normalizers are comparable

| Number | Label | Content | Lean |
|---|---|---|---|
| Lemma 8.1 | `lem:confine0` | Near-minimizers stay inside | [`near_minimizers_inside`](../../NonposCharge/Proofs/S08Cf0.lean#L239) |
| Proposition 8.2 | `prop:occupation` | Occupation | [`occupation_estimate`](../../NonposCharge/Proofs/S08Occ.lean#L65) |
| Lemma 8.3 | `lem:hyper` | Hypercontractivity | [`gaussian_hypercontractivity`](../../NonposCharge/Proofs/S08GaussLaw.lean#L231) |
| Lemma 8.4 | `lem:gauss` | Averages over small events | [`gaussian_small_event_average`](../../NonposCharge/Proofs/S08Gauss.lean#L187) |
| Proposition 8.5 | `prop:conc` | Low events and the mean | [`low_event_mean`](../../NonposCharge/Proofs/S08Mean.lean#L23) |
| Theorem 8.6 | `thm:closure` | Comparison of the normalizers | [`normalizers_comparable`](../../NonposCharge/Proofs/S08Clo.lean#L55) |

## Section 9: Locally regular metrics and certificates

| Number | Label | Content | Lean |
|---|---|---|---|
| Lemma 9.2 | `lem:locreg` | Paths of a locally regular metric | [`locallyRegular_paths`](../../NonposCharge/Proofs/S09Loc.lean#L59) |
| Lemma 9.3 | `lem:pathmetric` | Path metrics of continuous functions | [`pathMetric_locallyRegular`](../../NonposCharge/Proofs/S09LocPath.lean#L44) |
| Lemma 9.6 | `lem:certstable` | Stability | [`certificate_stable`](../../NonposCharge/Proofs/S09Sta.lean#L195) |
| Lemma 9.7 | `lem:certcons` | Consequences of a certificate | [`certificate_consequences`](../../NonposCharge/Proofs/S09Cert.lean#L20) |
| Proposition 9.9 | `prop:certapprox` | Certificates for the approximations | [`certificate_approximations`](../../NonposCharge/Proofs/S09Apx.lean#L188) |
| Lemma 9.10 | `lem:density` | Density | [`label_density`](../../NonposCharge/Proofs/S09Den.lean#L86) |
| Corollary 9.12 | `cor:certapprox` | Certified labels for the approximations | [`certified_labels_approximations`](../../NonposCharge/Proofs/S09Cor.lean#L22) |

## Section 10: Local limits and scale families

| Number | Label | Content | Lean |
|---|---|---|---|
| Theorem 10.1 | `thm:local` | Local limits | [`local_limits`](../../NonposCharge/Proofs/S10Loc.lean#L22) |
| Corollary 10.3 | `cor:certsystem` | Certified labels in scale families | [`certified_labels_scaleFamily`](../../NonposCharge/Proofs/S10Sys.lean#L47) |
| Corollary 10.4 | `cor:lowerunif` | Uniform lower bound | [`uniform_lower_bound`](../../NonposCharge/Proofs/S09CertLow.lean#L206) |
| Proposition 10.5 | `prop:canonsystem` | The canonical scale family | [`canonical_scaleFamily`](../../NonposCharge/Proofs/S10Canon.lean#L25) |
| Proposition 10.6 | `prop:onesided` | One-sided comparison | [`one_sided_comparison`](../../NonposCharge/Proofs/S10One.lean#L44) |
| Lemma 10.8 | `lem:normalize` | Normalization | [`normalized_scaleSystem`](../../NonposCharge/Proofs/S10Nor.lean#L79) |
| Proposition 10.9 | `prop:canoncomp` | Bounds for the optimal constant | [`optimal_constant_bounds`](../../NonposCharge/Proofs/S10Cmp.lean#L152) |
| Lemma 10.10 | `lem:labeldensity` | Density of label events | [`label_event_density`](../../NonposCharge/Proofs/S10Den.lean#L137) |
| Proposition 10.11 | `prop:saving` | Savings along geodesics | [`savings_along_geodesics`](../../NonposCharge/Proofs/S10Sav.lean#L66) |
| Lemma 10.12 | `lem:limitset` | The set 𝔒_* | [`limitSet_compact`](../../NonposCharge/Proofs/S10Lim.lean#L105) |

## Section 11: Rigidity

| Number | Label | Content | Lean |
|---|---|---|---|
| Theorem 11.1 | `thm:rigidity` | Rigidity | [`rigidity`](../../NonposCharge/Proofs/S11Rig.lean#L158) |
| Lemma 11.3 | `lem:windows` | Properties of windows | [`window_properties`](../../NonposCharge/Proofs/S11Win.lean#L227) |
| Lemma 11.4 | `lem:marks` | Marks are everywhere | [`marks_everywhere`](../../NonposCharge/Proofs/S11Mar.lean#L229) |
| Lemma 11.5 | `lem:markshape` | Shape of a mark | [`mark_shape`](../../NonposCharge/Proofs/S09StaMark.lean#L117) |
| Lemma 11.7 | `lem:restore` | Restoration | [`restoration`](../../NonposCharge/Proofs/S11Res.lean#L187) |
| Lemma 11.8 | `lem:solid` | Contact in a solid slab | [`contact_solid_slab`](../../NonposCharge/Proofs/S11Sol.lean#L163) |
| Lemma 11.10 | `lem:finite` | Finite points | [`finite_points`](../../NonposCharge/Proofs/S11Fin.lean#L141) |
| Lemma 11.11 | `lem:profile` | Profiles | [`exists_profile`](../../NonposCharge/Proofs/S11Prof.lean#L94) |
| Proposition 11.13 | `prop:binding` | Existence of a binding profile | [`exists_binding_profile`](../../NonposCharge/Proofs/S11Bind.lean#L27) |
| Proposition 11.14 | `prop:contract` | Uniform contract | [`uniform_contract`](../../NonposCharge/Proofs/S11Con.lean#L103) |
| Lemma 11.15 | `lem:extremal` | Near-extremal paths | [`near_extremal_paths`](../../NonposCharge/Proofs/S11Ext.lean#L68) |
| Lemma 11.16 | `lem:discrete` | Discretization | [`near_extremal_discretization`](../../NonposCharge/Proofs/S11Dsc.lean#L175) |
| Proposition 11.17 | `prop:count` | Near-extremal pairs of cubes are rare | [`near_extremal_pairs_rare`](../../NonposCharge/Proofs/S11CntFin.lean#L68) |
| Corollary 11.18 | `cor:rarepaths` | Near-extremal paths are rare | [`near_extremal_paths_rare`](../../NonposCharge/Proofs/S11Rpt.lean#L130) |

## Section 12: All limits agree; convergence

| Number | Label | Content | Lean |
|---|---|---|---|
| Corollary 12.1 | `cor:Dequal` | Consequence of rigidity | [`canonical_rigidity`](../../NonposCharge/Proofs/S12Deq.lean#L83) |
| Lemma 12.2 | `lem:close` | D and E are close at most depths | [`limits_close_at_most_depths`](../../NonposCharge/Proofs/S12Clo.lean#L116) |
| Proposition 12.3 | `prop:alllimits` | All limits agree | [`all_limits_agree`](../../NonposCharge/Proofs/S12All.lean#L269) |
| Theorem 12.4 | `thm:localconv` | Local convergence | [`local_convergence`](../../NonposCharge/Proofs/S12Loc.lean#L104) |
| Lemma 12.6 | `lem:contactprop` | Contact property and semicontinuity | [`contact_property`](../../NonposCharge/Proofs/S12Con.lean#L134) |
| Lemma 12.7 | `lem:lowvalues` | Low values at large scales | [`low_values_large_scales`](../../NonposCharge/Proofs/S12Low.lean#L250) |
| Lemma 12.8 | `lem:confine` | Confinement | [`confinement`](../../NonposCharge/Proofs/S12Cnf.lean#L122) |
| Lemma 12.9 | `lem:sandwich` | Sandwich | [`sandwich_families`](../../NonposCharge/Proofs/S04LawSand.lean#L132) |
| Theorem 12.10 | `thm:global` | Convergence | [`global_convergence`](../../NonposCharge/Proofs/S12Glo.lean#L173) |

## Section 13: The metric as a function of the field

| Number | Label | Content | Lean |
|---|---|---|---|
| Lemma 13.1 | `lem:residual` | The projection of h_t | [`residual_projection`](../../NonposCharge/Proofs/S13Res.lean#L18) |
| Lemma 13.3 | `lem:borel` | Measurability | [`lower_limit_borel`](../../NonposCharge/Proofs/S13Bor.lean#L256) |
| Proposition 13.4 | `prop:hmeas` | The metric is a function of h | [`limit_function_of_field`](../../NonposCharge/Proofs/S13Hme.lean#L95) |
| Lemma 13.5 | `lem:smoothing` | Local smoothing | [`local_smoothing`](../../NonposCharge/Proofs/S08Smo.lean#L186) |
| Proposition 13.7 | `prop:goodfields` | Good fields | [`good_fields`](../../NonposCharge/Proofs/S13Gdf.lean#L119) |
| Theorem 13.8 | `thm:exist` | Existence and convergence | [`exists_strongExpMetric`](../../NonposCharge/Proofs/S13Exi.lean#L99) |

## Section 14: Uniqueness from the axioms

| Number | Label | Content | Lean |
|---|---|---|---|
| Lemma 14.1 | `lem:axregular` | Paths are Euclidean continuous | [`axioms_locallyRegular`](../../NonposCharge/Proofs/S14Ax.lean#L71) |
| Lemma 14.2 | `lem:axstructure` | Structure | [`axioms_structure`](../../NonposCharge/Proofs/S14Str.lean#L94) |
| Lemma 14.3 | `lem:axtail` | Inverse tail from the axioms | [`axioms_inverse_tail`](../../NonposCharge/Proofs/S14Tai.lean#L187) |
| Proposition 14.4 | `prop:axsystem` | Comparison system | [`comparison_scaleSystem`](../../NonposCharge/Proofs/S14Sys.lean#L128) |
| Theorem 14.5 | `thm:unique` | Uniqueness | [`uniqueness`](../../NonposCharge/Proofs/S14Unq.lean#L151) |

## Section 15: Theorem A of the paper

| Number | Label | Content | Lean |
|---|---|---|---|
| Definition 15.1 | `def:pin` | Pinnings, medians, targets | [`Pinning`](../../NonposCharge/Defs/ABField.lean#L33), [`Setup.hp`](../../NonposCharge/Defs/ABField.lean#L73), [`Setup.hcut`](../../NonposCharge/Defs/ABField.lean#L76), [`lowerMed`](../../NonposCharge/Defs/ABPath.lean#L134), [`IsQuantileOf`](../../NonposCharge/Defs/ABPath.lean#L137), [`IsSolid`](../../NonposCharge/Defs/ABMetric.lean#L79), [`IsBallOrCube`](../../NonposCharge/Defs/ABMetric.lean#L83), [`Setup.aeps`](../../NonposCharge/Defs/ABPath.lean#L315) |
| Definition 15.2 | `def:contactlimit` | Contact limit metric | [`IsContactLimit`](../../NonposCharge/Defs/S15.lean#L38) |
| Lemma 15.3 | `lem:exp1` | Lower bound | [`setDist_lower_exponent`](../../NonposCharge/Proofs/S15ExpLow.lean#L101) |
| Lemma 15.4 | `lem:exp2` | Upper bound | [`setDist_upper_exponent`](../../NonposCharge/Proofs/S15ExpUp.lean#L119) |
| Lemma 15.5 | `lem:exp3` | Exponents of medians | [`median_exponents`](../../NonposCharge/Proofs/S15Exp.lean#L60) |
| Lemma 15.6 | `lem:exp4` | Sharp cutoff and mollification | [`cutoff_mollification`](../../NonposCharge/Proofs/S15ShfMol.lean#L66) |
| Lemma 15.7 | `lem:exp5` | The charge does not depend on the kernel | [`charge_kernel`](../../NonposCharge/Proofs/S15Ker.lean#L173) |
| Lemma 15.8 | `lem:transfer` | The joint law of field and cutoff | [`law_cut_field`](../../NonposCharge/Proofs/S15Tra.lean#L114) |
| Lemma 15.9 | `lem:scalar` | Scalar multiples | [`weyl_scale`](../../NonposCharge/Proofs/S15Sca.lean#L72), [`IsStrongExpMetric.exists_scale`](../../NonposCharge/Proofs/S15Sca.lean#L141), [`tendstoInProb_scale_lsc`](../../NonposCharge/Proofs/S15Sca.lean#L200), [`tendstoInProb_scale`](../../NonposCharge/Proofs/S15Sca.lean#L208) |
| Lemma 15.10 | `lem:pin` | Change of the pinning | [`pinned_convergence`](../../NonposCharge/Proofs/S15Pin.lean#L130) |
| Lemma 15.11 | `lem:cross` | Positive and finite | [`crossing_pos_finite`](../../NonposCharge/Proofs/S15EpiCross.lean#L80) |
| Lemma 15.12 | `lem:sep` | Separability | [`exists_countable_dense_nonsing`](../../NonposCharge/Proofs/S15Sep.lean#L104) |
| Definition 15.13 | `def:levels` | Bad levels | [`InnerBad`](../../NonposCharge/Defs/S15.lean#L44), [`OuterBad`](../../NonposCharge/Defs/S15.lean#L48) |
| Lemma 15.14 | `lem:lev1` | Bad levels are countable | [`countable_bad_levels`](../../NonposCharge/Proofs/S15ScaLev.lean#L20) |
| Lemma 15.15 | `lem:lev2` | A fixed level is good | [`fixed_level_good`](../../NonposCharge/Proofs/S15Lev.lean#L145) |
| Lemma 15.16 | `lem:epidist` | Distances of sets under epigraph convergence | [`setDist_tendsto_of_epigraph`](../../NonposCharge/Proofs/S15Epi.lean#L122) |
| Lemma 15.17 | `lem:lev3` | Convergence of distances of sets | [`crossing_convergence`](../../NonposCharge/Proofs/S15PinLev.lean#L53) |
| Lemma 15.18 | `lem:shift` | Equivalent laws | [`law_shift_equiv`](../../NonposCharge/Proofs/S15Shf.lean#L58) |
| Lemma 15.19 | `lem:atom1` | No atoms | [`crossing_no_atom`](../../NonposCharge/Proofs/S15Ato.lean#L105) |
| Lemma 15.20 | `lem:atom2` | Unique quantiles | [`crossing_unique_quantile`](../../NonposCharge/Proofs/S15AtoQua.lean#L186) |
| Lemma 15.21 | `lem:medconv` | Convergence of medians | [`lowerMed_tendsto`](../../NonposCharge/Proofs/S15ScaLev.lean#L61) |
| Lemma 15.22 | `lem:med` | The two normalizers | [`normalizer_ratio`](../../NonposCharge/Proofs/S15Med.lean#L35) |
| Theorem 15.23 | `thm:A` | Theorem A | [`TheoremA`](../../NonposCharge/Proofs/S15ThA.lean#L302) |

## Section 16: Theorem B of the paper

| Number | Label | Content | Lean |
|---|---|---|---|
| Lemma 16.1 | `lem:realize` | From the noise to the law | [`ae_mem_of_noise`](../../NonposCharge/Proofs/S16Rea.lean#L59) |
| Lemma 16.2 | `lem:reduce` | Reduction to D | [`reduce_to_metD`](../../NonposCharge/Proofs/S16Red.lean#L47) |
| Definition 16.3 | `def:link` | Link property | [`HasLinkProperty`](../../NonposCharge/Defs/S16.lean#L41) |
| Lemma 16.4 | `lem:link` | Link property | [`link_property`](../../NonposCharge/Proofs/S16Lnk.lean#L143) |
| Lemma 16.5 | `lem:compdet` | One component | [`one_component`](../../NonposCharge/Proofs/S16SmaCom.lean#L40) |
| Proposition 16.6 | `prop:component` | The component of the nonsingular points | [`component`](../../NonposCharge/Proofs/S16Cmp.lean#L61) |
| Lemma 16.7 | `lem:highvalues` | High values | [`high_values`](../../NonposCharge/Proofs/S16Hig.lean#L42) |
| Lemma 16.8 | `lem:crosstail` | Crossings at all scales | [`crossings_all_scales`](../../NonposCharge/Proofs/S16CrsAll.lean#L97) |
| Proposition 16.9 | `prop:barriers` | Barriers | [`barriers`](../../NonposCharge/Proofs/S16CrsBar.lean#L134) |
| Lemma 16.10 | `lem:properdet` | Completeness and geodesics | [`complete_geodesic`](../../NonposCharge/Proofs/S16SmaGeo.lean#L138) |
| Proposition 16.11 | `prop:zero` | The case q = 0 | [`charge_zero`](../../NonposCharge/Proofs/S16CrsZero.lean#L18) |
| Lemma 16.12 | `lem:polarfield` | The coarse field near a point | [`coarse_field_lower`](../../NonposCharge/Proofs/S16PolFld.lean#L130) |
| Lemma 16.13 | `lem:polarcell` | One cell | [`one_cell`](../../NonposCharge/Proofs/S16Pol.lean#L131) |
| Lemma 16.14 | `lem:covers` | Dyadic covers | [`dyadic_cover`](../../NonposCharge/Proofs/S16SmaCov.lean#L58) |
| Proposition 16.15 | `prop:polar` | Polar sets | [`polar_sets`](../../NonposCharge/Proofs/S16Set.lean#L163) |
| Definition 16.16 | `def:masses` | Classes of measures, masses | [`IsSpread`](../../NonposCharge/Defs/S16.lean#L53), [`Setup.massM`](../../NonposCharge/Defs/S16.lean#L92) |
| Lemma 16.17 | `lem:neggen` | Negative moments | [`tilted_mass_negative_moments`](../../NonposCharge/Proofs/S16Neg.lean#L152) |
| Lemma 16.18 | `lem:tilt2` | Tilting by two points | [`two_point_tilting_general`](../../NonposCharge/Proofs/S16Til.lean#L151) |
| Proposition 16.19 | `prop:sharpchain` | Chains with polynomial loss | [`sharp_chains`](../../NonposCharge/Proofs/S16Sha.lean#L37) |
| Proposition 16.20 | `prop:insert` | Moments for a free charge at the endpoints | [`inserted_moments`](../../NonposCharge/Proofs/S16Ins.lean#L236) |
| Proposition 16.21 | `prop:rootavg` | Average distance of tilted points | [`tilted_average_distance`](../../NonposCharge/Proofs/S16Roo.lean#L145) |
| Lemma 16.22 | `lem:levels` | Measures on a continuum | [`exists_spread_on_continuum`](../../NonposCharge/Proofs/S16SmaLev.lean#L55) |
| Proposition 16.23 | `prop:continua` | Continua have finite distance | [`continua_finite`](../../NonposCharge/Proofs/S16Cnt.lean#L187) |
| Lemma 16.24 | `lem:escmoment` | Costs between consecutive cubes | [`escape_moment`](../../NonposCharge/Proofs/S16Esc.lean#L114) |
| Proposition 16.25 | `prop:escpoints` | A summable chain of points | [`escape_points`](../../NonposCharge/Proofs/S16Esp.lean#L123) |
| Lemma 16.26 | `lem:escdet` | From the chain to a curve | [`escape_curve`](../../NonposCharge/Proofs/S16ReaEsc.lean#L101) |
| Proposition 16.27 | `prop:escape` | The case q < 0 | [`charge_negative`](../../NonposCharge/Proofs/S16Chn.lean#L92) |
| Theorem 16.28 | `thm:B` | Theorem B | [`TheoremB`](../../NonposCharge/Proofs/S16ThB.lean#L85) |
