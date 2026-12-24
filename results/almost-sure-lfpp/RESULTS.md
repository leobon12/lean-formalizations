# The numbered results of the paper and their Lean counterparts

"The paper" is *Almost sure convergence of Liouville first passage percolation: All positive couplings, all signs of the charge and all d ≥ 2*, December 2026, 64 pages.
The Theorem of page 1 and Corollary 1.1 are formalized in full. The intermediate results are proved in the form which the Lean proof uses. The last column says how that form is related to the text:
"as stated", "another form" (a Lean theorem with the same role; the difference is named), or "not used" (the Lean proof goes another way there; nothing is asserted about the statement of the paper).

Names without a namespace are in `AlmostSureLFPP` or one of its sub-namespaces. The exact statement of an intermediate result is a definition `St… : Prop` in one of the files `Skel*`. The theorem named next to it
proves it, in some cases from the statements before it. [`JoinRest.lean`](../../AlmostSureLFPP/JoinRest.lean) and [`Proofs.lean`](../../AlmostSureLFPP/Proofs.lean) put them together, so that no hypothesis is left in the main theorems. The header of the first one has a table of all steps with their files.

A *package* below means: at a given depth v, that is at cutoff ε = 2^(−v), arms of the two metrics in an annulus are joined at a cost comparable with their lengths, up to a small gap, with a constant Λ and off a
probability p ([`World.Pkg`](../../AlmostSureLFPP/SkelVocB.lean#L160)). It takes the place of F1–F3.

## Main results

| Paper | Content | Lean | Relation |
|---|---|---|---|
| **Theorem**, p. 1 | the limsup is a limit; the normalized LQG metric; a_ε⁻¹ D_h^ε → D_h almost surely through all real ε | [`Proofs.lfpp_tendsto_ae`](../../AlmostSureLFPP/Proofs.lean#L37) | **in full** |
| p. 1, "also denoted by Q̃"; p. 3 | the charge depends on d and ψ only; it is the charge of the libraries; in the plane it is positive | [`Proofs.lfppCharge_eq`](../../AlmostSureLFPP/Proofs.lean#L50), [`lfppCharge_eq_setCharge`](../../AlmostSureLFPP/Proofs.lean#L55), [`lfppCharge_plane`](../../AlmostSureLFPP/Proofs.lean#L59) | as stated |
| **Corollary 1.1**(a), first sentence, p. 3 | point distance as normalizer, q > 0 | [`Proofs.convolution_converges`](../../AlmostSureLFPP/Proofs.lean#L87), `IsNormalizer.point` | **in full** |
| **Corollary 1.1**(a), second sentence, p. 3 | sharp cutoff, d ≥ 3, q ≤ 0 | [`Proofs.sharp_converges`](../../AlmostSureLFPP/Proofs.lean#L104) | **in full**, for jointly continuous versions |
| **Corollary 1.1**(b), p. 3 | heat kernel, d = 2; crossing of the unit square | [`Proofs.heat_converges`](../../AlmostSureLFPP/Proofs.lean#L95), [`convolution_converges`](../../AlmostSureLFPP/Proofs.lean#L87), `IsNormalizer.square` | **in full**, for jointly continuous versions |
| **Corollary 1.1**, scaling, p. 3 | a_(λε)/a_ε → λ^(1−ψq) | [`HasScalingRatio`](../../AlmostSureLFPP/StatementCutoffs.lean#L94), first half of the three theorems | **in full** |
| **Corollary 1.1**, perturbation, p. 3 | all bounded continuous f on one event | [`ConvergesAlmostSurely.perturbed`](../../AlmostSureLFPP/StatementCutoffs.lean#L87) | **in full** |
| p. 3, "the corresponding deterministic normalization" | existence and uniqueness of the normalized limits | [`Proofs.exists_normalizedBy`](../../AlmostSureLFPP/Proofs.lean#L75), [`normalizedBy_unique`](../../AlmostSureLFPP/Proofs.lean#L80) | as stated |
| p. 5, the versions | jointly continuous versions exist | [`Proofs.exists_isHeatConvolution`](../../AlmostSureLFPP/Proofs.lean#L114), [`exists_hasJointSharpField`](../../AlmostSureLFPP/Proofs.lean#L118) | as stated |

## Section 1: Conventions and inputs

| Paper | Content | Lean | Relation |
|---|---|---|---|
| Section 1.2, (i)–(iv), pp. 3–4 | the LQG metric | [`IsLQGMetric`](../../AlmostSureLFPP/StatementMetric.lean#L66) | definition; the axioms of the released libraries |
| p. 4 | unique up to a deterministic factor | [`Proofs.isLQGMetric_unique`](../../AlmostSureLFPP/Proofs.lean#L68) | as stated, for the charge of page 1 |
| Section 1.3, item 1, p. 4 | the exponents of the sharp cutoff and of the planar crossings | [`StE3`](../../AlmostSureLFPP/SkelE.lean#L30), [`StE2`](../../AlmostSureLFPP/SkelE.lean#L34) | proved: they are the exponent of page 1 |
| Section 1.3, item 2, p. 4 | convergence in probability to the limit metrics | [positive](../positive-q-metric/) and [nonpositive](../nonpositive-charge-metric/) charge, [the plane](../almost-sure-supercritical-lfpp/) | proved in earlier releases |
| Section 1.3, item 3, p. 4 | quantitative estimates | | not used, except inside the libraries |
| Section 1.3, item 4, p. 4 | rigidity of scale systems, the certificate for the sharp model | [nonpositive charge](../nonpositive-charge-metric/) | proved in an earlier release |

## Section 2: Two finite cutoffs on the same field

| Paper | Content | Lean | Relation |
|---|---|---|---|
| (2.1), p. 5 | the white-noise model and its pinned field | [`Setup`](../../NonposCharge/Defs/Field.lean#L41), [`World`](../../AlmostSureLFPP/SkelVocB.lean#L64) | the model of the library; the compact convolution and the heat kernel are treated with the field h itself |
| (2.2), p. 5 | exact splitting at a point and a scale | [`StB0`](../../AlmostSureLFPP/SkelB1.lean#L28), [`Slf.main`](../../AlmostSureLFPP/SlfMain.lean#L80) | another form: exact self-similarity of the field together with its cutoffs |
| (2.3), **Lemma 2.1**, p. 6 | the auxiliary normalization b_t | | not used; medians from the start |
| F1–F3, (2.4)–(2.6), pp. 6–7 | tightness, contact and ratios at one scale | [`StB3`](../../AlmostSureLFPP/SkelB2.lean#L60), [`StKap`](../../AlmostSureLFPP/SkelB2.lean#L40), [`StB2`](../../AlmostSureLFPP/SkelB2.lean#L35) | another form: the package, which holds at all depths as soon as it holds in the limit |
| (2.7), p. 7 | local comparison with factor 1 + u | [`StB7`](../../AlmostSureLFPP/SkelB4.lean#L23), [`Lmt.main`](../../AlmostSureLFPP/LmtMain.lean#L17) | another form |
| **Lemma 2.2**, p. 8 | many good scales around every point | [`StMANY`](../../AlmostSureLFPP/SkelB1.lean#L58), [`fin_many`](../../AlmostSureLFPP/JoinRest.lean#L57) | another form: around every point of a mesh, for a given proportion of the levels |
| **Lemma 2.3**, p. 9 | lower bound for all long curves | [`StB5l`](../../AlmostSureLFPP/SkelB3.lean#L54), [`Mso.main_b'`](../../AlmostSureLFPP/MsoMain.lean#L123) | as stated, for the limit metric and the cutoffs |
| (2.9), pp. 9–10 | inexpensive connections through many annuli | [`StJ1`](../../AlmostSureLFPP/SkelJ1.lean#L28), [`Jon.main_a`](../../AlmostSureLFPP/JonMain.lean#L69); [`StB4`](../../AlmostSureLFPP/SkelB3.lean#L97), [`Mix.main`](../../AlmostSureLFPP/MixMain.lean#L37) | as stated |

## Section 3: Comparison in a shrinking tube

| Paper | Content | Lean | Relation |
|---|---|---|---|
| **Proposition 3.1**, first conclusion, p. 10 | comparison of all paths with a constant factor | [`StB6b`](../../AlmostSureLFPP/SkelB3.lean#L130), [`fin_b6b`](../../AlmostSureLFPP/JoinRest.lean#L63) | another form: from the package; it includes that the units of the two metrics are comparable |
| **Proposition 3.1**, second conclusion, p. 10 | factor 1 + u | [`StB8`](../../AlmostSureLFPP/SkelB4.lean#L51), [`Con.main`](../../AlmostSureLFPP/ConFin.lean#L112); [`StRatec`](../../AlmostSureLFPP/SkelChB2.lean#L34) | another form; errors 2^(−αv), failure probability 2^(−γv) |
| 3.1, pp. 10–12 | the first comparison | [`StJ2`](../../AlmostSureLFPP/SkelJ1.lean#L58), [`Fst.main`](../../AlmostSureLFPP/FstMain.lean#L103) | another form: a deterministic statement |
| 3.2, p. 12 | no factor below one | [`StB9a`](../../AlmostSureLFPP/SkelB4.lean#L27), [`StB9`](../../AlmostSureLFPP/SkelB4.lean#L31) | another form: from the limit, or from the medians |
| 3.3, (3.3), (3.4), pp. 12–14 | the fraction of the length which can be improved | [`StJ3`](../../AlmostSureLFPP/SkelJ1.lean#L80), [`Imp.main`](../../AlmostSureLFPP/ImpMain.lean#L65) | as stated, as a deterministic lemma |
| 3.4, (3.5), p. 14 | one step of the contraction | [`StJ4`](../../AlmostSureLFPP/SkelJ1.lean#L98), [`Ctr.main`](../../AlmostSureLFPP/CtrFinal.lean#L14) | as stated, as a deterministic lemma |
| 3.5, (3.6), p. 14 | iteration, all paths | [`Itr.main`](../../AlmostSureLFPP/ItrMain.lean#L218), [`Con.main`](../../AlmostSureLFPP/ConFin.lean#L112) | as stated |
| 3.6, p. 15 | windows of the normalization | [`StB6r`](../../AlmostSureLFPP/SkelB3.lean#L125), [`Cmp.main_b`](../../AlmostSureLFPP/CmpRat.lean#L78) | another form: most ratios are bounded |

## Section 4: What passes to a local limit

| Paper | Content | Lean | Relation |
|---|---|---|---|
| **Lemma 4.1**, p. 15 | recovery and limits of curves in bounded sets | [`StJ19a`](../../AlmostSureLFPP/SkelJ3.lean#L34), [`Loc.main_a`](../../AlmostSureLFPP/LocRec.lean#L36); [`StJ19b`](../../AlmostSureLFPP/SkelJ3.lean#L38), [`Loc.main_b`](../../AlmostSureLFPP/LocLim.lean#L94) | another form: deterministic, with contact at infinitely many scales as hypothesis |
| (4.1), p. 17 | consequences for pairs of metrics | [`StB6n`](../../AlmostSureLFPP/SkelB3.lean#L171), [`Lim.main`](../../AlmostSureLFPP/LimMain.lean#L188) | another form |
| (4.2), p. 18 | a compact set of weights | [`StB7`](../../AlmostSureLFPP/SkelB4.lean#L23) | part of it: all weights with a common bound and Lipschitz constant at once |
| 4.4, p. 18 | measurability of the internal distances | [`StC7`](../../AlmostSureLFPP/RwsDef.lean#L79) | another form |

## Section 5: Almost sure convergence

| Paper | Content | Lean | Relation |
|---|---|---|---|
| **Theorem 5.1**, (5.1), p. 19 | convergence in probability and the local estimates give almost sure convergence | [`StAsc`](../../AlmostSureLFPP/SkelD3.lean#L25), [`OpenC.asc`](../../AlmostSureLFPP/SkelTopC.lean#L71) | another form: convergence in probability alone suffices; includes all bounded f. For the heat kernel the almost sure convergence is taken from [the planar release](../almost-sure-supercritical-lfpp/) |
| **Lemma 5.2**, p. 20 | curves of finite length are Euclidean continuous | | in the libraries |
| (5.2), p. 20 | from the stationary to the pinned field | | not needed: the pinned field is used throughout |
| 5.2, pp. 21 | comparison with the limit on the original space | [`StRatec`](../../AlmostSureLFPP/SkelChB2.lean#L34) | another form |
| 5.3, (5.3), (5.4), pp. 21–22 | from a sequence to all real cutoffs | [`StJ13`](../../AlmostSureLFPP/SkelJ2.lean#L47), [`Osc.main_a`](../../AlmostSureLFPP/OscMain.lean#L140); [`StJ14`](../../AlmostSureLFPP/SkelJ2.lean#L53), [`Shj.main`](../../AlmostSureLFPP/ShjMain.lean#L34) | as stated, for ε between (n+1)^(−α) and n^(−α) |
| 5.4, pp. 22–23 | paths which leave every ball | [`StB11c`](../../AlmostSureLFPP/SkelChB.lean#L83), [`Shl.main_ch`](../../AlmostSureLFPP/ShlMain.lean#L134); [`StB12L`](../../AlmostSureLFPP/SkelB5.lean#L33), [`Acv.main_a`](../../AlmostSureLFPP/AcvMain.lean#L163) | as stated: contact with one constant in infinitely many large annuli |

## Sections 6 and 7: Estimates before comparing normalizers, and the scalar comparison

These sections prove F1–F3 for the compact convolution before a limit is known. The Lean proof obtains what it needs from families with a known limit, so the statements of these sections are not used.

| Paper | Content | Lean | Relation |
|---|---|---|---|
| **Proposition 6.1**, p. 23 | the finite estimates | [`StC5p`](../../AlmostSureLFPP/SkelCOut.lean#L18) with [`StB3`](../../AlmostSureLFPP/SkelB2.lean#L60) | replaced; the uniform package takes its role |
| Input 6.2, (6.2), (6.3), p. 24 | exponents | [`StE3`](../../AlmostSureLFPP/SkelE.lean#L30), [`StE2`](../../AlmostSureLFPP/SkelE.lean#L34) | (6.2) for the medians of the compact convolution; (6.3) not used |
| **Lemmas 6.3–6.7**, pp. 26–32 | sampling from finite chaos measures, lower estimates, lattice detours, inserted points | | not used |
| (7.1), **Lemmas 7.1–7.5**, pp. 34–43 | variance and translation argument for the scalars | | not used |
| 7.7, p. 45 | the normalizers of two cutoffs are comparable | [`StCU3`](../../AlmostSureLFPP/SkelC3.lean#L94), [`StCU2`](../../AlmostSureLFPP/SkelC3.lean#L98) | another form: for families which are close to each other |

What the Lean proof uses instead:

| Step | Lean |
|---|---|
| contact in the limit gives contact at large depths | [`StB2`](../../AlmostSureLFPP/SkelB2.lean#L35), [`Bct.main_two`](../../AlmostSureLFPP/BctMain.lean#L147) |
| induction over the depth: the package at all depths | [`StB3s`](../../AlmostSureLFPP/SkelB2.lean#L48), [`Stp.main_b1`](../../AlmostSureLFPP/StpMany.lean#L107), [`Bdi.main_two`](../../AlmostSureLFPP/BdiMain.lean#L67) |
| independent noise of short range changes the length of a path by a constant factor | [`StJ10`](../../AlmostSureLFPP/SkelC1.lean#L64), [`Cnc.main`](../../AlmostSureLFPP/CncMain.lean#L42) |
| a convergent family stays convergent if the field changes little at each scale | [`StC3a`](../../AlmostSureLFPP/SkelC3.lean#L62), [`Pfa.main`](../../AlmostSureLFPP/PfaMain.lean#L201); [`StC3b`](../../AlmostSureLFPP/SkelC3.lean#L66), [`Pfb.main`](../../AlmostSureLFPP/PfbFin.lean#L12) |
| the compact convolution between two such families | [`StC4a`](../../AlmostSureLFPP/SkelC3.lean#L119), [`Upc.main_a`](../../AlmostSureLFPP/UpcMain.lean#L209); [`StC5ac`](../../AlmostSureLFPP/SkelChC.lean#L43), [`Lwc.main_a_ch`](../../AlmostSureLFPP/LwcMain.lean#L95); in the plane [`StC4b`](../../AlmostSureLFPP/SkelC3.lean#L123), [`StC5b`](../../AlmostSureLFPP/SkelC3.lean#L127) |
| convergence in probability of the compact convolution, d = 2 or q ≤ 0 | [`StC5p`](../../AlmostSureLFPP/SkelCOut.lean#L18) |

## Section 8: Identification at nonpositive charge

| Paper | Content | Lean | Relation |
|---|---|---|---|
| **Input 8.1**, p. 46 | rigidity of scale systems | [nonpositive charge](../nonpositive-charge-metric/) | proved in an earlier release |
| 8.2, pp. 46–47 | the laws of the pairs of metrics at all scales | [`StC6`](../../AlmostSureLFPP/RwsDef.lean#L71), [`Rwl.main`](../../AlmostSureLFPP/RwlMain.lean#L150) | another form |
| (S1)–(S4), pp. 47–48 | the hypotheses on the scale system | [`StC7`](../../AlmostSureLFPP/RwsDef.lean#L79), [`Rws.main`](../../AlmostSureLFPP/RwsMain.lean#L107) | as stated, in the form of the library |
| 8.3, pp. 48–49 | the quantitative hypotheses (S5), (S6) | [`StC8`](../../AlmostSureLFPP/RwsDef.lean#L85), [`Cpt.main`](../../AlmostSureLFPP/CptMain.lean#L148) | as stated, in the form of the library |
| 8.4, p. 50 | from invariant laws to all cutoffs | [`StC9`](../../AlmostSureLFPP/SkelC6.lean#L78), [`Avg.main_rws`](../../AlmostSureLFPP/AvgMain.lean#L27); [`StC1`](../../AlmostSureLFPP/SkelC3.lean#L35), [`fin_c1`](../../AlmostSureLFPP/JoinRest.lean#L79) | as stated: the averaged probabilities of failure tend to 0 |

## Section 9: The planar identification

| Paper | Content | Lean | Relation |
|---|---|---|---|
| 9.1, pp. 51–52 | the heat kernel as reference, truncated kernels | [`StJ12b`](../../AlmostSureLFPP/SkelC1.lean#L110), [`Nea.full_b`](../../AlmostSureLFPP/NeaFull.lean#L13) | another form: kernels of compact support close to the heat kernel |
| 9.2, p. 52 | the randomness left after conditioning | [`StC11`](../../AlmostSureLFPP/SkelC7.lean#L48), [`Bor.main`](../../AlmostSureLFPP/BorFull.lean#L15) | another form: subsequential limits are measurable functions of the field |
| 9.3, pp. 53–57 | one measurable rule for all Weyl shifts | [`StC12`](../../AlmostSureLFPP/SkelC7.lean#L55), [`Rul.main`](../../AlmostSureLFPP/RulMain.lean#L107); [`StC13`](../../AlmostSureLFPP/SkelC7.lean#L60), [`Tgt.main`](../../AlmostSureLFPP/TgtMain.lean#L133) | another form; the limit is a weak LQG metric |
| p. 57 | conclusion | [`StC2`](../../AlmostSureLFPP/SkelC3.lean#L38), [`fin_c2`](../../AlmostSureLFPP/JoinRest.lean#L82) | as stated |

## Section 10: Returning to the stated medians

| Paper | Content | Lean | Relation |
|---|---|---|---|
| 10.1, (10.1), pp. 57–58 | fixed radii are continuity levels | [`StD1c`](../../AlmostSureLFPP/SkelChB.lean#L97), [`Shr.main_ch`](../../AlmostSureLFPP/ShrMain.lean#L56) | as stated |
| 10.2, p. 58 | the median of the crossing is positive, finite and unique | [`StD2`](../../AlmostSureLFPP/SkelD2.lean#L30), [`Mun.main`](../../AlmostSureLFPP/MunMain.lean#L116); [`lowerMed_pos_metric`](../../AlmostSureLFPP/NzrMedian.lean#L145), [`lowerMed_lt_top_metric`](../../AlmostSureLFPP/NzrMedian.lean#L139) | as stated, for every normalizer of Corollary 1.1 |
| **Proposition 10.1**, p. 59 | the point distance converges, q > 0 | [`StD3`](../../AlmostSureLFPP/SkelD2.lean#L35), [`Pdi.main`](../../AlmostSureLFPP/PdiFull.lean#L37); heat kernel [`StD3h`](../../AlmostSureLFPP/SkelD2.lean#L39), [`Pdh.main`](../../AlmostSureLFPP/PdhMain.lean#L146) | in probability, which gives the normalizers; that the law has no atoms and full support is not stated, only that the median is unique |
| **Proposition 10.2**, p. 61 | the crossing of the unit square converges | [`StD4`](../../AlmostSureLFPP/SkelD2.lean#L43), [`Sqc.main_a`](../../AlmostSureLFPP/SqcMain.lean#L51); heat kernel [`StD4h`](../../AlmostSureLFPP/SkelD2.lean#L47), [`Sqc.main_b`](../../AlmostSureLFPP/SqcMain.lean#L58) | the same |
| 10.5, p. 63 | the other normalizers | [`Proofs.convolution_converges`](../../AlmostSureLFPP/Proofs.lean#L87), [`heat_converges`](../../AlmostSureLFPP/Proofs.lean#L95) | as stated |
| 10.6, p. 63 | scaling of the normalizers | [`StD5`](../../AlmostSureLFPP/SkelD2.lean#L52), [`StD5h`](../../AlmostSureLFPP/SkelD2.lean#L56) | as stated |
| 10.6, p. 63 | perturbation by all bounded continuous f | [`StJ19c`](../../AlmostSureLFPP/SkelJ3.lean#L48), [`Lcz.main`](../../AlmostSureLFPP/LczMain.lean#L44); [`StJ20`](../../AlmostSureLFPP/SkelJ3.lean#L76), [`Dir.main`](../../AlmostSureLFPP/DirMain.lean#L64) | as stated; proved from countably many f |
