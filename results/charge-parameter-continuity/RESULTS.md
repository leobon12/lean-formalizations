# The numbered results of the paper and their Lean counterparts

"The paper" is *Almost sure continuity of log-correlated metrics in the Weyl parameter*, 23 December 2026, 46 pages. The Main theorem, Corollary 8.3 and Corollary 9.2
are formalized in full. The intermediate results are proved in the form which the proof uses. The last column says how that form is related to the text: "as stated", "another form" (a Lean
theorem with the same role; the difference is named), or "not proved in this form".

Names without a namespace are in `ChargeContinuity` or one of its sub-namespaces. The exact statement of an intermediate result is a definition `St… : Prop` in one of the files `Skel*`. The
theorem named next to it proves it, in some cases from the statements before it. [`Closing.lean`](../../ChargeContinuity/Closing.lean) and [`Proofs.lean`](../../ChargeContinuity/Proofs.lean) put them together, so that no hypothesis is
left in the main theorems. In all statements constants which are uniform in the parameter are uniform for t in a compact interval [a, b] ⊂ (0, ∞).

## Main results

| Paper | Content | Lean | Relation |
|---|---|---|---|
| **Main theorem**, (L), (R), p. 1 | continuous modification on (0, ∞) | [`Proofs.continuous_modification`](../../ChargeContinuity/Proofs.lean#L40) | **in full**; hypotheses: Definition 1.1 at each ψ > 0, and (N) |
| **Corollary 8.3**, p. 43, on the whole axis, p. 44 | finite and continuous values where max(ᾱ(x), ᾱ(y)) < q(t) | [`Proofs.continuousAt_values`](../../ChargeContinuity/Proofs.lean#L47) | **in full**, for every continuous modification; the smooth average need not be radial |
| **Corollary 9.2**, p. 45 | the canonical metrics of one field, normalized by (N) | [`Proofs.canonical_continuous_modification`](../../ChargeContinuity/Proofs.lean#L67) | **in full, with no hypothesis**: the paper assumes the fixed-parameter construction theorems |
| Section 9.2, p. 45 | the canonical metrics satisfy Definition 1.1 | [`Proofs.canonical_isMetricAssignment`](../../ChargeContinuity/Proofs.lean#L57) | as stated, with χ(ψ) = ψq |
| Section 9.2, p. 45 | existence; (N) can be reached | [`Proofs.exists_canonical_normalized`](../../ChargeContinuity/Proofs.lean#L62) | as stated |
| | Corollary 8.3 for the canonical metrics | [`Proofs.canonical_continuousAt_values`](../../ChargeContinuity/Proofs.lean#L73) | consequence |

## Section 1: The metric at one parameter

| Paper | Content | Lean | Relation |
|---|---|---|---|
| (N), p. 1 | T(D) = D(C_ρ, ∂C_(2ρ)) has median one | [`IsNormalized`](../../ChargeContinuity/StatementModification.lean#L44) | definition |
| **Definition 1.1**, (1.1), p. 3 | metric assignment at one parameter | [`IsMetricAssignment`](../../ChargeContinuity/StatementAssignment.lean#L84) | definition, clause by clause |
| pp. 3–4 | the median of a point distance cannot serve as normalization | | a remark; not stated |
| (1.2)–(1.4), p. 4 | separation on compact sets, weights which blow up at the boundary, clearance of paths | [`StA6`](../../ChargeContinuity/SkelA.lean#L132), [`A6.main`](../../ChargeContinuity/A6Main.lean#L31) | (1.4) as stated for balls and round annuli, not for cubes |
| p. 4 | measurability of events about paths | [`StA5`](../../ChargeContinuity/SkelA.lean#L119) | another form: measurable for the completed law |
| (1.5)–(1.8), p. 5 | white noise, cutoff fields, Gaussian bounds | [`StA2`](../../ChargeContinuity/SkelA.lean#L42), [`StA2s`](../../ChargeContinuity/SkelA.lean#L56) | another form |
| **Lemma 1.2**, (1.9), p. 6 | separated observations | [`lemma12_annuli`](../../ChargeContinuity/Sep.lean#L33), [`lemma12_balls`](../../ChargeContinuity/Sep.lean#L43), [`lemma12_annuli_stationary`](../../ChargeContinuity/Sep.lean#L52), [`lemma12_balls_stationary`](../../ChargeContinuity/Sep.lean#L67) | as stated for the whole-space field; for X the annuli have radii below a bound which depends on the region, and the separation of the balls depends on the region |

## Section 2: Estimates on a compact interval

| Paper | Content | Lean | Relation |
|---|---|---|---|
| (2.1), p. 7 | units with a fixed quantile of a crossing | [`StA4u`](../../ChargeContinuity/SkelA.lean#L110) | another form; the units need not be measurable in t |
| (2.2), p. 7 | lower tail of displacements | [`StB1`](../../ChargeContinuity/SkelB.lean#L36), [`B1.main`](../../ChargeContinuity/B1.lean#L17) | as stated, simultaneously for a set of parameters with a common lower test |
| p. 7 | the chaos of −X exists and has positive finite mass on balls | [`StCH`](../../ChargeContinuity/SkelA.lean#L151), [`ae_chaos_facts`](../../ChargeContinuity/CanHiChaosPos.lean#L122) | as stated |
| (2.3), p. 8 | thickness −β at sampled points | [`StCH`](../../ChargeContinuity/SkelA.lean#L151) | as stated |
| pp. 8–9 | detours around bad clusters | [`StB4`](../../ChargeContinuity/SkelB.lean#L76) | another form |
| **Lemma 2.1**(a), p. 9 | cost of an exit | [`StB2`](../../ChargeContinuity/SkelB.lean#L44), [`B2.main`](../../ChargeContinuity/B2.lean#L37) | as stated, with a simultaneous form |
| **Lemma 2.1**(b), p. 9 | links of the grid | [`StB5`](../../ChargeContinuity/SkelB.lean#L98), [`B5.main`](../../ChargeContinuity/B5Main.lean#L33) | another form: the representatives are points with good connections, not sampled points |
| **Proposition 2.2**, (2.5), (2.6), pp. 9–10 | χ is Lipschitz; one β for a compact interval | [`StB7`](../../ChargeContinuity/SkelB2.lean#L27), [`Close.b7`](../../ChargeContinuity/Closing.lean#L62) | (2.5) as stated for s, t > 0; the quantiles are finite for every such β ([`StB6`](../../ChargeContinuity/SkelB.lean#L125)(c)), and one β serves a compact interval; the bound χ(t) ≤ 1 + √(2d)t is not stated |
| **Proposition 2.2**, (2.4), p. 9 | log F_k(t)/(k log 2) → χ(t) − 1 in probability | | **not proved in this form**; only (2.5) and (3.6), for which the paper uses it |
| **Lemma 2.3**, p. 10 | contact between two arms in an annulus | [`StB9`](../../ChargeContinuity/SkelB2.lean#L87), [`B9.main`](../../ChargeContinuity/B9.lean#L138) | as stated, for round and cubic bands |
| p. 11 | many good scales around every point | [`StB10`](../../ChargeContinuity/SkelB2.lean#L137), [`B10.main`](../../ChargeContinuity/B10.lean#L120) | as stated |

## Section 3: A uniform bound for the cost of the grid

| Paper | Content | Lean | Relation |
|---|---|---|---|
| **Proposition 3.1**, p. 12 | the quantiles R_t are bounded on a compact interval | [`StC11`](../../ChargeContinuity/SkelCB.lean#L79), [`Close.c11`](../../ChargeContinuity/Closing.lean#L60) | as stated, for the quantiles of the grid used here |
| **Lemma 3.2**, (3.5), p. 13 | the low event | [`StC2`](../../ChargeContinuity/SkelC.lean#L45), [`C2.closed`](../../ChargeContinuity/C2Close.lean#L16) | as stated |
| (3.6), p. 13 | lower bound for chains of points | [`StB7`](../../ChargeContinuity/SkelB2.lean#L27)(c) | another form, without (2.4) |
| **Lemma 3.3**, (3.8), p. 14 | mass of a nearly minimizing graph in a small ball | [`StC4`](../../ChargeContinuity/SkelC.lean#L61), [`C4.main`](../../ChargeContinuity/C4.lean#L23) | another form: for near minimizers, with their error, instead of weak limits |
| (3.9), p. 14 | derivative of the penalty | [`StC5`](../../ChargeContinuity/SkelC.lean#L70), [`C5.main`](../../ChargeContinuity/C5.lean#L45) | as stated |
| (3.10), p. 15 | derivative of the infimum | [`StC6a`](../../ChargeContinuity/SkelC.lean#L75), [`StC6b`](../../ChargeContinuity/SkelC.lean#L82) | another form |
| (3.13)–(3.15), p. 16 | concentration, and the mean of g | [`avg_ineq_meas`](../../ChargeContinuity/SkelCAvg.lean#L109), [`StC7`](../../ChargeContinuity/SkelCB.lean#L25), [`StC8m`](../../ChargeContinuity/SkelCB.lean#L32) | another form: no stochastic integral; an inequality for averages of Gaussian functions |
| (3.16), p. 17 | from the graph to two points | [`StC9`](../../ChargeContinuity/SkelCB.lean#L45), [`C9.closed`](../../ChargeContinuity/C9Close.lean#L21) | as stated |
| pp. 17–18 | transfer to the edges of the grid, tilting | [`StC10`](../../ChargeContinuity/SkelCB.lean#L54), [`StC11t`](../../ChargeContinuity/SkelCB.lean#L62) | another form: tilting at finite depth |

## Section 4: Accessible points and calibration

| Paper | Content | Lean | Relation |
|---|---|---|---|
| **Lemma 4.1**(a), (b), (4.2), p. 19 | lower bounds, connections between regular points | [`StD1`](../../ChargeContinuity/SkelD.lean#L54), [`D1.closed`](../../ChargeContinuity/D1All.lean#L18) | as stated, with starting depths linear in the depth data (p. 23) |
| **Lemma 4.1**(c), (4.3), p. 19 | points with small averages in every ball | [`StD2`](../../ChargeContinuity/SkelD.lean#L70), [`D2.main`](../../ChargeContinuity/D2.lean#L32) | as stated, and for most levels |
| **Remark 4.2**, p. 19 | paths in a corridor and in a cone | [`StD3`](../../ChargeContinuity/SkelD.lean#L88), [`D3.closed`](../../ChargeContinuity/D3All.lean#L16) | as stated |
| **Lemma 4.3**, p. 20 | occupation and regularity | [`StD4`](../../ChargeContinuity/SkelD.lean#L110), [`D4.closed`](../../ChargeContinuity/D4All.lean#L15) | another form: (a) as decay of the span between two radii |
| **Lemma 4.4**, (4.5), p. 21 | spans in local units | [`StD6`](../../ChargeContinuity/SkelD2.lean#L48), [`D6.main`](../../ChargeContinuity/D6.lean#L137) | as stated, for runs with a comparison constant |
| **Lemma 4.5**, (4.9), p. 22 | local calibration | [`StD7`](../../ChargeContinuity/SkelD2.lean#L78), [`D7.closed`](../../ChargeContinuity/D7All.lean#L13); [`StD8`](../../ChargeContinuity/SkelD2.lean#L99), [`D8.main`](../../ChargeContinuity/D8.lean#L114) | as stated |
| (4.11), (4.12), p. 23 | calibrated units; trials | [`StD7c`](../../ChargeContinuity/SkelD2.lean#L91), [`StD9`](../../ChargeContinuity/SkelD2.lean#L119) | another form |

## Sections 5 to 7: The comparison of two parameters

| Paper | Content | Lean | Relation |
|---|---|---|---|
| **Lemma 5.1**, (5.2), p. 24 | rough comparison with exact end points | [`StP2`](../../ChargeContinuity/SkelP.lean#L57), [`P2.main`](../../ChargeContinuity/P2.lean#L121) | as stated, for paths in a ball |
| (5.5), p. 25 | the annular test | [`StP3`](../../ChargeContinuity/SkelP.lean#L75), [`P3.main`](../../ChargeContinuity/P3.lean#L115) | as stated |
| **Proposition 5.2**, (5.6), (5.7), p. 25 | amplification | [`StP6`](../../ChargeContinuity/SkelP.lean#L119), [`Close.p6`](../../ChargeContinuity/Closing.lean#L63); [`StP7`](../../ChargeContinuity/SkelP.lean#L154), [`S2.p7_closed`](../../ChargeContinuity/S2Cl.lean#L21) | as stated; the functions of ε are bounded by finitely many exponentials instead of a power |
| **Proposition 6.1**, p. 28 | two entrances | [`StQ10`](../../ChargeContinuity/SkelQ.lean#L174), [`Close.q10`](../../ChargeContinuity/Closing.lean#L67) | as stated; its proof uses a round barrier in place of the radial surface |
| (7.1)–(7.2), (7.9), pp. 33, 36 | finitely many pairs of end points | [`StR1`](../../ChargeContinuity/SkelR.lean#L30), [`R1.main`](../../ChargeContinuity/R1.lean#L156) | as stated |
| (7.4)–(7.5), p. 34 | supply of sites | [`StR2`](../../ChargeContinuity/SkelR.lean#L43), [`R2.main`](../../ChargeContinuity/R2.lean#L31) | as stated |
| (7.7), p. 35 | removing the changes without a through passage | [`StR4`](../../ChargeContinuity/SkelR.lean#L79), [`R4.main`](../../ChargeContinuity/R4.lean#L20) | as stated |
| (7.10), p. 37 | number of changes with a common output | [`StR6`](../../ChargeContinuity/SkelR2.lean#L36), [`R6.main`](../../ChargeContinuity/R6.lean#L82) | as stated, with other constants |
| (7.11)–(7.13), p. 37 | Gaussian counting | [`StR7a`](../../ChargeContinuity/SkelR2.lean#L48), [`StR7b`](../../ChargeContinuity/SkelR2.lean#L55) | as stated |
| **Proposition 7.1**, (7.14), p. 38 | improvement at a fixed confidence | [`StR8`](../../ChargeContinuity/SkelR2.lean#L61), [`Close.prop7_1`](../../ChargeContinuity/Proofs.lean#L21) | as stated |
| **Theorem 7.2**, p. 38 | arbitrarily small annular loss | [`StR9`](../../ChargeContinuity/SkelR2.lean#L68), [`Close.thm7_2`](../../ChargeContinuity/Proofs.lean#L25) | as stated, for every span bound and every confidence |

## Sections 8 and 9: One event for all parameters, and the median

| Paper | Content | Lean | Relation |
|---|---|---|---|
| **Lemma 8.1**, (8.1), p. 39 | increments for two parameters | [`StS1`](../../ChargeContinuity/SkelS1.lean#L35), [`S1.main`](../../ChargeContinuity/S1.lean#L24); [`StS2`](../../ChargeContinuity/SkelS1.lean#L38), [`S2.main_closed`](../../ChargeContinuity/S2Cl.lean#L27) | another form: the power of u is replaced by a function which finitely many exponentials bound |
| **Proposition 8.2**, p. 40 | continuous modification on a compact interval | [`StS9`](../../ChargeContinuity/SkelS.lean#L115), [`stS9`](../../ChargeContinuity/SkelSJoin2.lean#L84) | as stated |
| (8.2), p. 40 | simultaneous separation | [`StS5`](../../ChargeContinuity/SkelS.lean#L75), [`S5.main`](../../ChargeContinuity/S5.lean#L71) | as stated, for a countable dense set of parameters |
| (8.3), p. 41 | connections for all parameters at once | [`StS6b`](../../ChargeContinuity/SkelS.lean#L87), [`S6b.main`](../../ChargeContinuity/S6b.lean#L88) | as stated |
| (8.4), p. 41 | from balls to the whole space | [`StS7`](../../ChargeContinuity/SkelS.lean#L99), [`S7.main`](../../ChargeContinuity/S7.lean#L147) | as stated |
| p. 42 | the limits are length metrics | [`StS8`](../../ChargeContinuity/SkelS.lean#L105), [`S8.main`](../../ChargeContinuity/S8Main.lean#L180) | as stated |
| **Corollary 8.3** on an interval, p. 43 | values at fixed end points | [`StS10`](../../ChargeContinuity/SkelS.lean#L129), [`stS10`](../../ChargeContinuity/SkelSJoin3.lean#L65) | as stated |
| **Lemma 9.1**, p. 43 | generic boundary levels | [`StU1`](../../ChargeContinuity/SkelSU.lean#L29), [`U1.closed`](../../ChargeContinuity/U1.lean#L103) | as stated, in other words: no point of the level ‖y‖∞ = r which has finite distance to another point is at positive distance from {‖y‖∞ < r} or from {‖y‖∞ > r} |
| p. 44 | the median of T is continuous in t | [`StU3`](../../ChargeContinuity/SkelSU.lean#L45), [`stU3`](../../ChargeContinuity/SkelSJoin5.lean#L30) | as stated |
| p. 44 | the law of T(D_t) is equivalent to Lebesgue measure | [`StU3a`](../../ChargeContinuity/SkelSU.lean#L40), [`U3a.main`](../../ChargeContinuity/U3a.lean#L101) | another form: every interval has positive probability |
| p. 45 | the charge of the canonical metrics, q(t) = q_set | [`Proofs.canonical_isMetricAssignment`](../../ChargeContinuity/Proofs.lean#L57) | another form: Definition 1.1 is verified with χ(ψ) = ψq, where q is the set-to-set charge itself |
