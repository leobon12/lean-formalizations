# Flaws found in the paper during the Lean formalization of the critical case

Paper (the same PDF as the subcritical case): *Conformal dimension of subcritical and critical exponential metrics*, PDF
of 23 November 2026 (32 pages, SHA-256 `3ac0f6d38941f89e74a2fea78105d6d17aac2be5712f2ef9634ed54fb171ead0`), called CD
below. The companion paper *Almost sure Minkowski content for subcritical and critical exponential metrics in every
dimension* is called MK.

This list covers only the critical case γ = √(2d); the subcritical findings are in the [guide](README.md). The critical
case of the companion paper has its own [list](../minkowski-content/PAPER-FLAWS.md). The two critical cases share the
library [`CriticalCase/`](../../CriticalCase/) (the critical chaos and the probability tools). **Line numbers** ("l.")
are those of the plain-text extraction of the PDF used throughout the project (1,764 lines).

**Theorem 1.2 at γ = γ_c was not found false as printed.** The only false display met is (4.10) for v < 0 (CD-I12),
which no proof uses. Several statements needed a missing hypothesis, a stated order of choices or a precise reading,
and the theorem is proved in a form at least as strong as printed (README, "Every ξ > 0"). The falsities found during
the project concerned the project's own planned intermediate statements, not the paper (§3).

**Classes.**
- **GAP**: a step that the text asserts without an argument that covers it; a new argument was needed (or the formal
  route avoids the step).
- **IMPRECISE**: a statement or step that needs a missing hypothesis, an explicit order of choices, a stated
  uniformity, a measurability argument or a precise reading, after which the paper's argument goes through.
- **SIMPLER**: a shorter route, or one with weaker inputs, that the formalization took instead of the paper's.

The list collects the flaw sections of the workers' reports, of the two statement audits and of the
dependency-graph reviews, up to the final kernel replays of 13 December 2026, with duplicates merged. For each item:
the place, the finding, the Lean repair (theorem or definition names, when there is one) and the reports that recorded
it (internal identifiers, kept for traceability). Names marked *(development only)* are in development modules that
the sealed theorem does not import, so they are not in this release; everything else cited is in
[`CriticalCase/`](../../CriticalCase/) or in an earlier release. Flaws of the project's own plans, blueprints and Lean
interfaces are not flaws of the paper and are not listed (§3).

---

## 1. Theorem 1.2 at γ = γ_c = √(2d)

### 1.1 GAPs

**CD-G1. From the covariant version back to D (l. 118–119, 1452–1453, 1715; graph `cd.thm.1.2.crit#version-transfer`).**
Proposition 10.2 gives the simultaneous coordinate-change rule only for a covariant version L of the metric, "without
changing D_h". The proof of Theorem 1.2 applies Proposition 7.2 and §8 to D_h, which needs that rule, and never passes
from L back to D.
*Lean repair:* the whole argument is run for L (`cd_prop_1_1_simultaneous_covariance`: L, the C = 1 premise and the
almost-sure orbit rule for all dilations and constants at once); both conclusions are statements about the metric space
(ℝ^d, L_h), and L_h = D_h almost surely for the fixed field, so they transfer (`cd_thm_1_2_crit_version_transfer` in
[`CD/Assembly/Main.lean`](../../CriticalCase/CD/Assembly/Main.lean)).
*Found by:* CR-A, PLAN-CD (I-1, recorded as IMPRECISE), graph SOURCE_GAP (V1), ASM.

**CD-G2. From the white-noise realization to every field (proof of Theorem 1.2, l. 1452–1486, 1169; graph
`#law-transfer`).** The proof is written for the pinned white-noise field (3.1), with "write h = X + g". The theorem
quantifies over every whole-space log-correlated field h, modulo constants, on any probability space; nothing transfers
the conclusion.
*Lean repair:* an arbitrary field is coupled with a white noise through a conditional distribution, and the
almost-sure conclusion is pulled back by `Measure.ae_ae_of_ae_compProd`
([`CD/Assembly/Transfer.lean`](../../CriticalCase/CD/Assembly/Transfer.lean)); the measurable diagonal of the
distribution space comes from its standard Borel structure.
*Found by:* BP-A (I-A1, recorded as IMPRECISE), XFER, graph SOURCE_GAP.

**CD-G3. Root completion under the stationary law (§5.1 l. 822–832, with Lemma 7.1 l. 1066–1080).** The completion
at the root is proved under the rooted (barrier) laws Q_L and then used under the stationary law P_*: "the
finite-density comparisons in Section 7 transfer this conclusion to P_*" (l. 829–830). Lemma 7.1 and (7.3) give
Q_L ≪ P_*, the wrong direction. The missing fact is that the inward path of P_* is bounded above,
P_*(sup_s X_s < ∞) = 1, which makes P_* carried by ⋃_L {M < L}.
*Lean repair:* `ae_bddAbove_critPastLaw` (hitting times, strong Markov and Borel–Cantelli; no 0–1 law), then the
reverse absolute continuity `critLaw_null_of_barrierEnvLaw_null`
([`CD/Radial/PastSup.lean`](../../CriticalCase/CD/Radial/PastSup.lean),
[`CD/Radial/ReverseAC.lean`](../../CriticalCase/CD/Radial/ReverseAC.lean)).
*Found by:* PLAN-CD-ENDGAME (G-PLAN-1), PASTSUP, REV, RCB.

**CD-G4. The critical rooting identity (7.5) (l. 1152–1156).** "Passage to the chaos limits gives the stated
identities." At criticality the first moment of the untruncated chaos is infinite, so the passage from the cutoff
identities is not automatic; the text gives no argument (it defers uniform integrability, l. 1148–1157).
*Lean repair:* the cutoff identity for events of scales ≤ n₀, almost-sure vague convergence and the mean identity
(10.6) suffice: Fatou gives "≤" for each event and for its complement, and finiteness of the total mean forces
equality; the extension to all Borel functionals uses an s-finite kernel almost surely equal to the chaos
([`Chaos/Rooting.lean`](../../CriticalCase/Chaos/Rooting.lean); the field form `lintegral_rooting_crit_field` in
[`CD/Rooting/FieldRooting.lean`](../../CriticalCase/CD/Rooting/FieldRooting.lean)). No martingale property and no L²
bound are used.
*Found by:* BP-CHAOS (G1), BP-C (I4), CH-ROOT, FS.

**CD-G5. The boundary asymptotic of Lemma 7.1 (l. 1085–1091; graph `cd.lem.7.1#boundary-asymptotic`).** The
Feynman–Kac equation does not give h_L(w) = −w + O(1) as w → −∞, which fixes the Bessel coefficient and hence the
normalization N(J⁻¹) = ξ/2, κ = 1 and the constant ξT/2 in (7.3).
*Avoided:* every consumer (Proposition 7.2) needs (7.3) only with some finite constant. Lean carries an unknown
constant c > 0 in place of ξ/2 (N(M < L) = κL for some κ ∈ (0, ∞), by inverse Palm, regeneration and a killed heat
kernel lemma), and only its finiteness is used
([`CD/Radial/Lemma71.lean`](../../CriticalCase/CD/Radial/Lemma71.lean)). The value ξ/2 is not proved.
*Found by:* graph SOURCE_GAP, PLAN-CD (I-2), R3c, R3d.

**CD-G6. Stationarity of the critical radial law (§7.2 l. 1136–1138; Proposition 3.2 at a = 0; graph
`cd.lem.7.1#reversal-identification`).** "Reversibility of the stationary CIR diffusion in Proposition 3.2, followed
by the physical-time change, gives exactly (7.4) for its negative physical times" is a sketch: it presupposes the a = 0
diffusion with its reversible path law, the identification of its time change with the physical clock, and the
invariance of the glued two-sided object under every shift Ψ_u (Proposition 3.2 at a = 0 refers forward to it).
*Lean repair:* P_* is *defined* by (7.4) (`critLaw`, [`CD/Radial/CritLaw.lean`](../../CriticalCase/CD/Radial/CritLaw.lean));
the u-time Laplace transform, detailed balance of the fresh-start kernel, time reversal of the stationary chain and the
two-sided reconstruction map then prove Ψ_u-invariance for every u
(`CriticalCase.CD.Radial.reversalIdentification`, [`Prob/Reversible.lean`](../../CriticalCase/Prob/Reversible.lean),
[`CD/Radial/Stationary.lean`](../../CriticalCase/CD/Radial/Stationary.lean)).
*Found by:* BP-R (F1), R2a–R2d, graph SOURCE_GAP.

**CD-G7 (citation). Critical chaos foundations (l. 867–879).** Atomlessness, full support, all negative moments, the
coarse decomposition (6.2) and "the extra derivative term tends to zero" are cited to [13, 6, 7] without the
formulation used at criticality.
*Lean repair:* all proved from the shared critical chaos built from MK §10 (CH-DEC, CH-NEG, CH-CD:
[`Chaos/Decomp.lean`](../../CriticalCase/Chaos/Decomp.lean), [`Chaos/NegMoment.lean`](../../CriticalCase/Chaos/NegMoment.lean),
[`Chaos/CDFacts.lean`](../../CriticalCase/Chaos/CDFacts.lean)), with no Kahane convexity. See also CD-I23.
*Found by:* BP-CHAOS (G2), CH-DEC, CH-NEG, CH-CD.

**CD-G8 (minor). Pinned covariance on tests of nonzero mass (l. 312; graph `cd.s3.pinned-covariance`).** "(3.1) is
interpreted on test functions" needs the pinned kernel tested against φ to be square integrable for every φ, including
φ of nonzero total mass; only the mass-zero covariance is argued.
*Lean repair:* the tested kernel with the pinning term is in L² by construction (for r ≥ 1 the pinning cancels the
leading term), as in the subcritical library; the node theorem `cd_s3_pinned_covariance` *(development only)* restates
the library fact.
*Found by:* REUSE-F (M1), graph SOURCE_GAP.

**CD-G9 (minor, also subcritical). Connectedness in Lemma 2.1 (l. 174–196).** The connectedness of hull boundaries
(unicoherence of S^d "by approximation") and of bands (Alexander duality) is only sketched.
*Not needed:* the escape-level route of the subcritical library proves every consequence used (boundary distance,
separation from ∞, internal width); its node theorem is `cd_lem_2_1_lib` *(development only)*.
*Found by:* REUSE-H (confirming the subcritical project).

### 1.2 IMPRECISE items

**Statement and §1 (Proposition 1.1).**
- **CD-I1 (l. 65–68).** "ξ_c = sup{t > 0 : Q_d(t) > √(2d)}, so Q_d(ξ) = Q" needs the set to be a nonempty bounded
  interval and Q_d continuous at ξ_c; neither is stated or cited. *Repair:* the continuity and interval theorem of the
  [higher-dimensional LQG continuity](../higher-dimensional-lqg-continuity/) release
  (`HigherDimLQGContinuity.subcritSet_eq_Ioo`, `distExp_xiCrit`, `xiCrit_pos`, `xiCrit_le`). The statement is
  unaffected. *Found by:* ST-CD, AUD-STCD-1, AUD-STCD-2.
- **CD-I2 (l. 70–72).** The plateau convention does not say whether the theorem is claimed for the other ξ on a
  plateau of Q_d at √(2d). *Repair:* the anchor holds for every ξ > 0 (CD-S2). *Found by:* ST-CD.
- **CD-I3 (l. 96).** "The local versions of the field used below" are never specified. *Repair:* the clause is stated
  for h + f with f a measurable random continuous function, which covers h = X + g, the local fields and their Weyl
  perturbations (`cd_prop_1_1_local_field_versions`). *Found by:* CR-A, graph SOURCE_GAP.
- **CD-I4 (l. 114–115).** "The part of the crossing after its last visit to the inner boundary" need not stay inside the
  outer sphere. *Repair:* first hit of the outer sphere, then the last visit to the inner ball before it
  (`cd_prop_1_1_crossing_trimming`, deterministic, every d). *Found by:* CR-A.
- **CD-I5 (l. 166–168).** Chebyshev is not enough for Borel–Cantelli at every scale eⁿ (the variance is n); Chernoff on
  the Gaussian increment gives a summable exp(−β²n/2). *Found by:* CR-A.
- **CD-I6 (l. 1643–1649, Proposition 10.2).** The simultaneous-in-f Weyl rule for L is asserted, but the C = 1 route the
  paper recommends at criticality does not give it. No consumer needs it. *Found by:* CR-A.

**§§2–3 (hulls, the radial law).**
- **CD-I7 (l. 255–264, 285; also subcritical).** (2.3) is off by one shell for marks centred at k + Θ, and the τ-cover
  needs consecutive shell paths to overlap. *Repair:* as in the subcritical library (closed hull, shifted index, chain
  property assumed). *Found by:* REUSE-H.
- **CD-I8 ((3.2), l. 322–324).** The covariance of G is stated pointwise, but on the diagonal the integral diverges; it
  is a covariance kernel on test functions (logarithmic on the diagonal). *Found by:* REUSE-F (M2).
- **CD-I9 (Proposition 3.2 at a = 0, l. 452–465).** "For a = 0 it is a probability law defined directly by (3.5)"
  relies on the squared-Bessel construction of the a = 0 diffusion and on §7's representation for the growth of the
  past. *Repair:* (7.4) as the definition (CD-G6); the growth of the past is explicit, and A_∞ = ∞ for driftless
  Brownian motion replaces "ergodicity applied to min(1, Y⁻¹)" (`CriticalCase.Prob.ae_fwdA_tendsto_top`).
  *Found by:* BP-R (F6), R1.
- **CD-I10 (proof of Lemma 7.1, l. 1112–1136).** The passage from a prefix density to an SDE with explicit solution
  (7.4) is an informal h-transform step. Not needed once (7.4) is the definition. *Found by:* BP-R (F7).
- **CD-I11 (the metric of the critical stationary field; §3 l. 452–460 and §5).** D is applied to
  F = H − ξ⁻¹ log J(0) with H = P(W) + G − Q log|·|. At a = 0 the past of W is not Brownian, so H is not a
  log-correlated field plus a continuous function near 0 and the metric axioms do not apply to it directly. *Repair:*
  split off the Brownian part and use critical cut-off weights; the paper's object is the monotone limit
  (`brownianPart`, `envMetricCrit`, [`CD/Radial/EnvField.lean`](../../CriticalCase/CD/Radial/EnvField.lean)).
  *Found by:* BP-R (F8), R12a.

**§4 (radial estimates at a = 0).**
- **CD-I12 ((4.10), Lemma 4.5).** (4.10) and the form bound behind it are false for v < 0 (Jensen against
  π₀((0, r]) ≈ 2r); the lemma lacks the premise v ≥ 0, which its only consumer satisfies. The range 0 < r < 1/4 can be
  0 < r ≤ 1. *Found by:* GRAPH-CD-R5, R7.
- **CD-I13 ((4.3), l. 531–533).** ∫₀^∞ [1 − k(e^{−v}x)] dW_{t+v} is not a pathwise Riemann–Stieltjes integral for a
  Brownian path. *Repair:* the integration-by-parts form (`cd_def_4_3`). *Found by:* R12a (F2).
- **CD-I14 ((4.5), l. 577–583).** With marks at cell starts k + Θ, the unit cell [S, S+1] reads anchors in [S, S+2), so
  the supremum and oscillation in (4.5) must run over [S, S+2]; and the residual mark depends on the phase Θ and on S,
  not only on G (`cd_s4_residual_mark_eq4_5`, `resMarkCrit`). *Found by:* R12a (F3, F4).
- **CD-I15 (Lemmas 4.1–4.3).** Lemma 4.1 leaves open/closed disjointness and the order of its constants implicit; Lemma
  4.2's norm ‖·‖_A and "sufficiently separated" are unquantified; Lemma 4.3's proof uses only right buffers, while the
  window bound (4.5), valid from some T₀ > 0, also needs a good left buffer (cost 2^{|S|}). *Found by:* R5, R8a, R8b.
- **CD-I16 (Proposition 4.4, l. 626, "after enlarging M").** Part (b) is stated for every proper length metric whose
  cell marks are the local marks. *Found by:* R9 (graph note).

**§5 (Proposition 5.1, completion at the root).**
- **CD-I17 (l. 754–775, 781, 811–812).** "There are α, ζ": the proof gives (5.2) for every sufficiently small α, with
  ζ, q, M₀ fixed first, and K₀ = log(1/α) is chosen last; the changed thin-band triple and hull radii (l. 812–813) need
  a common α; the sandwich constants (l. 792–806) change harmlessly (`everySmallAlpha_crit_of_family`).
  *Found by:* R11, GRAPH-CD-W.
- **CD-I18 (§5.1, l. 816–835).** The cut-off weights are continuous at 0 only because the clock grows sublinearly at
  −∞; the completed rooted metric is never said to be a length metric; the measurability of the environment metric,
  used in the Fubini step of Proposition 7.2, is not stated; and the closed hull is used as an intersection of open
  hulls (graph SOURCE_GAP). *Repair:* proved (`aemeasurable_envMetricCrit`, `ae_isLength_envMetricCrit_of`).
  *Found by:* RC, PLAN-CD-ENDGAME (I-PLAN-2), MEAS, FAM-A, graph.
- **CD-I19 (l. 819–821 with 701–703).** "The local marks … defined on the punctured field" hides that at negative cells
  the marks read the environment before time 0, where P_* is not Brownian; locality under one law does not give the
  identification there. *Repair:* stationarity under Ψ_{−n}, comparing with the level-n Brownian part
  (`critMark_eq_cellMark_of`). *Found by:* PLAN-CD-ENDGAME (I-PLAN-1), FAM-B.
- **CD-I20 (l. 821–825).** "A probability-one continuity property of the unrooted metric remains true at almost every
  sampled root" holds only for properties that are measurable and hold at chaos-almost every point (the chaos is
  singular), and needs joint measurability of the rooted field in (root, sample). *Repair:* `rooted_topology_of`,
  `measurable_rootedTriple`, `toMeasurable` of the exceptional sets. *Found by:* ROOT-A, TR, RCB.

**§6 (deficits and ball masses at Q = γ_c).**
- **CD-I21 (l. 869–877).** The mode of convergence of the critical chaos and the quantifier of µ_{X+f} = e^{γf}µ_X are
  unstated (proved: almost-sure vague convergence along real t, one event for all continuous f,
  `ae_forall_isCritLimit_add`); and µ_{X−H_n} is not defined at criticality: the "extra derivative term" is exactly the
  γn shift between two derivative normalizations (`cd_eq_6_2_of`). *Found by:* CH-CD, CH-DEC, BP-CHAOS (I1).
- **CD-I22 (conditioning on null events; l. 899, 909–912, 929–932, 960–966).** P[· | H_n(z) = a] and "conditional on
  V_n(z) = v, … Brownian bridge" condition on null events with no regular version. *Repair:* Cameron–Martin tilts and
  binning, in integrated form. *Found by:* BP-C (I1), OSC, GB, VIS.
- **CD-I23 (constants and quantifiers in §6).** "|H_n(z)| ≤ Mn" needs M > √(2d) (l. 913, `grid_barrier_of`);
  "C b₀ r_j" should read C b₀⁻¹ r_j (l. 1003–1006); κ is chosen after b₀ (l. 988–989) although the grid estimates fix
  κ; (6.11) silently needs V ≥ 0 (l. 979–982); the absorption step behind "V_n(z) ∈ [a log N, b log N]" needs ρ < 1;
  (6.12) holds per compact set off a set-dependent null set, so a countable exhaustion is needed
  (`ae_compactExhaustion_of`). *Found by:* CH-GRID, BP-C (I2, I3), MSV, P62, GB, VIS, SUM.
- **CD-I24 (measurability and uniformity in (6.5), (6.9), (6.10)).** The chain bound needs a supremum over x of a chain
  sum (uniform-budget chaining diverges at criticality); the strip suprema in (6.5) sum as tails, not expectations; the
  cost marks are not known to be measurable (outer measure suffices); the negative moment of the fine chaos must be one
  bound for every rescaled white noise (law transfer, `gbv_negMoment`); suprema over balls are taken over countable dense
  sets. *Found by:* BP-C (I3), OSC, GB.

**§7 (rooting and Proposition 7.2).**
- **CD-I25 ((7.3), l. 1062–1140).** (7.3) is stated for functionals of the inward path but applied to functionals of the
  whole environment (l. 1205); the density lifts to the glued environment law (`barrierEnvLaw_qL`). On {M < L} the
  density also needs J > 0 almost surely. *Found by:* R3d, REV.
- **CD-I26 (the field split, l. 1168–1180).** "h = X + g" treats h̄ as the band field plus an independent remainder
  without a map; h̄ is not a function of the band paths, and the band field determines its distributional limit only
  after subtracting sphere averages, almost surely along a subsequence. "Rooting commutes with the limit" needs the path
  ζ continuous with linear growth, and the rooted field is a distribution only if ψ_ζ is locally integrable.
  *Repair:* the measurable fine-limit map `fineLim` and its identification (FS); linear growth almost surely
  (`rlw_ae_rootPath_linGrowth`). *Found by:* FS, RLW.
- **CD-I27 (l. 1178–1198).** "Jointly smooth on compact root-coordinate sets" is not argued, and only joint continuity
  is used; the identification of the rooted band path with the past of the radial Brownian motion is implicit
  (`radialBM_neg_ae`), and the constant c_x is random even at a = 0; (7.7)–(7.8) are read as one global identity of
  fields although the correction is not compactly supported, and the two sides must use the same locality version.
  *Repair:* locality per ball of a countable basis after a truncation that leaves the projection unchanged, applied
  once to a fair-coin mixture of the two fields (`idr_exists_locality_pair`, in
  [`CD/Rooting/RootIdentification.lean`](../../CriticalCase/CD/Rooting/RootIdentification.lean)). The metric clause of
  (7.7) takes the root-completion premise of l. 1210–1211. *Found by:* RDEF, RID, ID-r2, GRAPH-CD-Q3.
- **CD-I28 (l. 1197–1215).** The localization {J_X(x) ∈ [T⁻¹, T], …} is not measurable for the product σ-algebra on
  band functions (J_X evaluates F at the varying point x); the bound on |c_x| follows from continuity, not (6.12); Z^L =
  µ_X on a compact K needs the barrier on a neighbourhood of K; Proposition 5.1 is applied to the random,
  environment-dependent f_x although its proof bounds each fixed f; the random scale must be localized to a
  deterministic window. *Repair:* `RID2.jF`, `measurable_jF`, `ae_forall_restrict_eq_of_mem_barrier`,
  `lam_mem_window`, and an s-finite kernel for the Tonelli step. *Found by:* RID2, ROOT, P72.

**§8.**
- **CD-I29 (Lemmas 8.1 and 8.3, l. 1252–1258, 1371–1376).** Lemma 8.1 needs α small depending on ζ (64α^{1−ζ} < 1 and
  similar margins), which it does not say; "crossing (R, 2R) about z" is not defined at level j − 1.
  *Found by:* REUSE-G, GRAPH-CD-R8, GRAPH-CD-V4.

### 1.3 SIMPLER items

- **CD-S1 (statement).** Theorem 1.2 needs no relation between ξ and Q: it holds for every strong metric at
  (ξ, √(2d)), every ξ > 0, so the plateau convention is unnecessary. *Found by:* ST-CD, AUD-STCD-1, AUD-STCD-2.
- **CD-S2 (l. 108–117, Proposition 1.1 (iii)).** The critical crossing and connection moments cited from [11, Prop. 3.2],
  [10, Lemma 13.2] and [3, Lemma 2.1] follow from the strong axioms alone for every Q ≥ 0
  (`ConformalDimension.strong_metricTails_of_nonneg`). So the only critical-specific external input of Theorem 1.2 is
  the existence of the metric (README, "Non-vacuity"). *Found by:* AUD-STCD-1, CR-A, RCP.
- **CD-S3 (l. 880–913, the DRZ tail (6.3)).** The Ding–Roy–Zeitouni maximum tail is replaceable: on the barrier event a
  one-point tilt, the ballot bound and Hölder give V_n ≥ a₀ log n at every grid point for every a₀ < 1/(2γ_c)
  ([`Chaos/Grid.lean`](../../CriticalCase/Chaos/Grid.lean)). *Found by:* BP-C (S1), BP-CHAOS (S4), CH-GRID.
- **CD-S4 (l. 912–949, Lemma 6.1).** Oscillation in linear form by tilting and binning, with no density (6.6) and no
  height bound; visit counting without Brownian bridges (a Gaussian walk below a constant barrier,
  [`Prob/BarrierVisits.lean`](../../CriticalCase/Prob/BarrierVisits.lean)); no lower deficit bound and every large N in
  (6.7); (6.4) directly in cell-column form. *Found by:* BP-C (S2, S3), OSC, RW, VIS, SUM.
- **CD-S5 (l. 967–968, 1029–1031, 1202).** The perturbation clause of Proposition 6.2 is unused; "Lemma 6.1 also gives
  sup(H_t − Qt) < ∞" follows directly from the barrier. *Found by:* BP-C (S4), CH-CD, ROOT.
- **CD-S6 (Lemma 7.1).** The K₀/I₀ Laplace computation, the BES³ h-transform and Laplace inversion are unnecessary:
  with (7.4) as the definition, J₀ = 1/q with q exponential gives the J-marginal by a change of variables, and inverse
  Palm plus regeneration give N(M < L) = κL. *Found by:* BP-R (F2), PLAN-CD (S-1), R3a–R3d.
- **CD-S7 (§§3–4 at a = 0, spectral theory).** (3.10) needs no Dirichlet form, form domain or truncated semigroups
  (optional stopping of the ground-state supermartingale, reversibility and AM–GM; only "≤" in (3.9) is used); (4.1)
  needs neither the OU representation Y = Z₁² + Z₂² nor the Gaussian product inequality (3.4) (a fresh-start induction,
  every b < 1/2); (4.2) follows from (3.10) by exponential Markov; (4.10) follows from Khas'minskii's lemma; Lemma 4.2
  needs no Fourier–Sobolev expansion, exponential martingale inequality or randomization. *Found by:* BP-R (F3–F5), R4,
  R5, R6, R7, R8a.
- **CD-S8 (Propositions 4.4–4.6).** The past part of Proposition 4.4 needs no moments of M(0) and no stationarity (Lemma
  4.3 with one cell and a union bound); Proposition 4.6 needs no range event and gets a better rate; its measurability is
  handled by a measurable hull. *Found by:* R9, R10.
- **CD-S9 (§5.1).** The completion at 0 is automatic for the limit of the cut-off metrics; properness at a = 0 follows
  from scaling, the polynomial unit-scale tail and Brownian recurrence on a grid, with no envelope, marks or u-time
  ([`CD/Radial/EnvProper.lean`](../../CriticalCase/CD/Radial/EnvProper.lean)); root completion follows by domination
  once the rooted metric is D of the rooted field. *Found by:* RC, RCP, RCB, PLAN-CD-ENDGAME (S-PLAN-1).
- **CD-S10 ((7.7)–(7.8)).** In the white-noise realization the outer field and g(x + z) cancel, so f_x is deterministic
  and (7.8) holds with a deterministic radius. *Found by:* RID (S-RID-1).
- **CD-S11 (minor).** The residual-mark moments hold at every random time measurable in (W, Θ); mark stationarity is a
  pathwise identity; Laplace uniqueness needs no σ-finiteness; the clock bijection needs no ergodic theorem; P(B) is a
  pathwise integral; the separator diameter needs no convex hull; q′ = q₀ in §9. *Found by:* R12a, R2b, R2d, REUSE-F,
  REUSE-H, BP-A.

---

## 2. The works the paper cites

No flaw of a cited work was needed or found. What changed:

- **Existence of the critical metric.** CD cites [11, Theorem A] (d ≥ 3) and Ding–Gwynne [3] (d = 2) for the existence,
  finiteness and Euclidean topology of the critical metric (l. 100–106). The proof does not use existence, and it is
  not formalized: see the README's [non-vacuity section](README.md#non-vacuity-the-critical-metric-is-assumed-not-constructed).
- **Replaced citations.** The critical chaos foundations [13, 6, 7] (CD-G7), the Ding–Roy–Zeitouni maximum tail [5]
  (CD-S3), the critical moment inputs [10, Lemma 13.2], [11, Proposition 3.2], [3, Lemma 2.1] (CD-S2), and the Bessel,
  CIR and Feynman–Kac facts of CD §§3–4 and Lemma 7.1 (CD-S6, CD-S7) are proved here or bypassed.

---

## 3. Not listed

Findings about the project's own documents and interfaces, which are not flaws of CD:

- the universes and dimension hypotheses of internal plan statements (ruling CR17);
- a planned rooting statement that is false at s = 0 because Lean's `deriv` is 0 at the kink of s ↦ max(s, 0) (CR18);
- a planned rooted-metric identification whose cut-off took a junk value at the root and whose limit metrics needed an
  explicit Cauchy premise (CR19, CR27);
- planned critical mark interfaces that evaluated the covariant version L on fields outside its almost-sure class
  (CR21; GCR-R8b-1, GCR-R12a-1, GCR-RC-2) — the paper itself never evaluates L there;
- the interface between Propositions 5.1 and 7.2 in the original plan (CR23) and the re-plan that followed (CR26, CR28);
- a planned recipe for the constant of the rooted identification (CR29; ID, CCREP);
- blueprint items (the root-completion route A, the ball-mass application of the multiscale bound, the change of
  variables of the inverse Palm step, the CHAOS blueprint's independence and monotone-class steps, a headline text that
  did not elaborate) and plan-statement notes (unused hypotheses, constants, wrong library names in graph references).
