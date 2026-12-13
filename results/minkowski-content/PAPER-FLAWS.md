# Flaws found in the paper during the Lean formalization of the critical case

Paper (the same PDF as the subcritical case): *Almost sure Minkowski content for subcritical and critical exponential
metrics in every dimension*, PDF of 23 November 2026 (40 pages, SHA-256
`1b35f7559010596963b71777b3d35ebedf60adea35512030a90c0334c1aa6966`), called MK below. The companion paper *Conformal
dimension of subcritical and critical exponential metrics* is called CD.

This list covers only the critical case γ = √(2d); the subcritical findings are in the [guide](README.md). The critical
case of the companion paper has its own [list](../conformal-dimension-exponential-metrics/PAPER-FLAWS.md). The two
critical cases share the library [`CriticalCase/`](../../CriticalCase/) (the critical chaos and the probability tools).
**Line numbers** ("l.") are those of the plain-text extraction of the PDF used throughout the project (2,257 lines).

**Theorem 1.1 at γ = √(2d) was not found false as printed.** Several statements needed a missing hypothesis, a stated
order of choices or a precise reading, and the theorem is proved in a form at least as strong as printed (README,
"Statement conventions"). The falsities found during the project concerned the project's own planned intermediate
statements, not the paper (§3).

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

## 1. Theorem 1.1 at γ = √(2d)

### 1.1 GAPs

**MK-G1. The continuous version of the coarse fields (l. 158–163, 194; graph `MK:eq3.3#coarse-smooth-version`).** A
version of the coarse fields jointly continuous in scale and space (and smooth in x) is asserted without argument.
*Lean repair:* joint continuity is MinkowskiContent's `continuous_bandField`, which is all the final proof uses; the
smoothness clause was proved by Kolmogorov's criterion applied to the derivative fields, with no Sobolev embedding
*(development only; not used by the sealed theorem)*.
*Found by:* GRAPH-MK-R1A, PLAN-MK, SMV.

**MK-G2. Shrinking for every cube (l. 841–842; graph `MK:s6.2-m-adic#cube-carrier`).** Shrinking internal domains
are proved only for the m-adic descendants of [0, 1]^d and used for every translated and scaled cube.
*Lean repair:* deterministic: a small cube in a bounded region sits inside three times a dyadic root cube of comparable
size, and the unit-cube statement holds at every integer corner (`tendsto_iSup_desc_of_roots`, `shrinkAt_crit_of`,
[`MK/Crit/Shrink.lean`](../../CriticalCase/MK/Crit/Shrink.lean)). No scaling or Weyl bridge is needed.
*Found by:* graph SOURCE_GAP, KTH-2.

### 1.2 IMPRECISE items

**Statement (§1, §3, §10).**
- **MK-I1 (l. 57–60, Theorem 10.2 l. 1422–1426).** The "vague" limit concerns the signed measures (βt − X_t)A_t.
  *Repair:* convergence of ∫ φ (βt − X_t) dA_t to ∫ φ dM for every φ ∈ C_c, M positive and locally finite, as the
  anchor states. *Found by:* ST-MK (F1), AUD-STMK-1, AUD-STMK-2.
- **MK-I2 (Lemma 10.1, Theorem 10.2; l. 1347, 1393, 1419–1420, 1476–1489).** The limits are in continuous time, but no
  path regularity is given. *Repair:* t ↦ H^a_t(w) is continuous for every ω (h₀(0) = 0); a right-continuous
  submartingale that is Cauchy in L¹ converges almost surely
  ([`Prob/ContMart.lean`](../../CriticalCase/Prob/ContMart.lean)). *Found by:* ST-MK (F2), BP-CHAOS (I2), SV-A (F2),
  CH-L101, P-CT.
- **MK-I3 (l. 61–63 versus l. 28–35).** The measure is specified for h = X + f, while the theorem is about the
  normalized whole-space field; the coupling h = X + F appears only at l. 184–189 and 2245–2249. *Repair:* the theorem
  is stated for h̄ = X + F with µ_{h̄+f} = e^{γ(F+f)}M^crit_X. *Found by:* ST-MK (F3), AUD-STMK-1, AUD-STMK-2.
- **MK-I4 ((3.3), l. 50, 161).** Stationarity and scaling must be stated at the level of the white noise: the coarse
  fields are not functions of the distribution X, and §§6–7 use the coarse part of rescaled copies jointly with fine
  functionals. *Found by:* GRAPH-MK-R1A, SV-B (I5).
- **MK-I5 ((10.5); Theorem 10.2).** (10.5) as an identity of measures needs Borel tests, not vague convergence, for a
  compact set that lies under the barrier only on itself; which object is M_X (monotone limit of the ν^a or vague limit
  of the derivative densities) needs the barrier on every ball; the killed harmonic function y (l. 1379–1380) is
  asserted. *Repair:* `ae_tendsto_integral_mul_barDens`, [`Chaos/Exact.lean`](../../CriticalCase/Chaos/Exact.lean),
  `integral_mul_killedDens`. *Found by:* CH-EX (I1, I2), CH-L101, ROOT.

**§§5–9.**
- **MK-I6 (l. 474–479).** The choice of q must also satisfy q < 2Q/ξ, which Lemma 5.1 uses. *Found by:* SV-D (I1).
- **MK-I7 ((6.2), l. 568–649).** The base value G_{z₀} has no Hölder weight and needs a point of the box; the level-0
  increments have variance C diam(V)²; the Gaussian tilt is applied to functionals of uncountably many coordinates
  (barrier event, suprema), which needs continuous paths and countable dense sets
  (`OscTilt.lintegral_tilt_le`); the uniform Lipschitz bound on the band covariance is not in the libraries
  (`OscTilt.exists_abs_bandG_sub_le`); for a finite tuple the weights scale with 1/k. *Found by:* OT (I1–I3), GS.
- **MK-I8 (l. 757–761, 800–801, 804–805).** (6.6) for deterministic barriers is applied at the random barrier y + O
  inside a conditional expectation, which needs a freezing argument (repair: monotonicity in the barrier and rounding to
  integers, `lintegral_vtermG_le`); the survival constant depends on log m in the units used. Constants must be chosen
  before the white-noise space. *Found by:* KTH-1, KTH-2 (I1, I2), TT-2, SV-B (I6).
- **MK-I9 ((7.6), l. 1063–1072, 2098–2110; graph `MK:eq7.6#fixed-side-cubes`).** The fractional moments (7.6) are
  stated for unit cubes and used for cubes of other sides (the m^d children of side 1/m, profile-dependent radii).
  *Repair:* side ≤ 1 by scaling and Weyl comparison, side > 1 by scaling backwards with a level decomposition
  (`lintegral_cubeExcess_side_le_one`, `lintegral_cubeExcess_side_gt_one`, `fracHalfAt_crit_of`,
  [`MK/Crit/FixedSide.lean`](../../CriticalCase/MK/Crit/FixedSide.lean)). *Found by:* SV-A (F1), POS0, TT-2, graph.
- **MK-I10 (Lemma 8.1, l. 1023, 1057, 1063–1064).** The offset class needs an explicit L (here 6,
  `disjoint_thickening_tripleCube`); dilating to unit cubes can leave the class, and those offsets go through the
  larger-offset case. *Found by:* L81.
- **MK-I11 ((9.8) and Proposition 9.2, l. 1260–1309).** (9.8) is stated only for ϑ ≤ 1, but every pair is needed
  (`lip_abstract_frac`); ω ↦ A_ε(D_{X+g}) is never shown measurable (Proposition 9.2 in dominator form,
  `Prop92.aemeasurable_chiBar`). *Found by:* P92C.
- **MK-I12 (l. 869–871, TT-1).** The vertex-map limit uses continuity of the internal metric on C × C, which needs D
  to be a length metric (§4.1). *Found by:* TT-1.

**§§11–13.**
- **MK-I13 (Theorem 12.1, l. 1797–1801, 1855–1856).** "The sums are absolutely convergent": at δ = 0 the unkilled
  absolute sums have infinite mean (Σ t_n^{−1/2}), so absolute convergence holds only almost surely on E_a(K), where
  they equal the killed sums (`theorem12_1_abs_crit`). *Found by:* CO0 (F1), SV-C (I1), SV-A (F4).
- **MK-I14 (l. 1847–1850, 1884–1888).** The sampled Green bound misses an additive constant (C(1 + (a+A)/(ℓη)),
  `tsum_killedFun_le`); applying (11.3) needs T ≥ 1 and 1 < p < 3/2, so the Borel–Cantelli sequence is shifted
  (`windowB_real_le`). *Found by:* CO0 (F2, F3).
- **MK-I15 (minor).** (10.4) needs no "small increase of the barrier" for the strict barrier; "uniformly for S ≥ −1" in
  (11.8) is not needed and the window is [S, S + 1); the marks of §12 are jointly measurable in (t, x, ω) only through
  the jointly continuous coarse field; "nonempty cube" (l. 2045) should read "cube of positive side". *Found by:* BAR,
  OCC-0, CO-M, SV-A (F3).

### 1.3 SIMPLER items

- **MK-S1 (l. 40–41, 2250–2256).** "On compact sets" is unnecessary: closed- and open-ball counts sandwich each other for
  every set, so the open-ball limit holds on every bounded Borel continuity set. *Found by:* ST-MK (F4), AUD-STMK-1,
  AUD-STMK-2.
- **MK-S2 (l. 2245–2249).** In the white-noise form µ_{h̄+f} = e^{γ(F+f)}M^crit_X is the convention, so c_K = 1 with no
  identification step and no use of (10.7). *Found by:* SV-A (F5).
- **MK-S3 (§§4–5).** The percolation construction of §§4.1–4.2 is unnecessary (only E Z^{−s} < ∞ is used, from the
  across lower tails, valid for every Q ≥ 0); the exponent choice before Lemma 5.1 and Δ > 1 are regime-free.
  *Found by:* PLAN-MK, SV-D (S1–S3).
- **MK-S4 ((6.4), l. 696–718).** No stationarity, no hitting time τ_a and no scaling identity are needed for the barrier
  tail ([`Chaos/Barrier.lean`](../../CriticalCase/Chaos/Barrier.lean)). *Found by:* BAR (S1–S3).
- **MK-S5 (§6.2).** The root vertex needs no Gaussian tilt and one exponent α works throughout (6.6); under the critical
  tilt the endpoint weight f ≡ 1 is admissible directly. *Found by:* KTH-1, KTH-2 (S1).
- **MK-S6 (§7, l. 878–893).** The trimmed core, depth-first traversal and compactness limit of (7.4) can be replaced by a
  level-band packing with corner centres (radius 2ε instead of 4ε); (7.3) needs no separate (6.1) input. *Found by:*
  TT-1, TT-2.
- **MK-S7 (Lemma 8.1, l. 1048–1072).** One subdivision replaces the adjoined noise and the dilation for sides > 1, and an
  absorption ("the best constant B satisfies B ≤ B/2 + C₂") replaces the iteration. *Found by:* L81.
- **MK-S8 ((9.8), l. 1318–1327).** Explicit exponents with no "p close to P" and no Jensen step. *Found by:* P92C.
- **MK-S9 (§10).** The L² bound of Lemma 10.1 needs no Itô formula or stochastic Fubini (discrete decorrelation on a
  grid and the bound p⁺_r(a, z) ≤ (2πr)^{−1/2} 2az/r); A_t → 0 needs no additive-martingale theorem
  (A_t = ν^{a+1}_t − ν^a_t on the barrier event); the Borel identification needs only an L¹ approximation by C_c
  functions; (10.5) holds as measures for every compact set at once by barrier openness. *Found by:* BP-CHAOS (S2, S3,
  S5), PLAN-MK, CH-L101, CH-EX, CH-NU.
- **MK-S10 (§11, l. 1532–1564, 1595–1606, 1713–1714).** Lemma 11.1 at δ = 0 follows from the δ > 0 inequality by
  letting δ ↓ 0 (about 100 lines instead of the Fourier argument on Re s = 0,
  [`MK/Killed/Lemma111.lean`](../../CriticalCase/MK/Killed/Lemma111.lean)); the time sum needs neither unimodality nor
  the Gamma integral; conclusion (i) of (11.3) needs no Lemma 11.1, and the bounds hold for every T. *Found by:* KC-A,
  SV-C (S3), OCC-0, OCC-A, OCC-B.
- **MK-S11 (§§12–14).** (12.5) follows from the killed one-point bound; the cube assembly and the positivity c_ρ > 0 of
  §13 never use criticality; the internal-domain clauses of (13.9) and (14.1) follow deterministically from the ambient
  limit. *Found by:* CO0 (F4), CO-M, CUBE0, POS0, FIN.

---

## 2. The works the paper cites

No flaw of a cited work was needed or found. MK asserts no construction of the critical metric (l. 26–27), and the
proof does not use one; its existence is not formalized: see the README's
[non-vacuity section](README.md#non-vacuity-the-critical-metric-is-assumed-not-constructed). MK cites no external
theorem at criticality; the critical chaos is built from its own §10.

---

## 3. Not listed

Findings about the project's own documents and interfaces, which are not flaws of MK: the universes and dimension
hypotheses of internal plan statements (ruling CR17); blueprint items (the grid-chain lemma for the tree bound, the
CHAOS blueprint's independence and monotone-class steps) and plan-statement notes (unused hypotheses, constants, wrong
library names in graph references).
