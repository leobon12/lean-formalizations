# Flaws found in the paper during the Lean formalization

Paper: *Existence and uniqueness of positive-Q log-correlated metrics in dimension d ≥ 3*, PDF of 16 November 2026
(113 pages, SHA-256 `a3d47bb3eec92bfcef7b6b65ce8a184b976bc648f963c10a8b7c9cb01485f6f8`). **Line numbers** are those of
the plain-text extraction of that PDF used throughout the project (5,970 lines; §1 starts at line 88, §13 at 2731,
Appendix A at 5158, Appendix B at 5507). Page numbers are given where the workers recorded them.

**No statement of the paper was found false.** Every falsity proved in Lean during the project concerned a formal
restatement, usually one that quantified over every point, pair, level or radius where the paper quantifies over the
objects its proof selects. Those formalization defects are not listed here.

**Classes.**
- **GAP**: a step that the text asserts without an argument that covers it; a new argument was needed.
- **IMPRECISE**: a statement or step that needs a missing hypothesis, an explicit order of choices, a stated
  uniformity, a measurability argument or a precise reading, after which the paper's argument goes through.

The list collects the "Paper flaws" sections of the workers' reports (up to the seal of 11 December 2026) and the
findings of the audits, with duplicates merged. For each item: the lines, one sentence, the Lean repair (theorem or definition names), and the reports or
audits that recorded it (internal identifiers, kept for traceability). Items that the workers classified as SIMPLER
(a shorter route than the paper's) are not listed.

---

## 1. GAPs

**G1. Lemma 13.14, the all-point step (text 3463–3467, p. 65; used in Lemma 13.29, Proposition 13.31 at 4426–4428 and
Lemma 13.44 at 4993–5001).** "A union bound over O(L^{dn∗}) finest-grid chains gives the simultaneous all-point
assertion" omits the comparison of the chain centre's unit c_r e^{ξh_r(z)} with the units at the other points of the
cell at a density of levels, and for d ≥ 4 the paper's decoupling tool, Lemma 2.3, does not give it (the spheres
∂B(z, r) of the cell pass through the centre).
*Lean repair:* a dimension-free proof by Borell–TIS for sums of level suprema with the cross-scale covariance decay of
the field, then a union bound over sets of levels: `t13cdf_centreDenseField` (the statement `CentreDenseFieldInput`;
for d = 3 also the annular proof `centreDenseField_d3`), and for §13.12's unit-ratio window `t21r7w_unitRatioWindow`.
*Found by:* PR-SV-15, T13-CDF, PR-SV-21, T21-R7, T21-R7W, FABLE-D4 (which classes it IMPRECISE, a GAP under the
cubical-cell reading).

**G2. Lemma 13.14 read at level-dependent label sites (statement 3424–3427, proof 3463–3467; use at 4426–4428).** The
proof gives span-envelope bounds at a density of levels along the chain centred at one finest-grid point, while
Proposition 13.31 uses them on "outward annuli at each selected label", whose centres change with the level.
*Lean repair:* the per-centre route: each label reads its span through the chain of one fixed finest-grid centre near
the path point, with the dense unit comparison of G1 (`o9pcLabelEnv`, `t18F4_o11C7pc`).
*Found by:* O9-Pt; adopted after the audits AUD-KS-1 and AUD-KS-2.

**G3. The per-label occupation bound (Lemma 13.13, 3398–3422, pp. 63–64; used in Definition 13.20 at 3718–3721 and in
Lemma 13.28 at 4144–4147).** The paper uses an occupation bound with deterministic constants and a probability bound
at the scale of each label, but Lemma 13.13 is almost sure, has a random constant in absolute units, and holds only
away from the geodesic's endpoints.
*Lean repair:* the occupation bound proved at one label scale, in the label's unit, uniformly over labels by exact
covariance: `t18o17_F4O17C6In_holds`; the local window event used in the working predicate, `o17loc_occ_ae`.
*Found by:* O17C6-Occ, QAUDIT-9 §J7, AUD-J-2, AUD-K-2.

**G4. Lemma 13.23 and its use in Lemma 13.28 (4144–4148): the number of contact representatives.** "A deterministic
bound on the number of contact representatives at a fixed intrinsic access tolerance" is asserted without saying what
the representatives are, and compactness of the incoming-arm classes gives only a bound for each realization.
*Lean repair:* one representative for each successful annulus of the finite coarse clipped menu whose hole meets the
contacts, so the count is bounded by the menu's size: `o1ports_pre_of_charts`, `o1ports_chart_of_clip`.
*Found by:* O1-Ports.

**G5. Proposition 13.19's general restoration route (3678–3680; also 3971–3972).** The general restoration joins the
first and last gate contacts "through the full tree", but when every restoration buffer carries a nonpositive profile
(the convention that the weighted walls require) the discounted tree cannot lie in a buffer.
*Lean repair:* in d ≥ 3, a separate network joining the stubs and avoiding the core's finitely many arcs
(nonseparation in codimension two together with rectifiable connectivity of nonsingular points): `o1geo_exists_network`.
*Found by:* O1-Geo (confirming O1-CertS).

**G6. The annular template of the successful-annulus event (≈ 3823–3846, with Proposition 11.2).** Proposition
11.2's standard template is not concentric with the band in which Lemma 13.28 needs it, so one standard annulus cannot
witness that every arm crossing the band meets a connector.
*Lean repair:* finitely many small standard site shells centred on a grid covering the middle sphere of the band:
`o1ann_site_cover`.
*Found by:* O1-Ann.

**G7. The units of Theorem 11.1 (Theorem 11.1 at 2074; used from §12 on, 2155 onward).** Theorem 11.1 and Proposition
11.2 are proved in the stationary units b_t, but §12 and everything after use the pinned point median a_ε, and the
bounded comparison a_ε ≍ b_t is never stated.
*Lean repair:* the comparison from two scalar moment bounds at the reference geometry, transferring Theorem 11.1 and
Proposition 11.2 to the pinned field: `i06_holds_closed` (file `Interfaces/I06CloseTransfer.lean`).
*Found by:* XR-1 (XR-F01), IF-06, IF-07-c.

**G8. Local measurability of the retained cores in Lemma 13.14 (3424–3467; §13.12's uses).** The span recurrence
treats the retained core variables Y_k as measurable functions of the field near their annulus modulo constants, but
§§11–12 provide only their moments, and moments do not give this.
*Lean repair:* replace Y_k by the least admissible core cost of the actual local metric, which is dominated by Y_k and
is locally measurable: `localCoreExcess`, `exists_local_core_version`.
*Found by:* XR-1 (XR-F03), AUD-BP-3 (C3), PR-SV-15, T21-R2.

**G9. Lemma 13.28's amplification over a general family (4091–4143, pp. 77–78).** The hypothesis bounds the probability
of a strict witness under the laws of the given family, but the independent trials run at a smaller radius, whose
rescaled laws need not belong to the family; relative compactness of those laws gives no lower bound on the witness
probability.
*Lean repair:* the general-family statement is not used; Lemma 13.28 is proved in the form its application needs:
amplification at admissible trial radii transported by the fixed microscopic ratio (`s18_eventually_shifted_density`,
`t18pdaProfLevels`), with the uniformity across levels and centres obtained by the compactness route of Proposition
13.11 (`o1lim_closure`), with the persistence of the certificate in the limit (`o1persCoreClk_holds`) and Lemma
13.30's witnesses in finite-menu form at each shift (`o1witMenu_holds_trial`, from `o1witTrialB_holds`).
*Found by:* survey SV-18, XR-1 (XR-F04), AUD-BP-4 (F1).

**G10. Fresh inactive contacts after surgery (Theorem 13.46's proof, 5088–5106).** The proof asserts that the surviving
original arms of a hybrid path still yield an inactive restoration, which is more than the gate contract of §13.11
states for the tested path.
*Lean repair:* apply the §13.11 contract, which is universal over admissible paths, to the original path restricted
to the surviving chunk: `s21_fresh_inactive_contacts`.
*Found by:* survey SV-21, XR-1 (XR-F14), PR-SV-21.

**G11. Lemma 12.9 at centres whose annulus straddles a face of the constraint (2375–2389).** The universal limiting
connectors are proved for interior annuli; for annuli clipped by a face of a cube the statement is plausible but not
proved.
*Lean repair:* none needed: the proof of Theorem 1.2 reads labels only at distance ≥ ρ_m from the boundary of the
constraint, so this case is never used (the guard `ρg = min ρm (1/16)` in the transfer count).
*Found by:* T3-T21R5W2F (Finding A), R6-EnvGuard.

**G12. The capped witness of the marks event in the limit (Lemma 13.28's compactness route, 4111–4128).** The capped
witness that the event asks for (internal lower bounds at arbitrary points) is not closed under the convergence used
in the limit: such lower bounds do not survive epigraph limits, and a wall can vanish in the limit.
*Lean repair:* the buffered rational-menu witness of (13.22), with a finite menu and strict relaxations, which is closed
(`o1pers_wit_closed`); the global marks reach the limit through the regularity set. See also I-13.7.14.
*Found by:* O1-Pers (with the audit AUD-N, F3).

### Reported as GAP, later judged not to be a flaw of the paper

- **Non-interleaving of discounted visit intervals (Proposition 13.31, 4423–4428, 4441–4443).** Reported as a GAP by
  O11C7 (nothing stops a discounted output from visiting another selected label's window between two visits of its
  own). The audit AUD-KT-1 found that the paper needs no non-interleaving: (13.27) handles interleaving by chronological
  replacement (4433–4440, 4463–4470). The Lean route needs it only for its span event, and proves it with an escape
  shell (`escC7_holds`, `o11c7_nonInterleave`). See also I-13.7.19.
- **Carrier-free leaf contacts in Definition 13.24(2) (3876–3889).** Reported as a GAP by PR-SV-17; PR-SV-17-B2 found
  that the requirement came from the blueprint's wording, not the paper, whose deletions are closed intervals.
- **Exact non-strict working events of Lemma 13.26 (3990–4053).** Classified as a GAP of the blueprint's proof by
  AUD-BP-3 (C2); the paper's own measurability remark covers strict budgets. Recorded below as I-13.7.6.
- **Strict room for insertion persistence (Lemmas 13.23 and 13.25).** Tabulated as a GAP by O1-N47c (after the audit
  AUD-P). O1-InsP found that the paper does ask for strict reserves (3931, 3984–3986); what it leaves unsaid is where
  the room must sit. Recorded below as I-13.7.25.
- **Lemma 13.21's compactness against the formal arm class.** Reported as a GAP by O1-CoreI: the formal class with
  clocks up to ℓ₊ is closed only when ℓ₊ ≤ H (`o1c7UnitClassOK_iff`). O16C7-Clk and O1-FinalClk record that this is
  Lemma 13.21's own setting and that the proof only needs H large. Recorded below as I-13.7.28.

---

## 2. IMPRECISE items

Ordered by position in the paper. "Minor" marks items that only need a word changed.

### §1 and Definition 1.1 (lines 88–388)

- **I-1.1 (106–107, p. 3).** "Finite distance to another point" must read "to a distinct point", since D(x, x) = 0
  would otherwise make every point nonsingular. *Lean:* `Nonsingular` requires y ≠ x. *Found by:* AUD-S1, AUD-S2,
  AUD-ASM. Minor.
- **I-1.2 (Definition 1.1(iii), 95–96, 127).** "Integrating w against D-arclength" is not defined for D-continuous
  curves along which w∘P is not continuous (such curves can escape to Euclidean infinity for a lower-semicontinuous
  metric). *Lean:* weighted length by lower sums over partitions (`Metric/Weighted.lean`), with continuity of the
  metric-to-Euclidean identity derived from bounded balls (`continuous_val_of_bounded_balls`). *Found by:* AUD-S1,
  AUD-S2, V-0.
- **I-1.3 (Definition 1.1, "Borel rule").** The σ-algebra on distributions is not named. *Lean:* `BorelRule`
  (measurable into the epigraph space, for the σ-algebra of the pairings h ↦ h(φ)). *Found by:* AUD-S1.
- **I-1.4 (Definition 1.1(ii), "determined by g|_U").** The σ-algebra on internal metrics is not named; the intended
  reading is a measurable F with D_g(·,·;U) = F(g|_U) almost surely, simultaneously on U × U. *Lean:* the locality
  clause of `PreStrong`. *Found by:* AUD-S2.
- **I-1.5 (Theorem 1.2, 147).** "Normalized uniquely" holds up to almost sure equality on admissible inputs h + f,
  not as Borel rules on every distribution. *Lean:* `Normalized`, `WeylEquivalent`. *Found by:* AUD-S1 (and the
  statement drafts).
- **I-1.6 (Theorem 1.2, 155–157).** The limit of the normalized internal distance is not named; it is
  D_h(0, e₁; B₂(0)). *Lean:* `ReferenceConvergence`. *Found by:* AUD-S1. Minor.

### §2 (lines 389–661)

- **I-2.1 (after (2.2), line 208).** The increment-variance bounds give continuous versions of each derivative field,
  but not that these are the derivatives of the chosen version of g. *Lean:* continuous versions of the difference
  quotients as well, then `contDiff_of_continuous_coordinate_derivatives`. *Found by:* F-0.
- **I-2.2 (Lemma 2.1's proof, p. 5).** "The bound C u^{d−2} is integrable because d ≥ 3": d ≥ 2 suffices. *Found by:*
  AUD-S1. Minor.
- **I-2.3 (Lemma 2.4, 393–398; applied in Lemma 6.1, 1374–1378, 1429–1437).** Gaussian concentration is applied to
  functionals of the continuous versions H_k, X_n, which needs a realization of the fields as functions of countably
  many white-noise coordinates, covariant under Cameron–Martin shifts on a full-measure set; the lemma also leaves its
  tail, zero-Lipschitz and integrability conventions (and u > 0 in (2.11)) implicit. *Lean:* the coordinate realization
  (`GaussianLQG.GaussLp.ae_exists_joinN_mem`, file `Bridges/F0/CoordinateRealization.lean`); `s06_logF_sectional_lipschitz`. *Found by:* COORD-1, PR-SV-06, LIT-LEDGER, E-21.
- **I-2.4 ((2.12), line 402).** The display omits measurability and square integrability; the uses have them.
  *Lean:* `MemLp _ 2` hypotheses and extended-real sums. *Found by:* E-21, LIT-ES. Minor.
- **I-2.5 ((2.13), line 431).** "Uniform in deterministic centres in a compact set" understates what holds: by
  stationarity the constants are uniform over all centres. *Lean:* statements over every centre. *Found by:* E-21.
  Minor.
- **I-2.6 (Lemma 2.6, (2.15), 470–478).** The bound sup|H_t − X_t| = O_P(√(t+1)) is too weak for the moment transfers
  that use it; the proof gives the Gaussian tail P(sup ≥ A√(t+1) + s) ≤ Ce^{−cs²}, and for the indicator kernel the
  local suprema need a Hölder chaining bound. *Lean:* `i02_field_error`, `i04c_sharp_stationary_error`. *Found by:*
  IF-04-c, E-21.
- **I-2.7 (§2.3, finite-range counting and folding).** Finite-range dependence needs joint independence of separated
  finite families, not pairwise independence, and no global folding map is defined; reflected labels are not finite
  range on the whole lattice. *Lean:* the product-bound premise and orthant reflection by coordinatewise absolute
  values (`e23_reflected_bad_sites`). *Found by:* E-23, survey SV-02, AUD-BP-1.
- **I-2.8 (§2.4).** Three conventions are left implicit: the joint conditional law must factor into local kernels, the
  kernel cross estimate is needed in absolute value, and the anchored supremum bounds the oscillation by twice its
  threshold. *Lean:* `e24_conditional_label_independence`, `e24_actual_covariance_decay`, `e24_oscillation_of_sup`.
  *Found by:* E-24.
- **I-2.9 (Lemma 2.9, 596–648).** The lemma states at least half successes, but §13 uses any success fraction close
  to one, and Corollary 13.9 needs the coarse threshold M fixed before the fine parameter; the proof gives both.
  *Lean:* `e24_annular_density_prescribed`, `e24_many_good_annuli_every_point_prescribed`; the coarse-first export
  `annularMixedDensity_of_coarse_first`. *Found by:* DEP-0, E-24, PR-SV-14 (F1).
- **I-2.10 (Lemma 2.9's events, 596–615; used at 3218–3226 and 3398–3422).** The successful-annulus and shell-window
  events quantify over uncountably many arms, and their measurability (needed to bound their probability) is not
  argued. *Lean:* arms and connectors coded by speed-bounded parametrizations; the failure event is universally
  measurable and still local (O17-Loc's `o17loc_*` lemmas, used by `o17loc_occ_ae`). *Found by:* O17-Loc.
- **I-2.11 (Lemma 2.9, 596–625, as used for the retained annuli of Lemma 13.28's uniformity).** The condition
  |z_i − x| ≤ κ r_i with κ < a/8 has the right shape, but read at the labels of the retained annuli it puts the covered
  point at about ρ/4 from the centre, too far for the relaxed working sets of the limit menu to be disjoint. *Lean:* the
  labels are read one level up (the locality constant grows by 64, which Lemma 2.9 allows), giving κ = 1/32. *Found
  by:* O1-Dens, O1-Pers.
- **I-2.12 (Lemma 2.9, "every point of a fixed compact region … in every sufficiently large block").** Lemma 13.28's
  uniformity needs every point of space, every N and every scale at once, with one floor and one menu; a single window
  does not give that. *Lean:* the windows (t, 2t + n₀), t ∈ ℕ, with failure probabilities forming a geometric series,
  and the floor chosen by the first window that covers the point, N and the scale. *Found by:* O1-Dens.

### §§3–5 (lines 662–1351)

- **I-4.1 (Lemma 4.3, last sentence, 1015–1016 and 1031–1032).** "Any fixed shell template and any fixed
  mesh-to-shell size ratio" fails when the template's outer cube is larger than the stopping cube. *Lean:* the nested
  case with the same constant, `erase_bad_clusters_template`; only the (r, 2r) template is used later. *Found by:*
  PR-SV-04-B2.
- **I-4.2 (Lemma 4.5, 1116–1143).** The random good depth must be cutoff-dependent (M_n) unless a common coupling is
  built; the uniform tail of M_n suffices. *Found by:* survey SV-04, AUD-BP-1 (N7). Minor.
- **I-4.3 ((4.7)).** The fractional estimate is printed for point quantiles and is used for annuli. *Lean:* proved
  directly for annuli, based at cutoff n + 1. *Found by:* IF-03. Minor.
- **I-5.1 (§5, shell charging and (2.14)).** "Every subpath completing the shell" must allow either orientation; the
  fine scaling must hold at every translation, not only lattice sites; (2.14) holds only beyond a threshold depth, and
  depth zero is degenerate. *Lean:* `ShellChargeBound` with both orientations. *Found by:* PR-SV-05, PR-SV-05-B.
  Minor.

### §§6–7 (lines 1352–1646)

- **I-6.1 (Lemma 2.7 at cutoff 0, in §6).** For the sharp model at n = 0 the band is empty; every use is asymptotic.
  *Lean:* `s06_sqrt_bound_all_of_pos`. *Found by:* PR-SV-06. Minor.
- **I-7.1 (Proposition 7.4, 1617).** "Take a record N of A_i/C_i": the identity A_N = R_N C_N holds only for records
  with ratio > 1. *Lean:* `exists_actual_record`. *Found by:* PR-SV-07-B.
- **I-7.2 (Proposition 7.4, 1621–1622).** The constant in "A_j/C_j ≥ c R_N" is implicit (and χ − η may have either
  sign), and "relabel these j as n" needs a strictly increasing subsequence because minimizing indices can coincide.
  *Lean:* the explicit constant c∗ = H_M⁻¹ 2^{−|a|M}; `Nat.exists_strictMono_subsequence`. *Found by:* PR-SV-07-B.
- **I-7.3 (Lemma 7.5, 1630–1641).** The buffered ball lies in B₂ only for k ≥ k₀, and the bound
  C|x−y|^p 2^{(p−κ)n} ≤ C|x−y|^{min(p,κ)} needs a case split on the sign of p − κ. *Lean:*
  `bridge_power_below_cutoff`. *Found by:* PR-SV-07-B. Minor.
- **I-7.4 (§7, endpoint repair and terminal factor; line 1143).** The endpoint estimate mixes the convolution coarse
  field with the tilted estimate (4.13) stated for the sharp field, and the terminal factor needs
  sup|X_n − H_n| = o(n) in probability. *Lean:* Cauchy–Schwarz route without independence (rate 1 − pξ², still > χ).
  *Found by:* PR-SV-07.

### §8 and the faces of cubes (lines 1647–1756; (13.1) at 2755–2770)

- **I-8.1 (Lemma 8.1).** Every visited shell must be completed by the arm, which needs an outer shell radius below
  half the coordinate buffer. *Found by:* PR-SV-08. Minor.
- **I-8.2 (Proposition 8.2, "attached to that same core").** An arm already passing through the core has a degenerate
  attaching path. *Lean:* attachments as presentations with a target point, `s08_finiteFamily_network`. *Found by:*
  PR-SV-08-B.
- **I-8.3 (Proposition 8.2's conclusion).** The statement attaches arms to the core's trace, while its later use
  needs attachment to a vertex from a deterministic finite set chosen before the cutoff, which the proof gives. *Found
  by:* T08-VX.
- **I-8.4 (ambient-face reduction, 1736–1752).** The d enlargements of the obstacle compound and the condition must be
  imposed at the final size; the fold must be taken about the inward grid boundary (its diameter factor is exactly 2);
  the boundary depends on the level, so reflected labels at reflected sites break the cross-level step; and the
  fallback connectivity needs two grid vertices and an anchor outside the inner cube. *Lean:* `ambientFaceReduction`,
  `inwardFold_diameter`, `s08_inward_reflected_bad_sites`. *Found by:* PR-SV-08-B, PR-SV-08.
- **I-8.5 ((13.1) "in the closed exterior of a cube … uniform near faces and corners", 2765–2766, with 1736–1752).**
  Near an edge or corner of the inner cube the exterior is a union of half-spaces, not an orthant, so folding is not a
  retraction and an arm can run along a face. *Lean:* attachment inside the half-space containing the arm's band
  point, routes in one half-space at a time joined in the overlap orthant, with test margin 0 at the faces
  (witness of the obstruction: `s08_nearFace_reflex`). *Found by:* P2-NearFace, QAUDIT-9 §F1.2, P2b0-Margin0,
  P2c-MultiFace.
- **I-8.6 ((13.1) at real cutoffs and on the pinned field).** (13.1) at real cutoffs needs §8's template bounds
  uniformly over templates dilated by a factor in [1, 2], and the passage to the pinned field needs Proposition 8.2's
  explicit dependence on L. *Lean:* a finite grid of dilated templates; the explicit-depth form
  `s08ofd_orthCoreExcess_actual`. *Found by:* P1-T131MBridge, P2a2-OneFaceDil.
- **I-8.7 ((13.1) over clipped templates; Lemma 13.43's arms).** (13.1) is stated for "a fixed annular template",
  while Lemma 13.43 uses a continuum of templates clipped by the constraint, with the connector inside the constraint,
  and a 2:1 patch crossing needs its own template. *Lean:* the statement `T21UnitClippedCoreMoments` for every clip,
  by domination by finitely many rational orthant-clipped templates, with scale fixed by covariance
  (`t21r4_core_ae_eq`). *Found by:* T21-R4, T13-1M, S19-SV132.

### §9 (lines 1757–1969)

- **I-9.1 ((9.3) and Lemma 9.1).** (9.3) is stated for a crossing path but applied to the core of the cell net (a
  union of paths), and Lemma 9.1 is applied "at scale 2^{−K}" without separating coarse from fine depths. *Lean:*
  `exists_lfppPath_le_mass`; the barrier split `t092ii_barrier_le`. *Found by:* T09-2ii.
- **I-9.2 (line 1961).** The coarse energy is written C(K + λ²); Lemma 6.1 gives C(K + 1 + λ²). Both are ≤ Cu.
  *Found by:* PR-SV-09-B. Minor.
- **I-9.3 ((9.14)).** The pointwise error suppressed in (9.14) must be made explicit; the near-minimizer is not an exact
  minimizer. *Found by:* survey SV-09. Minor.

### §§10–11 (lines 1970–2153)

- **I-10.1 (§10's tail input).** The Gaussian tail exp(−c(log T)²) of the bounded-depth coarse infimum comes from Lemma
  2.4 applied to the supremum with its mean bounded by Lemma 2.5(1), not from Lemma 2.5 alone. *Found by:* PR-SV-10.
- **I-10.2 (§10, constants and choices).** The counting condition fixes p₀ independently of k₀ (either order works);
  the mean and deviation bounds need g = τ/4 − ε explicitly with a floor inequality; cores carry an edge budget rather
  than the union mass of (6.2); (5.1) at real cutoffs needs translation invariance at real cutoffs. *Lean:*
  `s10b2_fieldTranslation_real`. *Found by:* PR-SV-10, PR-SV-10-B2, XR-1 (XR-F11). Minor.
- **I-11.1 (Theorem 11.1(3), "some β > 0").** The proof gives one β for all domains, which should be stated before the
  geometry; point moments transfer from stationary to pinned units only at half the order. *Found by:* IF-06. Minor.
- **I-11.2 (Proposition 11.2, 2139).** "Every actual edge path stays in V": when the core is given by internal-distance
  budgets, realizing edges in an open buffer needs slack, since the infimum need not be attained. *Found by:* IF-07-c.
  Minor.
- **I-11.3 ((11.2) versus (12.1)).** (11.2) has no separation-versus-cutoff qualifier, while (12.1) uses cutoffs below
  the separation. *Found by:* AUD-ASM. Minor.

### §12 (lines 2154–2730)

- **I-12.1 (2155).** The introduction to §12 cites "Lemma 11.2"; the result is Proposition 11.2 (2123). *Found by:*
  DEP-0, GLOSS. Typo.
- **I-12.2 (Proposition 12.7, 2332).** Nonemptiness of the nonsingular set, implicit in "one component", is stated
  neither here nor in Theorem 1.2; it follows from (12.4) or Corollary 12.12. *Lean:* `OneCompleteGeodesicComponent`
  includes nonemptiness. *Found by:* IF-16. Minor.
- **I-12.3 (Lemma 12.9's "wider test band"; Lemma 12.10, 2397).** The two bands must be explicit (prelimit events on
  one, limiting arms on the other), and Lemma 12.10 must handle reversed crossings and T < 0 with one C₀ and radii
  chosen before the tested path. *Lean:* `B_annularDensityInput_mono`, `B_band_mono`. *Found by:* PR-SV-11-B.
- **I-12.4 (§12's limit passage of clipped cores, 2380–2395).** A recovered prelimit arm starts only near the hole and
  ends only near the outer set, so the prelimit cores must be taken with buffered hole and outer sets, with the buffer
  shrinking independently of the recovery index; limit connectors then lie in K itself. *Lean:*
  `t131m_localCoreExcess_le_liminf`, `t131m_networkConnection_limit_var`. *Found by:* T13-1M.
- **I-12.5 (Corollary 12.12's proof, 2452–2455, and the transfers between couplings).** "Adding these coordinates
  does not change the already constructed metric" holds in law jointly with h, not pathwise, and almost sure
  properties (completeness, geodesics, bounded balls) move between couplings only once they are shown to be
  measurable. *Lean:* `xfer_projection_law`, `xfer_canonical_ae`, `ae_map_of_ae_comp_standardBorel`,
  `i16_ae_of_enhanced`. *Found by:* XFER-1, IF-16, IF-10.
- **I-12.6 (Lemma 12.14, 2520).** "Total length at most H s_r" cannot always be realized by paths, because intrinsic
  infima in open sets need not be attained. *Lean:* the event on intrinsic costs, with paths of length < H′s_r for
  every H′ > H (`anchoredCore_paths`, in a development file that the final proof does not use). *Found by:*
  PR-SV-12.
- **I-12.7 (Propositions 12.16 and 12.18, 2576–2617, 2659).** The exact prelimit Weyl identity
  D^ε_{h+f}(·,·;V) = (e^{ξ f∗ρ_ε}·D^ε_h)^V is used without proof. *Lean:*
  `normalizedApproximation_weighted_internal`. *Found by:* PR-SV-12.
- **I-12.8 (Lemma 12.14, 2541–2543, "They therefore satisfy the same fine-noise annular density argument").** The
  clipped events depend on the placement through the clip, so the density argument is applied to a different event
  family at each placement; the menu size is uniform only because Lemma 2.9's constants depend on (d, a, b) and the
  marginal budget alone, not on the family, which is not said. *Lean:* `o1clip_denseUnif`. *Found by:* O1-Clip.
- **I-12.9 (Lemma 12.14, "clipped crossing at least a s r").** For the all-arm connector the unclipped middle-shell
  crossing bound suffices (every clipped curve is a curve), so no separate clipped-crossing estimate is needed.
  *Found by:* O1-Clip. Minor.

### §13.1 and the standing estimates (lines 2731–2856)

- **I-13.1.1 (raw constants c_r, 2738; (13.2)).** "The raw scale constants c_r" of a canonical assignment are never
  defined; three readings are possible, all within a constant factor of each other uniformly in r. *Lean:*
  `t18pdcr_profile_comparable`. *Found by:* D3c-Ratio, D3c-hlo.
- **I-13.1.2 ((13.1) for a second metric; the normalizer of Proposition 13.11).** Lemma 13.29 needs D's cores in the
  profile of E, which (13.1) does not state, and the normalizer c_r must be chosen independently of the centre for
  (13.1) to be uniform in z. *Lean:* `t13acm_ratio_le_profile`, `t13acm_canonical_affine_lim`. *Found by:* T13-ACM.
- **I-13.1.3 (§13 consequence 4, 2767–2768; used in Lemma 13.36, 4639–4640).** "Deterministic-point distances in fixed
  buffered shapes have some positive moment" does not state the uniformity over radius and centre that Lemma 13.36
  needs. *Lean:* exact covariance reduces it to one configuration, `s19sv133_transport`. *Found by:* S19-SV133.
- **I-13.1.4 (Lemma 13.2's proof, 2829–2853).** Fine-label locality needs a measurable local version of the crossing;
  "every macroscopic crossing traverses a good microscopic shell" holds only after masking and removing a null set;
  the shell bound holds below a random separation threshold, so compact separation is also needed; the tail "T ≥ e^e"
  holds above a deterministic cutoff. *Lean:* `shifted_cross_local_version`, `goodShell_lowerBound`,
  `compact_inverseHolder_of_local`, `loglog_tail_of_eventual`. *Found by:* PR-SV-13, PR-SV-13-B, survey SV-13,
  AUD-BP-3.
- **I-13.1.5 (Lemma 13.2, 2818–2822, against Proposition 13.40, 4786–4788).** Lemma 13.2 is stated in the strong unit
  r^{ξQ}e^{ξh_r(z)}, while Proposition 13.40 calls the unit s_r(w), defined at 2740 for canonical assignments with
  raw constants. *Repair:* read Proposition 13.40 for a strong E, as its use requires. *Found by:* S20-InvMom. Minor.
- **I-13.1.6 (13.4, 2857–2900).** The abstract router's proof uses geodesics and lower semicontinuity, which its
  displayed statement does not restate. *Found by:* DEP-0. Minor.

### §13.2 (lines 2857–3240)

- **I-13.2.1 (3231–3236, the profile dichotomy).** The quantifier argument is compressed: δ must be fixed before j, so
  that the mixed-event constants do not depend on j. *Found by:* survey SV-14, AUD-BP-3.
- **I-13.2.2 (Lemmas 13.5 and 13.7; Proposition 13.8, 3126).** Lemma 13.5's charging uses the arm's own arclength
  parametrization; Lemma 13.7's core joins the realized representatives, not every menu point; Proposition 13.8's
  constants require the depth thresholds to be chosen before the annulus data. *Lean:* `RectArm.exists_arclength`,
  `mixed_connector_of_pair`, `polynomial_full_coarse_all_cells_probability_uniform`. *Found by:* PR-SV-14.
- **I-13.2.3 (Corollary 13.9 for conditional replicas).** Comparing two conditional replicas needs the fine blocks of
  the pair to be independent, which independence within one sample does not give. *Lean:* `replica_iIndepFun_blocks`.
  *Found by:* PR-SV-14.

### §§13.3–13.4 (lines 3241–3480)

- **I-13.3.1 (Proposition 13.10, 3299–3307).** "Resample the i-th cell and reconstruct" needs a metric realizing the
  resampled array whose coupling with D has the right marginals. *Lean:* `exists_resampling_coupling`. *Found by:*
  PR-SV-15.
- **I-13.3.2 (Proposition 13.11's proof, 3335–3342).** "These diagonal LFPP pairs have exactly the same subsequential
  limits as the original pairs" is a statement about laws, while the use needs the members to converge on one field
  to a rule evaluated at that field. *Lean:* `o1lim_closure_code`, `o1lim_identify`. *Found by:* O1-Lim.
- **I-13.3.3 (Lemma 13.13).** The interior estimate needs the endpoints outside B_{c√r} with explicit c and r.
  *Lean:* `interior_span_power_law`. *Found by:* PR-SV-15. Minor.
- **I-13.3.4 (Lemma 13.14, statement, 3424–3427).** "At every point" must read "at every point of a buffered geodesic
  with clearance from the constraint boundary and length at most a fixed multiple of the unit", which is how Lemmas
  13.29 and 13.44 use it (clearance is supplied implicitly by buffered witnesses, as at 4316). *Lean:* the capped
  envelope `i11_cappedSpanEnvelope_of_denseField`. *Found by:* T15-CONV, FABLE-D4, O9-Pt (which classes it a GAP).
- **I-13.3.5 (Lemma 13.14, "uniform in law and R after normalization"; Lemma 13.29).** For a canonical rule that is
  not yet covariant, the normalizing scalars of different rescalings agree only up to (13.2), so a multi-scale window
  at radius R does not reduce exactly to radius one. *Repair:* uniformity over the rescaled canonical family and over
  profiles obeying (13.2). *Found by:* IF-11.
- **I-13.3.6 (Lemma 13.14's proof, 3462–3463; Proposition 13.31, 4412–4414, 4426–4428).** "All these annular arms and
  cores are untouched": the arms of a geodesic crossing a shell may enter the hole, where the discount sits, so
  "annular arms" must mean the crossing pieces inside the closed annulus. *Lean:* `S15.constrained_core_shell_ann`,
  `t18sd_allArm_weighted`. *Found by:* L3-Span, L3b-Annular.
- **I-13.3.7 (Lemma 13.14 re-run at coefficient q, order of constants).** The site envelope's cap grows as the
  connector coefficient decreases, so A_H must be chosen after the coefficient, the core moments and the unit-ratio
  constant. *Lean:* `s21_chain_drift_of_b`. *Found by:* PR-SV-21.
- **I-13.3.8 (Lemma 13.14's density, 4414 and 4426–4428).** The chain estimate holds only at a density of levels, so
  "Lemma 13.14 bounds every discounted output's local span" holds only at labels whose level is a span-envelope level
  of their chain centre; the selection must keep this. *Found by:* O9-F4, R8-F4Final.
- **I-13.3.9 (sphere averages).** The unit-ratio window uses continuity of the sphere averages for every realization;
  the paper takes almost sure continuity for granted. *Found by:* T21-R7W. Minor.

### §§13.5–13.6 (lines 3481–3686)

- **I-13.5.1 (Lemma 13.17, 3577–3580).** The last-contact argument gives a mark contact in [0, α), not (0, α).
  *Lean:* `s16_nonsingular_to_rational_connected`. *Found by:* PR-SV-16.
- **I-13.5.2 (3614, stubs "before every branch and mark").** The core must be disjoint from the stubs while the ports
  need cheap access to it; these sit at two different split points, so the frame must be split twice. *Lean:*
  `s16_exists_signed_frameT`. *Found by:* S16-Exp.
- **I-13.5.3 (Proposition 13.19's star hypothesis).** The statement fixes a star T, but the proof needs its stub budget
  chosen after ε₀; the star is rebuilt from the same ports and marks. *Found by:* PR-SV-16.
- **I-13.5.4 (Proposition 13.19, 3646–3651).** "Choose w₀ ∈ [1, B], equal to B on all wall slabs and to one near F"
  conflicts on the tree's crossings of the walls (the proof uses "w = B on every wall outside its holes", 3656); and
  "N ⊂ L_in ∪ ⋃H_i" lets the discount tube enter the leaf holes. *Lean:* w₀ = B on each slab minus its hole; the tube
  kept in {q < r₀} (`o1geoLeafK`). *Found by:* O1-Geo.
- **I-13.5.5 (Proposition 13.19, wall thickness).** Once buffers carry nonpositive profiles, the insertion's access
  crosses the outer wall at weight ≥ 1, which forces a thin wall (a_wall < a/4) and B chosen after it. *Lean:*
  `o1geo_exists_cert_conv_auto`. *Found by:* O1-Cert, O1-Geo.
- **I-13.5.6 (Proposition 13.19(1), 3608–3610, 3653–3655, 3814–3818).** "Eligible pair of original collector
  contacts" is defined only implicitly, in three places; a per-realization statement must name the first-entrance and
  last-exit collector contacts with exterior arms. *Found by:* T18-PDc, T18-PDc2, D3b-Profiles.
- **I-13.5.7 (Proposition 13.19(2), last paragraph).** "Other perturbations supported in disjoint working regions do
  not affect these conclusions" needs the active interval and its shortcut inside U ∩ W, not merely U. *Found by:*
  PR-SV-16, PR-SV-16-B.
- **I-13.5.8 (Proposition 13.19(2)–(3), "all positive-discount visits can be deleted").** The deletion endpoints may
  lie in the carrier and remain as join points; "deleted" should read "covered by the closed paid original
  intervals". *Lean:* `S16BOriginalLedger.Covers`. *Found by:* PR-SV-16-B.
- **I-13.5.9 (Proposition 13.19's proof, 3660; with Definition 13.20).** "Every newly exposed first or last collector
  contact still has an original exterior arm" holds because the exposing gap reaches beyond the collar's outer level
  (to the path start or to a separated label's window), which is not said. *Found by:* O5-F4. Not a GAP.
- **I-13.5.10 ((13.27), chronological processing).** A newly exposed first contact may be a re-entrance after an
  interleaving collector; Proposition 13.19(1) covers this only implicitly. *Found by:* R2-PDd. Minor.
- **I-13.5.11 (Lemma 13.16, 3492).** The lemma assumes a rational cubical collector V, but the placements used in
  Lemma 13.28 have real centres. *Lean:* work in the field shifted by the centre (same law), round label centres to the
  rational grid, and move the events back by translation covariance at all rational centres at once
  (`o1pend_ev_shift`). *Found by:* O1-Pend.
- **I-13.5.12 (Lemma 13.16, 3533–3535, "every eligible closed-exterior germ crosses arbitrarily small successful
  clipped annuli").** Annular density bounds one window in probability; arbitrarily small scales almost surely and
  simultaneously for all contacts needs a Borel–Cantelli step across windows, with density constants uniform in the
  event family. *Lean:* `o1clip_denseUnif` and a summable series of window failures. *Found by:* O1-Pend.
- **I-13.5.13 (Lemma 13.16, 3535, "If its initial arm has length ℓ, the lower crossing gives s_r ≤ ℓ/a").** The
  crossing bound applies only if the arm leaves the annulus's outer cube; the short injective arm must be fixed first
  (`s16_exists_short_initial_subarc`) and the annulus scale chosen below 1/400 of its displacement. *Found by:* O1-Pend.

### §13.7 to Lemma 13.26 (lines 3687–4053)

- **I-13.7.1 (Definition 13.20, 3717–3730; Lemma 13.28, 4144–4147).** "Constants are fixed on a common high-probability
  environmental event": the moduli of (13.16) are not uniform over labels in the label's unit, the first modulus is
  almost sure with a random constant (a quantile uniform over canonical rules is needed), and no source is given for
  the clock ceiling ℓ₊. *Repair:* the environment is per label, part of the working predicate; ℓ₊ comes from Lemma
  13.14's span clause at the label. *Lean:* `T18ClockClauseC7` (fed by `c7r_spanC7R_holds`); the lower barriers
  with a uniform quantile (O2W-Marginal). *Found by:* QAUDIT-9 §H5 and §I9, O2-F4, O2W-Marginal, F4-Arms, O5C7,
  G4-Gate.
- **I-13.7.2 (Definition 13.20's buffers, 3693).** "All metrics are restricted to fixed open buffers when locality is at
  issue" does not say which buffer; cubical shells have Euclidean extent √d times their radius. *Found by:* O3-F4.
- **I-13.7.3 (Lemma 13.26, 4049–4051: "all the data lie in the specified annular buffer").** Every metric quantity
  must be an internal distance of the buffer, and the events are local only modulo the additive constant of the field.
  *Lean:* `e24_crossing_iff_internal`, `o3c7_cross_iff_rec`, `t18wl_rec_eq_scale_ae`. *Found by:* O3C7, O3-F4, T18-WL.
- **I-13.7.4 (Lemma 13.26).** Its measurability argument uses the Euclidean continuity of the metric (bounded metric
  balls) without stating it. *Found by:* T18-WL.
- **I-13.7.5 (Lemma 13.26, 4040–4045).** The rational enlargement "within retained original pieces" does not say why
  the cost stays continuous on the assembled curve. *Lean:* `localRectifiableIn_hybridAssembled`. *Found by:*
  PR-SV-17-B.
- **I-13.7.6 (Lemma 13.26 and the remark at 4033–4034; Lemma 13.22(3), 4157–4166).** The equivalence of an infimum
  below the budget with a connection below the budget covers strict budgets only, while the restoration and annulus
  clauses are non-strict; and the measurability of the annulus success events and of "some finite certificate
  exists", needed to form the coupling that keeps success bits, is never treated. *Lean:* strict/local sufficient
  events; attainment on compact constraints (`o17loc_csi_attained`, `o17loc_conn_attained`); coupling up to null sets
  (`o1lim_coupling_of_ae`); `o1annmeas_holds`. *Found by:* AUD-BP-3 (C2), PR-SV-17, PR-SV-17-B, O1-AnnMeas, O1-Meas,
  O1-Lim, O1-Place.
- **I-13.7.7 (Definition 13.24(3)).** The cut lower test must be stated between the two compact cut neighbourhoods,
  not between the metric-dependent contact sets. *Found by:* PR-SV-17.
- **I-13.7.8 (4024, "merge touching deletion intervals"; weighted evaluation).** With disjoint gate buffers the merge is
  never needed; the weighted evaluations need bounded regions (compact closures). *Found by:* PR-SV-17-B2. Minor.
- **I-13.7.25 (Lemma 13.25, 3931 and 3984–3986; Lemma 13.23; persistence in Lemma 13.28).** The paper asks for a
  certificate "with strict reserve" and ports at tolerance η, but does not say that the room is needed in the insertion
  routes themselves (weighted access cost and tree length strictly below budget, in open buffers): the certificate's
  reserves alone are not enough, and Lemma 13.23 budgets the inserted path non-strictly. The persisting certificate
  also needs finite rational anchors, room κ in every lower test, and comparison constants fixed by the original
  pair. *Lean:* the limit's insertion datum is the finite rational port menu with strict budget and open buffers
  (`O1InsPData`); the construction leaves the room. *Found by:* O1-InsP, O1-CoreI, O1-Pers, O1-N47c (after AUD-P and
  AUD-N F4).
- **I-13.7.26 (Lemma 13.23, 3858–3866, the arm piece inside a chart).** "Access cost < η" omits the approximant arm's
  own segment from the contact to the gate, which costs up to C·L_occ and is bounded only by the occupation clause in
  box form. *Lean:* the budget λ_O(C·L_occ + δ₀) + λ_R·L_r < η₀, with chart boxes small enough. *Found by:* O1-InsP.
- **I-13.7.27 (Lemma 13.23, 3858–3860, covering).** Late approximant contacts fall into the limit's retained holes only
  because the eligible class is compact and eligibility is closed under the joint convergence (Lemma 13.21); for
  general arm data this fails. *Lean:* the datum carries a compact constraint and closed code classes;
  `o1insP_cover`. *Found by:* O1-InsP (after AUD-P).
- **I-13.7.28 (Lemma 13.21 and the occupation clause of Definition 13.20).** The arm class is compact only when the
  clock ceiling does not exceed H: read with δ up to 1 and a non-strict bound, the occupation clause loses closedness
  at δ = 1 when the clock exceeds H. *Lean:* `o1c7UnitClassOK_iff`; the proof uses the restriction ℓ₊ ≤ H, which holds
  for H large. *Found by:* O1-CoreI, O16C7-Clk, O1-FinalClk.

### §13.7, Lemma 13.27 to Proposition 13.31 (lines 4055–4512)

- **I-13.7.9 (Lemma 13.28, 4137–4139 and 4164–4166).** The thresholds and the general restoration bound are called
  "uniform", but they depend on the fixed microscopic ratio chosen in the proof. *Lean:* thresholds after the ratio,
  `o1certs_scale`, `o1certs_mark_scale_rec`. *Found by:* O1-Cert, O1-CertS, O1-Box, G4-Gate.
- **I-13.7.10 (Lemma 13.28, 4164).** "The minimum insertion gain over the finite prefix" conflicts with Proposition
  13.19, which takes the insertion charge as an input fixed with the access cost (3609–3610); the gain should be read
  as each template's realized gain. *Found by:* O1-CertS.
- **I-13.7.11 (Lemma 13.28's order of choices, 4136–4147).** The number of trials must be at least the representative
  bound N of the quantitative event, which is fixed in a later paragraph; the order is: failure level, quantitative
  event, number of trials ≥ N, L, microscopic ratio. The access arcs must carry weight ≤ 1, so that the tolerance does
  not depend on the wall weight. *Found by:* O1-Geo, O1-Asm3.
- **I-13.7.12 (Lemma 13.28, 4157–4158, "using only part of the strict reserves").** The perturbation needs the reserves
  at profile error 2κ, not κ, and a carrier margin. *Lean:* `o1robust_certAt`. *Found by:* O1-Geo.
- **I-13.7.13 (Lemma 13.28 and Proposition 13.31, the general restoration bound; 3688–3692, 4443–4445, 4466–4476).**
  The statements do not say at which field the "original E" costs the restoration; it must be E at the field where the
  event is evaluated (h + f_Z in the shifted count), which removes the factor e^{ξ f_b} that appears otherwise. *Lean:*
  O6C7r's transfer of the certificate's clause to E(h + f_Z). *Found by:* QAUDIT-9 §L3, O6C7r, O14C7, L2-Transport,
  O6-F4.
- **I-13.7.14 (Lemma 13.27's index, 4164–4166; marks in the limit, 4111–4119, 4159).** The countable index must include
  the deterministic margin κ, and the limit construction needs closedness of the marks event under enhanced
  convergence. *Lean:* `o1unif_good_mono`, `o1unif_finite_prefix`. *Found by:* O1-Unif.
- **I-13.7.15 (Lemma 13.28's proof, 4142–4143).** "The fixed microscopic ratio … preserves their positive density": the
  exact fraction 3/4 is not preserved (a density-3/4 set need not have that density in every window), only any θ < 3/4.
  *Lean:* `s18_eventually_shifted_density`, `s18_optimal_constants_equal`. *Found by:* PR-SV-18-B, IF-11.
- **I-13.7.16 (the polynomial-menu paragraph, 4235–4242).** "Attach each eligible contact to a rational core vertex":
  "eligible" is not defined there, Lemma 13.13's occupation holds only away from the endpoints, and the vertex
  attachment is taken from Proposition 11.2 implicitly. *Repair:* state it for points of a geodesic parent at distance
  ≥ c r from both endpoints. *Lean:* `t08ga_retained_attach`. *Found by:* T08-PA, T08-GA.
- **I-13.7.17 (Proposition 13.31's proof, 4392).** "Let 0 < c∗ ≤ C be the optimal deterministic constants": they are
  ordered only if D is not almost surely degenerate. *Lean:* `i11_nondeg`. *Found by:* IF-11.
- **I-13.7.18 (Proposition 13.31, 4402–4404).** The label's sphere "inside its annular support's inner hole" is realized
  the other way round (support inside the ball, sphere outside), and the macro unit sphere is not outside every
  microscopic support within the window; take it at radius 2R. *Found by:* QAUDIT-9 §H5 and §J, D4-Ledger,
  D4-LedgerC4.
- **I-13.7.19 (Proposition 13.31, 4407–4408 and 4410–4413, order of constants).** The terminal term's factor depends on
  the profiles, which are chosen after q, so q must leave a strict margin in the exponent; and the mesoscopic exponent
  must satisfy ν < ν₀(θ₀) = min(1, θ₀/(4(ξQ + 1 + 2ξ√d))). *Found by:* L3b-Annular, E-Ingr.
- **I-13.7.20 (Proposition 13.31, 4411–4419: "intersect profile levels, span-envelope levels, and lower crossing
  events; the resulting inner balls cover a fixed central portion").** Lemma 13.14's span event needs the point far from
  the path's ends with clearance, which the text does not supply; the three dense level sets sit at different centres
  and scales (one-level shift; marginal density > 1/4); the "central portion" must be read spatially (the crossing of
  the middle shell between the collars), not in D-time; the rescaling is by Proposition 13.11, not "Lemma 2.7"
  (2.7 is "Buffered point geometries"); and the scene's labels need a mesoscopic separation, which the counting
  provides. *Lean:* `t18pdb_working_label_sub`, `t18pdc3a_top_ncard_le_one`. *Found by:* D3a-Geometry, D3a-Shell,
  T18-PDb, T21-R5 (F2), QAUDIT-9 §H5 and §I9, AUD-BP-4 (SV-18.5).
- **I-13.7.21 ((13.26), 4411–4422).** The binning needs the unit index ⌈log₂(S/s)⌉ and the lower range ε^{B₀}S ≤ s_i,
  bins must start at ⌈θ₀ log₂ ε⁻¹⌉, the "disjoint spatial colour" needs labels snapped to a lattice, and the lower unit
  bound is a maximum over a continuum of sites. *Lean:* `t18pdc3c_unitIdx_spec`, `s18b2_dyadic_index`. *Found by:*
  D3c-HeavyBin, D3c-hlo, PR-SV-18-B2.
- **I-13.7.22 (4415–4416, 4426–4428).** "Its outer visit intervals have lengths at most A s_i" does not say in which
  metric; it must be the discounted output's own time. *Found by:* O12-Span. Minor.
- **I-13.7.23 (4468–4472).** "Their total saving … is at least (C − c₁)b(n − k)qS" is not literally true after
  restoration (a swallowed shortcut loses its saving), but the final inequality holds. *Lean:*
  `s18b2_swallowed_length_le`. *Found by:* PR-SV-18-B2.
- **I-13.7.24 (4492–4495, "pinning is harmless").** Invariance under the constant Weyl factor holds only almost surely,
  and a Borel representative of an invariant completed event need not be invariant. *Lean:*
  `s18b2_hinv_of_normalized`, `s18b2_pinned_count_of_unpinned`. *Found by:* PR-SV-18-B2.
- **I-13.7.29 (Lemma 13.28, 4157–4158, "approximate by the countable family … using only part of the strict
  reserves").** This covers the template only; the certificate's set fields have no reserve, consistent with the
  disclaimer at 4088–4089. *Found by:* O1-Comp. Minor.
- **I-13.7.30 (Lemma 13.27's use in Lemma 13.28, 4160–4170).** Lemma 13.27 is applied to working events without saying
  that the scale event (a universal statement over every pair in every box) is measurable. It is co-analytic, hence
  universally measurable, by a translation of Lemma A.2's infimum; the marks event is analytic. *Lean:*
  `o1evmeas_umeas_scale`, `o1evmeas_umeas_marks`, `o1evmeas_holds`. *Found by:* O1-EvMeas.
- **I-13.7.31 (Lemma 13.28's menu hypothesis, 4094–4095, with Lemma 13.30, 4121–4143).** The limit step uses a finite
  menu fixed in advance, but Lemma 13.30 supplies witnesses whose endpoints move with the level, and its finite menu and
  thresholds are relative to the trial's unit; in the placement unit they need the tightness of the unit ratio and
  depend on the shift, which the paper fixes first (4142–4143). One menu for every shift is the over-strong reading.
  *Lean:* per-shift data, `o1wm_unitRatio_tail`, `o1witMenu_holds_trial`. *Found by:* O1-N47b (Finding A), O1-Geo
  (round 9), O1-Final.
- **I-13.7.32 (Lemma 13.28, 4157–4166, Lemma 13.26's coding at the limit).** The coding of Lemma 13.26 is applied to the
  limit's certificate, a deterministic use that is not spelled out, and Lemma 13.28's measurability needs compact cut
  neighbourhoods and an open upper tube, which the construction does not guarantee but which can always be arranged.
  *Lean:* `o1coding_regularize`; a Lindelöf selection over limit configurations replaces the rounding of certificate
  fields. *Found by:* O1-N47b (Finding B), O1-Coding.
- **I-13.7.33 (Lemma 13.28's compactness route, "the limit is regular").** The regularity of the limit must use the
  constants carried from the approximants (the original pair), not the limit pair's own; comparability passes by Lemma
  A.4, but connectors pass to the limit only on a relaxed menu (margin ρ/16), and ports hold at the limit only in
  probability, because the limit pair is canonical. *Lean:* `o1pers2_comparable_closed`, `o1pers_allArm_limit`.
  *Found by:* O1-Pers, O1-N47c.
- **I-13.7.34 (Lemma 13.28's uniformity, 4159–4170, with Lemma 13.23's port menu, 3823–3846).** The contradiction
  argument applies the construction to the limit configuration, so it needs the port menu at the limit with a bound
  fixed in advance; the constants are said to depend only on the parameters, but the chart step uses the pair's
  comparison constant (Corollary 13.9). *Lean:* the uniform tails `o1pers4_cross_unif`, `o1pers4_core_unif`,
  `o1pers4_chart_unif`, with the comparison constant carried from the original pair. *Found by:* O1-Pers.
- **I-13.7.35 (Lemma 13.30, 4312–4318, "The access paths lie in M, using its fixed margin").** In the supercritical
  regime Q < √(2d) a fixed Euclidean margin does not confine an E-short path; a lower crossing bound of the margin
  shells is needed, with an access accuracy below it. *Lean:* the two crossing events are added to the trial's failure event, inside its budget
  (`o1witTrialB_holds`). *Found by:* O1-TrialB.

### §§13.8–13.9 (lines 4514–4697)

- **I-13.8.1 (Proposition 13.32, fixed radius).** "Dilation invariance makes its probability independent of R" needs
  measurability of the event, or a one-sided argument through its measurable hull. *Found by:* PR-SV-19.
- **I-13.8.2 (Proposition 13.33).** The comparison is with c_r/c_1, not c_r; and "the transformed assignment is in the
  canonical weak class" needs the spherical averages of the prelimit fields to converge, which convergence as
  distributions does not give. *Lean:* `s19_rescaling_character`, `i12c_sphereAvg_subseq`. *Found by:* PR-SV-19,
  IF-12-c.
- **I-13.8.3 (Lemma 13.34, "the Weyl rule gives finiteness, continuity").** Corollary 12.12 and Proposition 12.7
  (bounded balls) are used without citation. *Found by:* IF-13.
- **I-13.8.4 (Theorem 13.35, last paragraph, 4615–4617).** "Evaluating at one positive finite pair": evaluation at a
  fixed pair is not continuous in the epigraph topology, so the identity of whole metric functions must first be passed
  to the limit. *Lean:* `i14_epi_dilate_eq`. *Found by:* IF-14, AUD-BP-4 (F2).
- **I-13.9.1 (Lemma 13.36, 4624–4633; used at labels).** The moment bound is stated for one working region, while the
  label certificate needs one restoration quantile valid at every centre and scale. *Lean:* `t4sp_shellFail_le_base`.
  *Found by:* T4-ShellProb.
- **I-13.9.2 (Lemma 13.36, "buffered small boxes").** Edge costs are Borel for closed boxes; for open boxes only the
  exhaustion form is available. *Found by:* PR-SV-19-B. Minor.
- **I-13.9.3 (Lemma 13.37, 4659–4688).** "The shell contacts bracket an interval J_j" needs the path to start and end
  outside the outer thin shell, which is not stated; the restoration also presupposes that the current curve still
  visits the collector, and the connector must be reparametrized on the contact interval. *Lean:*
  `s20scr_spanCap_det` (statement `ThinShellSpanCapInputR`), `s21B_target_phase`. *Found by:* S20-Chain,
  S20-SpanCapR, PR-SV-19-B2, PR-SV-21-B.

### §§13.10–13.11 (lines 4698–4957)

- **I-13.10.1 (Lemma 13.39, 4712–4716; Proposition 13.40, 4784–4787).** The lemma does not state that its constant and
  success probability are uniform in centre and scale, which the grid union bound needs. *Lean:*
  `s20DetourScalingInput_holds`. *Found by:* S20-Scaling.
- **I-13.10.2 (Lemma 13.39's premise, 4712, and (13.13), 3606).** "A strict local mark of the form (13.13)" uses the
  global D, so it is not a local event; the premise is the local template. *Lean:* `s21_localTemplate_global`. *Found
  by:* S20-L1339A, S20-L1339B.
- **I-13.10.3 (Proposition 13.40's proof, 4785–4787).** The order of choices is implicit; Lemma 2.3 applies only to
  radii separated by 2^{−L}, so the determining annulus must be fixed before the success probability. *Lean:*
  `s20_annularBlock_of_localEvents`. *Found by:* S20-Block.
- **I-13.10.4 (4724–4736).** The envelope is quantiled "on a local event" without saying why the event is local, and
  "local lower shell bounds … give deterministic M, a, β" does not say how bounds on the global metric follow from
  local events or why the window event is measurable. *Lean:* `s20mod_shellCost_congr`,
  `s20mod_measurableSet_finite_dep`, `s20c_quotient_holder`. *Found by:* S20c-Moduli, S20c-Obstacle, S20c-ObstacleB.
- **I-13.10.5 (4741).** "Its time interval is extended at ∗ to [0, A]": the first-to-last collector span ends inside the
  annulus, not at ∗. *Found by:* S20c-Obstacle. Minor.
- **I-13.10.6 (4749–4774, marks and connector costs).** The mark test (13.13) uses the global competitor distance, so
  it cannot select local marks; trimming only contains the protected middle as a set; the locality and measurability
  of the cost supremum, the reduction to countably many tubes and the selector of marks are not justified as written.
  *Lean:* `s20c_subarc_len`, `s20c_costLE_fiberConst`, `s20sb_adm_tubes`, `s20sb_internal_eq_intF`,
  `s20cb_local_selection`, `s20cb_measurableSet_rel`. *Found by:* S20-CoreSplit, S20c-SupBorel, S20c-BallMarks.
- **I-13.11.1 (Proposition 13.42's proof, 4870–4873).** The list of quantiled crossings omits the confined baseline
  crossing that gives the gain, and the face-to-face distances are not shown to be random variables. *Lean:*
  `exists_baseline_gain_and_local_quantiles` (and `s20pl_measurable_compactInf`, in a development file that the final
  proof does not use). *Found by:* S20-Plateau.
- **I-13.11.2 (Proposition 13.42, 4861–4864 against 5069–5070).** The statement lists the inactive cost ε₀ among the
  constants it provides, but Theorem 13.46 prescribes it. *Found by:* T4-Chrono. Minor.
- **I-13.11.3 (Proposition 13.42, 4936–4955).** The contract's connection and shortcut are read in the working ball,
  hole included, so the success event is not local on the label's annulus. *Lean:* the annular contract,
  `s20i2_worksA_toProfileWorks`. *Found by:* S20-I1I2, F3-Tail, S20-Annular.
- **I-13.11.4 (Proposition 13.42, 4944–4950).** "Strict tests can be restricted to rational times by local metric
  continuity" holds only where the chronological measure dominates length, and the weighted distance is coded only
  after an almost sure Weyl identity. *Lean:* `LocalChronologicalContract`, `ae_weighted_eq_iInf_csiC`. *Found by:*
  PR-SV-20-B, T4b2-hEvR4.
- **I-13.11.5 (Proposition 13.42's statement, 5069–5076).** The family is exported without the plateau lower bound that
  the construction gives and Theorem 13.46 uses. *Lean:* `s20i1_countable_pure_profiles_plateau`. *Found by:*
  S20-I1I2, F3-Tail.

### §13.12 (lines 4958–5157)

- **I-13.12.1 (Theorem 13.46, 5042–5043).** "With the internal point-median normalization the scalar is fixed" needs the
  median to be unique (Lemma 13.34). *Lean:* `s21_scalar_eq_one_of_normalized`. *Found by:* IF-15.
- **I-13.12.2 (Lemma 13.44, 4993–5001).** The lemma names neither the centre nor the unit of the capped witness; the
  capped-witness event is not known to be measurable, so the law identity alone does not make its probability
  radius-independent; and the witness from optimality sits about a far centre. *Lean:* `i15_capped_prob_le_one`,
  `i15_buffered_at_zero`. *Found by:* IF-15.
- **I-13.12.3 (Lemmas 13.43–13.45).** The envelope "at all good times" is used only at central good times; positivity
  of C needs two fixed disjoint continua; the discrepancy thresholds and the (13.38) lower bound need explicit
  conditions; the buffered witnesses need a far centre for clearance; the terminal bound is uniform only over centres
  in the grid; and Lemma 13.43's connector must lie in K. *Lean:* `s21_uniform_capped_density_central`,
  `s21_two_disjoint_continua`, `s21_discrepancy_thresholds`, `s21_annulus_clearance`, `s21_gridPoint_bound`. *Found
  by:* PR-SV-21, T21-R4.
- **I-13.12.4 (5081–5085).** "Following the original path" should say "the selected minimizer of (13.38), of length
  L = D^{[K]}(K₁, K₂)"; and the gain for every k-subset needs pairwise disjoint designated crossings, so the subsets
  must be monochromatic for a grid colouring. *Lean:* `t21r5cGridCol`, `f3t_gain_along`. *Found by:* QAUDIT-9 §G4,
  T4a-InsertionGain, F3-Tail.
- **I-13.12.5 (5102–5105).** "Every visited label pays a confined untouched own-region crossing" does not name the
  crossing (the gap between the carrier and the attachment band) or say that the labels are bin labels. *Found by:*
  T4d-R4, QAUDIT-9 §G4. Minor.
- **I-13.12.6 (5108–5124).** The measurability of the output events is referred to Lemma A.8, which applies only after
  the inner existentials are coded by compactness. *Found by:* T4b-OutputMeas.
- **I-13.12.7 (5125–5126, "all shifts are deterministic members of the finite profile family").** Which member is
  certified at a label depends on the field, while the Cameron–Martin bound needs a deterministic shift per event.
  *Lean:* events indexed by bin and member, `t21r5r4f_pigeonhole`. *Found by:* R7-F3Final.
- **I-13.12.8 (the hybrid ledger, SV-21.12/16).** The final hybrid must be shown to be a genuine E-continuous curve in K
  of length at most the ledger, deleted intervals must contain every visit in their interior, and the shifted active
  shortcut is an E_h shortcut by the weighted Weyl identity. *Lean:* `sum_length_disjoint_Ioo_le`,
  `s21B_active_transfer`. *Found by:* PR-SV-21-B.

### Appendices (lines 5158–5927)

- **I-A.1 (Lemma A.2, 5216–5218 and the exhaustion at 5238–5243).** "For an open U" must read "for a bounded open U"
  (or with continuity of the metric-to-Euclidean identity): a metric-continuous path can have an unbounded Euclidean
  trace, and the printed exhaustion identity fails in a counterexample; every citation in the paper is covered by the
  bounded case. *Lean:* `Appendix.lemmaA2_open_internal_measurable_of_continuous_ambient`, `internalEDist_eq_iInf_exh`.
  *Found by:* AP-A12, XR-1 (XR-F07), T4b2-hEvR4, PR-SV-17-B2.
- **I-B.1 (Theorem B.8).** The proof asserts that the complement is nonempty while the statement does not require O
  to be nonempty; under the usual convention the empty set is connected. *Found by:* AUD-AP1. Minor.

---

## 3. Survey-stage GAP labels

Before any proving, the 21 surveys of the paper marked several compressed arguments as GAPs; the blueprint audits
AUD-BP-1…4 reviewed them and judged most to be proof expansions (the paper's argument is right but omits a lemma).
Those not already listed above:

| Paper | Survey item | Audit reading |
|---|---|---|
| §3, Proposition 3.3 (794) and Lemma 4.5 | a macroscopic connected starting core at a random good depth is needed for the moment proof | proof expansion (AUD-BP-1) |
| §6, Lemma 6.1 (1373) | maximizing/minimizing kernel choices need measurable choices and a Fubini justification | proof expansion |
| §7, Lemma 7.3 (1565–1578) | the weighted first-exit routing argument is only outlined | the paper gives the charging argument; the blueprint adds the bookkeeping (AUD-BP-2) |
| §8, Proposition 8.2 | the "raw upper" bound needs an expanded proof | proof expansion |
| §13.3, Proposition 13.11 | "finite certificates therefore persist" needs recovered arms meeting the holes | proof expansion |
| §13.5, Proposition 13.19 (3626–3636, 3662–3671) | the wall-to-hole-to-ordered-contact implication and the order of the short-stub quantifier (Lemma 13.17 must be invoked again after T is fixed) are compressed | correct repairs (AUD-BP-3) |
| §13.10, 4749–4774 | the measurable supremum over obstacles and the ordered cut-transition lemma need explicit proofs | correct (AUD-BP-4); see I-13.10.6 |
