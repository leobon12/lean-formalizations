# Flaws found in the papers during the Lean formalization

Papers:

- **F**: *Almost sure and L<sup>p</sup> first-order fluctuations of exponential metrics in every dimension*, PDF of
  26 October 2026 (21 pages, SHA-256 `d1b1c411fc1df728d6d6edee09cbbbb71bb3e434a4689499b4f34249cb33c782`).
- **G**: *The transverse scale of small-parameter exponential geodesics*, PDF of 26 October 2026 (32 pages, SHA-256
  `c728a556a104a215957f3b10a630c3b20af93e78cbb54782e5f62b5a6501a7c0`).

Places are given by page and display numbers. **Line numbers** ("l.") are those of the plain-text extraction of each
PDF used throughout the project (F: 1,152 lines, page 20 starts at line 1047; G: 1,771 lines, page 10 starts at 478,
page 20 at 1067, page 30 at 1621).

**No statement of F or G was found false.** Every conclusion is proved as stated, several in a stronger form. The only
falsities met during the project concerned planned intermediate statements (for example a planned form of G's
Lemma 6.1 whose coefficient of ℓ depended on the moment order), not the papers; they are not listed.

**Classes.**
- **GAP**: a step that the text asserts without an argument that covers it; a new argument was needed.
- **IMPRECISE**: a statement or step that needs a missing hypothesis, an explicit order of choices, a stated
  uniformity, a measurability argument or a precise reading, after which the paper's argument goes through.
- **SIMPLER**: a shorter route, or one with weaker inputs, that the formalization took instead of the paper's.

The list collects the flaw sections of the workers' reports and of the statement and seal audits, up to the final
kernel replay of 12 December 2026, with duplicates merged. For each item: the place, the finding, the Lean repair
(theorem or definition names, when there is one) and the reports or audits that recorded it (internal identifiers,
kept for traceability). Flaws found in the project's own plans and route documents, and in its Lean interfaces, are
not flaws of the papers and are not listed (§4).

---

## 1. F

### 1.1 GAPs

**F-G1. Corollary 8.2 (p. 20) rests on an unavailable input and two unproved claims.** The proof cites "[2,
Corollary 7.1 and its proof]" for the expansion of the opposite-face median in point-median units; [2] is not among
the sources and no library proved it for d ≥ 3. The expansion of a *median* also needs the law of the face minimum
M_d = min_y ⟨h, μ_[(0,y),(1,y)]⟩ to have a unique median, which F does not state, and "q_d < 0" is asserted without
proof (it needs the symmetry of the field and a non-degeneracy argument).
*Lean repair:* the face expansion from the spatial first-order bound (`F/Face/`, with `rpow_sub_one_ge` for the
transverse gain); the unique median and q_d < 0 in every d ≥ 2 by one Cameron–Martin shift that moves every face
pairing by the same amount, plus symmetry and absence of atoms (`faceMin_median_unique`, `faceMedian_neg`, measurable
version `faceMinQ` and `faceMin_ae_eq`, in `F/FaceMedian.lean`); the median conversion uniformly over the metrics
(`F/Face/Median.lean`).
*Found by:* SV-F (FL1), PLAN-F (PF-F4), PF-MED (also IMPRECISE PF-MED-1 for q_d < 0), PF-FACE, PF-FMED, PF-C82AS.

**F-G2. The planar parameter control (§§4–6, pp. 9–16) imports a 47-page manuscript.** F's planar almost-sure
statements take six inputs I1–I6 and the simultaneous version of [3, Theorem 1.1]. [3] was not supplied with F, has no
website version, and is not formalized anywhere; its own proofs assert two uniformity steps by reference (§3.2 below).
This is a gap for a formalization, not an error of F's reasoning.
*Lean repair:* route R2: F §7's argument is run in d = 2 as well, on a port to the plane of the higher-dimensional
parameter comparison and its continuous version (`R2/`), so one proof covers every d ≥ 2.
*Found by:* SV-F (FL2), INV (SIMPLER-2), RS-A, RS-B, ruling D14.

**F-G3. The planar case uses a routing step proved only for d ≥ 3 (F §1.2 and §7, via [4]).** F invokes [4]'s
Proposition 3.7 (the parameter-increment comparison) in d = 2 as well, but [4] builds its two disjoint leads only "when
d ≥ 3" (its routing uses that curves do not separate space).
*Lean repair:* the planar two-lead lemma, built on coarse lattices with Janiszewski's theorem and the planar
Lemma 4.1′ (`R2.Routing.LeadEF.exists_lead0`, `R2.Routing.LeadEF.exists_lead1`, `R2.Routing.exists_leads_two`;
`lemma41_clearance_explicit_two` in `R2/Topology/`); after it every step of [4]'s Part B is dimension-free (`R2/Gen/`).
*Found by:* RS-B (1), blueprint RB (F-RB-1), RB-GEN, RB-L41, RB-LEAD2B, LEAD-EF.

**F-G4 (minor). Nondegeneracy of the limit (p. 3, "a centered nondegenerate Gaussian").** Positivity of (1.11) for
every d is asserted without an argument.
*Lean repair:* (1.11) ≥ (1 − log 2)/(2d²) > 0, from the antipodal symmetry of σ_d, the parallelogram law and
Cauchy–Schwarz (`FLaw.firstOrderVar_pos`).
*Found by:* PF-LAW; PLAN-F (PF-F2, an explicit bound j_d(te₁) ≥ ½ log(1 − t²), c_d ≤ log 2).

### 1.2 IMPRECISE items

*Statements and conventions (§1, pp. 2–4).*

- **I-F1. Orthogonal covariance (p. 2, §1.1 "exact similarity covariance"; (1.5) "Here O is orthogonal"; used
  pathwise in (3.15)).** It is presented as an axiom, but the strong class of the characterization has only
  translations and dilations; orthogonal covariance is a theorem (from LFPP convergence and uniqueness, at
  Q = Q_d(ξ)), and F needs it pathwise, jointly with the field. *Repair:* `ae_rot_eq` (d ≥ 3,
  `Covariance/OrthogonalHigh.lean`), `Planar.planar_uniqueness` and `Planar.planar_orthogonal` (d = 2, `Planar/Main.lean`).
  *Found by:* SV-F (FL3), LG-H (1), LG-P (I-1), PR-ROT3, PR-RT2, PG-SIM.
- **I-F2. The parameter correspondence (p. 3, (1.7): ξ = γ/d_γ with d_γ "the metric Hausdorff dimension", as in
  [2, (1.4)]).** In d ≥ 3 this gives two equations for one unknown, and the identification of d_γ is neither proved
  in any library nor used; the proofs use only Q_d(ξ) = d/γ + γ/2. *Repair:* define ξ by that equation in every d
  (`IsParam`; unique on the subcritical branch, `HigherDimLQGContinuity.prop18_holds`, `xiOfGamma`).
  *Found by:* SV-F (FL8), INV (IMPRECISE-2), ST-F (IMPRECISE-1), AUD-F2.
- **I-F3. The planar exponent identity (p. 2, "the planar LQG metric when d = 2"; shared with G).** F parametrizes by
  the LFPP exponent, but the planar metric it cites is indexed by γ with ξ = γ/d_γ; the identity
  Q₂(γ/d_γ) = 2/γ + γ/2 (Ding–Gwynne's exponent plus independence of the approximation scheme) is used without
  statement or citation. *Repair:* `distExp_two_xiGamma`, `exists_xiGamma_eq` (`Bridge/DistExpTwo.lean`).
  *Found by:* LG-H (2), PR-DX2, ST-G (G-3).
- **I-F4. "The simultaneous version specified above" (p. 3, §1.2, and p. 9, (I3)).** The version is specified by
  two constructions ([3] in d = 2, [4, §5] in d ≥ 3), not by a property, and the median-normalized family's continuity
  in γ is not claimed ([3] says so explicitly); without a fixed continuous version the almost-sure claim over all real
  γ has no construction-free meaning. *Repair:* characterize the version by joint measurability, the version property
  at each γ and almost-sure continuity in γ up to a deterministic positive factor (`IsCommonFieldFamilyS`); two such
  families are indistinguishable (`commonField_indist`), and both constructions qualify (`F/Assembly/CommonField.lean`).
  *Found by:* SV-F (FL10), ST-F (IMPRECISE-2), LG-H (3), AUD-F1, AUD-F2, AUD-F3.
- **I-F5. Measurability of the normalized family (§1.2, §8).** F never addresses joint measurability of
  γ ↦ ρ^{ξ(γ)}/m_{ξ(γ)}, i.e. of γ ↦ m(γ). *Repair:* Tonelli's section measurability of ξ ↦ P(Φ(X_ξ) ≤ t) and
  {m ≤ t} = {P(Φ(X_ξ) ≤ t) ≥ 1/2}, with no continuity in γ (`F.measurable_lowerMedian_of_measurable`,
  `F/Assembly/CommonField.lean`). *Found by:* PLAN-F (PF-F6), PF-CF.
- **I-F6. Admissibility of the normalized metric (p. 3, (1.7); p. 20).** D^γ = ρ^{ξ(γ)}/m_ξ silently needs
  0 < m_ξ < ∞ and that a positive multiple of a strong metric is a strong metric with the same parameters; likewise
  for the face normalization (with face distance > 0). *Repair:* `F.isStrongExpMetric_smul` (`F/StrongSmul.lean`).
  *Found by:* PF-NV.
- **I-F7. Theorem 1.2's supremum (p. 4, (1.12)).** sup_{x,y ∈ K} is meaningful only for the continuous version of L_h
  (Lemma 2.1), and its measurability needs that continuity and a countable dense subset; F says neither. *Repair:*
  `segPairing_spec` (all pairs at once) and `aemeasurable_iSup₂_pair` (`F/Assembly/Thm12Lp.lean`).
  *Found by:* ST-F (IMPRECISE-3), PF-T12Lp, PF-61S (PF-61S-1, the same step implicit in F §6).
- **I-F8. "In the convention of [2, Section 7]" (p. 20, Corollary 8.2).** [2] was not supplied, and the face distance
  could be read as the internal crossing distance of the cube (as in the Gwynne–Miller normalization, which [2] calls
  "precisely" its unrestricted normalization in d = 2). *Repair:* the unrestricted distance, as F p. 3 prescribes for
  all set distances (`faceDist`); the two readings agree to first order, since Euclidean separation 1 is attained only
  by horizontal segments inside the closed cube. *Found by:* ST-F (IMPRECISE-4), AUD-F1, AUD-F2.
- **I-F9. q_d's minimum (p. 20).** min over the uncountable set y ∈ [0,1]^{d−1} is meaningful only for the continuous
  version of y ↦ ⟨h, μ_[(0,y),(1,y)]⟩. *Repair:* `qFace` takes the infimum of `segPairing`, which `segPairing_spec`
  makes continuous; `faceMinQ` is the measurable version. *Found by:* SV-F (FL17), PF-MED.
- **I-F10. The exponent β₂ in (1.9) (p. 3).** F states (1.9) in d = 2 with β₂ = 1/512, while the §7 argument at the
  unit pair gives every β < 1/24 in every dimension; 1/512 is needed only for Theorem 1.2's spatial supremum. The frozen
  statement keeps F's 1/512. *Found by:* RS-B (3), blueprint RB (F-RB-3), SV-F.
- **I-F11. The DGZ bounds (p. 3, (1.6), used on p. 7 and in (8.2)).** F quotes 1 − √(2d)ξ ≤ α(ξ) ≤ 1 + √2 ξ; the
  libraries prove the symmetric |ξQ_ξ − 1| ≤ √(2d)ξ, and every use needs only |α − 1| ≤ Cξ (see also S-F21).
  *Repair:* `HigherDimLQGContinuity.phiXi_lipschitz`, `abs_xi_mul_distExp_sub_one_le`. *Found by:* INV (IMPRECISE-1),
  LG-H (4).
- **I-F12. Uniform regularity for every dimension (p. 4, l. 182–183, "[2, Proposition 3.2] … included here for every
  dimension"; §7's use of [4, §§2–5]).** The uniform package used downstream includes inverse crossing moments of
  every order on one parameter window; [4] proves it only for d ≥ 3, and the available planar moments hold on windows
  that shrink with the order. *Repair:* every order on one window from the Gaussian lower tail on unit strips, exact
  continuum scaling and a finite covering (`R2/UE2/`, `R2/Continuum/`, with `invCross_two`, `fatou_two`).
  *Found by:* RB-UE2, RB-FAT2, RB-WIN, RS-B (5).
- **I-F13. The pairing (p. 2, "defined by the L² limit of smooth pairings").** The law of H_d and the almost-sure
  statements need the almost-sure limit (at a fixed pair, and for Lemma 2.1 at all pairs at once), not an L² limit.
  *Repair:* `segPairing` is the almost-sure limit of dyadic mollifications; `segPairing_spec` gives all pairs.
  *Found by:* PF-LAW.

*Proofs (§§2–8).*

- **I-F14. Lemma 2.1 (p. 5), the moments of the Hölder constant.** "The continuity criterion gives the 1/8-Hölder
  bound" with moments: the Kolmogorov–Čentsov criterion gives a Hölder version, not moments of the constant; those come
  from its proof. *Repair:* weighted-level chaining (`F/SegPairing/SupMoment.lean`). *Found by:* PF-SUPM (IMPRECISE-1).
- **I-F15. The form of the uniform regularity input ((3.1), (3.3)–(3.5)).** (3.1) asks for every moment of the global
  weighted constant A_ξ, which the proved input does not give; F needs A_ξ only for the geodesic containment and the
  global energy bound. *Repair:* F §3 is proved from G's Lemmas 4.2–4.4 (S-F9), which use the geodesic-energy majorant
  with exponential moments (`G/Unif/Majorant.lean`) in place of A_ξ. *Found by:* SV-F (FL9).
- **I-F16. Exponent bookkeeping in (5.7) and (5.10) (harmless).** (5.7) gives ξ^{1+1/24} and the grid step leaves
  ξ^{1+1/64}; F states the weaker ξ^{1+1/48} and ξ^{1+1/192}. *Found by:* SV-F (FL11).
- **I-F17. The off-grid step of (5.10).** "By the Hölder continuity of ρ and L": at the exact profile r^{α(ξ)} the
  term |r^α − r′^α| needs α bounded away from 0 and ∞. *Repair:* the window α ∈ [1/2, 2], i.e. ξ ≤ 1/(2√(2d)).
  *Found by:* PF-510.
- **I-F18. The pin change of §7 (pp. 16–17, 19).** F runs the whole bootstrap under the radius-ten pin because [4]
  "uses" it; the proved form of [4]'s comparison has the target under the unit pin and only the seed under the
  radius-ten pin. *Repair:* run §7 under the unit pin (see S-F5). *Found by:* INV (IMPRECISE-3).
- **I-F19. "A positive affine map preserves the lower median" (p. 19).** The translation half needs the set
  {m : P[X ≤ m] ≥ 1/2} to be nonempty and bounded below, i.e. X measurable. *Repair:* `F.lowerMedian_add_const`
  (`F/Median/Expansion.lean`). *Found by:* PF-81.
- **I-F20. Uniformity in (8.1) (p. 19).** F writes m_ξ = 1 + O(ξ^{1+r}) for one family ρ_ξ; (8.3)–(8.5) need the
  constant uniform over the strong metric chosen at each ξ. *Repair:* the uniform form of Lemma 8.1
  (`F/MedianStability.lean`, `F/Median/`). *Found by:* PF-81.
- **I-F21. The L<sup>p</sup> half of Corollary 8.2 (p. 20).** "Divide the unit-pair expansion by this deterministic
  scalar" leaves the constant (1 − m)/(mγ) + q_d/d, which tends to 0 only because (m − 1)/ξ → q_d and ξ/γ → 1/d hold
  together; the cancellation is left implicit. *Repair:* a three-term identity with the log-mean normalization
  (`F/Assembly/Cor82Lp.lean`). *Found by:* PF-C82Lp.
- **I-F22. F's transcription of [3] ((4.4), (4.5)).** F states I4 for "M ≥ N ≥ 1" where [3] needs N large, and writes
  ‖·‖₁₆ on the closed ball with real t ≥ S(a, u) where [3] uses the open ball and integer n. Harmless, and not on the
  route taken. *Found by:* RS-A (F-I1, F-I2).

### 1.3 SIMPLER items

- **S-F1. (1.8) is a corollary (p. 3).** (1.8) follows from (1.9) almost surely and from (1.10) in L<sup>p</sup>; it
  was kept as stated. *Found by:* ST-F (SIMPLER-1), AUD-F1, AUD-F2.
- **S-F2. One route for the planar almost-sure statements (F §1.2).** Using [4]'s Proposition 3.7 and its continuous
  version at d = 2 makes §7 one argument for every d ≥ 2 and avoids [3] (see F-G2, F-G3). *Found by:* RS-B (2), blueprint
  RB (F-RB-2), INV (SIMPLER-2), LG-P (S-2).
- **S-F3. The continuum Proposition 5.1 needs no cutoff and holds in every dimension (p. 10).** The radial profile of
  the continuum metric is exactly r^{α(ξ)}; §5.3's reweighting and Lemma 5.2 are replaced by a doubling comparison.
  *Lean:* `prop51_continuum` (`F/Spatial/Prop51.lean`). *Found by:* SV-F (FL4), PLAN-F (PF-F1), PF-51c, PF-ALPHA.
- **S-F4. The exponent rate (PF-ALPHA).** α(ξ) = 1 + O(ξ^{1+1/16}) with no expectation E L = 0 and no Hölder moments
  of L: one almost surely finite chaining level suffices (`phiXi_sub_one_rate_sixteenth`). *Found by:* PF-ALPHA.
- **S-F5. No pin change in §7.** Carry §7 under the unit pin; the seed under the radius-ten pin follows from the
  unit-pin increment by exact Weyl scaling with the constant U = h₁₀(0); the pin-restoration paragraph (p. 19) and the
  identification of two pinned families disappear. *Found by:* SV-F (FL7), INV (IMPRECISE-3), PF-INC, PF-71 (PF-71-2).
- **S-F6. (3.2) is needed at one σ only.** Every use works with a single σ, e.g. 1/2. *Found by:* SV-F (FL5).
- **S-F7. (2.1) without Fourier.** The log energy is translation invariant and positive semidefinite on zero-mass
  measures, so mollification does not increase it (Jensen for convex quadratic forms). *Found by:* SV-F (FL6).
- **S-F8. No measurable geodesic selection in Proposition 3.1.** The Gaussian L<sup>p</sup> inequality needs only a
  derivative bound for *some* geodesic at almost every field. *Found by:* SV-F (FL15).
- **S-F9. Proposition 3.1 from G's Lemmas 4.2–4.4 (pp. 6–8).** With G's remainder estimates and the height moment
  rate, (3.6)–(3.7) hold with rate ξ^{1/8} instead of ξ^{1/24}; the second Poincaré argument (3.10)–(3.13) is not
  needed (`F/Lp/Prop31.lean`). *Found by:* PLAN-F (PF-F3), PF-31, PF-RATE.
- **S-F10. (3.14) without Hölder.** A pointwise bound and the single exponential moment G (3.21) give
  ‖e^F − 1 − F‖_p ≤ C_p ξ² (`sq_exp_div_rpow_le`, `eLpNorm_exp_remainder_le`). *Found by:* PF-31 (F-31-a).
- **S-F11. F §3 in d = 2.** Its planar steps are already proved for the mean-log continuum metric in the planar
  library (`GaussianLQG`), and in d ≥ 3 the higher-dimensional continuity release gives (3.9)–(3.10). *Found by:* INV
  (SIMPLER-1).
- **S-F12. Moments instead of a Gaussian tail.** Moments of every order of sup |L| replace the Gaussian tail of H in
  §7 and in Theorem 1.2. *Found by:* PLAN-F (PF-F5), PF-SLAB (PF-SLAB-2).
- **S-F13. Proposition 7.1 for every β < 1/16.** With the rate of S-F9 the base values allow every β < 1/16
  (`F.prop71_pathwise_sixteenth`); the bottleneck is then the increment exponent. *Found by:* PF-71 (PF-71-1).
- **S-F14. (7.6) in one line (p. 18).** With the continuum first-order bound (5.10) uniformly on balls, subtracting
  two expansions gives (7.6) with rate a^{1+1/16}; no grids, no Hölder moments of ρ, no log transform. *Found by:*
  PF-INC.
- **S-F15. §7.2's bookkeeping ((7.7)).** One parent per grid node suffices, and the growth exponent needs only
  D ≥ 3⌈B⌉ + 1 (`slab_bound_mono`). *Found by:* PF-SLAB (PF-SLAB-1).
- **S-F16. Borel–Cantelli without measurability (pp. 18–19).** The outer-measure Borel–Cantelli lemma suffices, so
  the slab events need not be measurable. *Found by:* PF-BCN.
- **S-F17. Proposition 6.1 by §7 (p. 14).** Prop 6.1 is §7's parameter control with the spatial supremum as observed
  functional, on the continuum Prop 5.1; F's §§4–6 machinery is not needed (`F/Param/Prop61.lean`). *Found by:* PF-61S
  (PF-61S-2).
- **S-F18. Lemma 5.2's hypotheses and proof (p. 11).** g need not be continuous or nonnegative, g(0) = 0 and M₁ ≥ 1
  need not be assumed, D need not be geodesic; any points at exact Euclidean step r (intermediate value theorem)
  replace the successive exits; the crude bound g(t) ≤ η + 3t replaces the refined small-t bound. *Found by:* PF-DET.
- **S-F19. Lemma 8.1 needs one moment (p. 19).** Only one q with q(ν − s) > s is used, not every q. *Found by:* PF-DET.
- **S-F20. Stronger L<sup>p</sup> rates.** Theorem 1.1's L<sup>p</sup> rate holds for every r < 1/8 (`F.rate_all`;
  (8.1) at rate 1/8, PF-81), and the L<sup>p</sup> half of Theorem 1.2 in every dimension (`F.theorem12_lp_all`).
  F's normalization step needs no almost-sure qualifier: E = ρ/m for every field (`F.rho_eq_smul_of_median`).
  *Found by:* PF-T11Lp, PF-T12Lp, PF-81.
- **S-F21. (8.2) from one two-sided bound (p. 19).** |α(ξ) − 1| ≤ cξ with any c gives ξ → 0 and ξ/γ → 1/d in one
  step; the sharper constant √2 is not needed. *Found by:* PF-82, LG-H (4).
- **S-F22. Corollary 8.2 without point-median units (p. 20).** Normalize the log-mean metric directly by its own face
  median 1 + ξq_d + o(ξ); Theorem 1.1's point-median result and (8.1) are then not needed for the almost-sure half
  (`F/Assembly/Cor82AS.lean`). *Found by:* PF-C82AS.
- **S-F23. The median step of Corollary 8.2.** Uniformity over the metrics is encoded by a filter, with no argument
  by contradiction; only convergence in probability of the face distance is used, no rate; the L<sup>p</sup> half needs
  no integrability of log E(0, e₁). *Found by:* PF-FMED, PF-C82Lp.
- **S-F24. Unique median of M_d without a density.** Quasi-invariance along one shift that moves all face pairings
  equally gives full support and no atoms; neither a density of M_d nor the Gaussian law of H_d is needed. *Found by:*
  PF-MED (PF-MED-2).
- **S-F25. Lemma 2.1, the moment bound (2.4) (p. 5).** The "unmatched mass" step and the pinning are not needed:
  subtracting |x − y|⟨h, φ_*⟩ for a fixed bump makes every increment a mean-zero pairing, and E|ΔL|² ≤ C_K u (stronger
  than u^{1/2}) (`F/SegPairing/Moment.lean`). *Found by:* PG-SP (SIMPLER-1).
- **S-F26. Lemma 2.1, convergence at all pairs.** Putting the scale ε into the Kolmogorov parameter set gives the
  almost-sure convergence of the mollifications at all pairs at once, without (2.2)'s grid of mesh ε²
  (`F/SegPairing/Kolm.lean`). *Found by:* PG-SP (SIMPLER-2).
- **S-F27. Sup moments from the Hölder seminorm (Lemma 2.1).** sup_{K²}|L| ≤ [L]_{1/8} diam(K²)^{1/8}, since L
  vanishes on the diagonal. *Found by:* PF-SUPM (SIMPLER-1).
- **S-F28. (1.11) at d = 2 (p. 2, j₂(x) = log max(1, |x|)).** Only the closed unit disk is needed, where j₂ = 0
  follows from the roots-of-unity product identity and rotation invariance (`F/LawKernel.lean`). *Found by:* PF-LAW.
- **S-F29. The planar uniform package (p. 4).** Its small-ξ version needs no probabilistic input beyond the
  unit-strip tail bound and the canonical-metric representation; the κ-LFPP Fatou step of the d ≥ 3 proof is replaced
  by ρ = e^{ξX − L}D^γ. *Found by:* RB-UE2, RB-FAT2.

---

## 2. G

**No GAP was found in G.** Every displayed estimate of §§1–10 was re-derived (exponents, shell sums, chain increments,
the Möbius identities).

### 2.1 IMPRECISE items

*Statements (§1, pp. 2–5).*

- **I-G1. Theorem A "under properties (i)–(iv)" (p. 3).** (1.7), the lower half of (1.8), the negative moments, the
  lower bounds in (1.9) and (1.10), and Theorem C's (1.14) also use the conformal covariance (1.3). *Repair:* these
  clauses are separate frozen theorems; (1.3) itself is proved for every d ≥ 2 (`Discharge.mobCovRd_holds`), so every
  clause holds with no hypothesis. *Found by:* SV-G1 (G1-F4), SV-G2 (F10.1), ST-G-R, AUD-G3, ruling D7.
- **I-G2. "Precisely the same conclusions" in the γ-parameterization (p. 4, l. 176–177; p. 31).** The constants
  change by factors depending on d (ξ_γ/γ → 1/d), and the thresholds need ξ_γ → 0 first. *Repair:* the `*_gamma`
  theorems with fresh constants; `gamma_param_nonempty`. Only (1.6), the upper half of (1.8) and the (1.9) upper bound
  keep the same constants. *Found by:* SV-G2 (F10.2), ST-G (G-2), G2-P10d.
- **I-G3. The exponent selection remark (p. 4, l. 177–182).** Its s > 2/3 half needs (1.7), hence (1.3). *Found by:*
  SV-G2 (F10.3), ST-G-R.
- **I-G4. M_ξ as a random variable (p. 3; the measurable choice appears only inside a proof, p. 10 l. 486–487).**
  P[M_ξ ≤ …] and E M_ξ^p presuppose a measurable choice of the geodesic. *Repair:* `geodesic_ae_unique` states the
  measurable choice and that every almost-sure choice is a.e.-measurable (`exists_measurable_geodSelector`,
  `ae_existsUnique_constSpeedGeod`); the other clauses quantify over every almost-sure geodesic family. *Found by:*
  SV-G2 (F10.4), ST-G (G-5), G2-P7c, G2-P7e, G2-P7f, G2-P10a, PG-A1, PG-L43 (G-L43-4).
- **I-G5. Threshold names (l. 148, 154, 160).** ξ_{d,p}, ξ_d, ξ_ε read as depending on d only, but pp. 5–6 let
  thresholds depend on the metric family. *Repair:* constants before the family, thresholds after it. *Found by:* ST-G
  (G-1).
- **I-G6. Theorem C, "for every sequence ξ_n → 0".** The sequence may leave (0, ξ₀), where the family is undefined;
  only the tail matters. Also the tightness should be stated with a.e.-measurability of the rescaled paths. *Found by:*
  ST-G (G-6), SV-G1 (G1-F6), SV-G2 (F8.3).
- **I-G7. Theorem C's upper tail of ‖X‖∞ (p. 31, l. 1657–1672).** The proof shows M_ξ/δ − ‖P^⊥_ξ‖∞/δ → 0 and asserts
  M_{ξ_n}/δ_n → ‖X‖∞ in law, but ‖X_ξ‖∞ also contains the longitudinal part. *Repair:* ‖X^⊥‖∞ ≤ ‖X‖∞ ≤ ‖X^⊥‖∞ +
  ‖X₁‖∞ with ‖X₁‖∞ → 0 by (1.13) (see S-G13). *Found by:* ST-G (G-4), SV-G2 (F10.5), AUD-G1 (G-A2), AUD-G2.
- **I-G8. The case a = 1 of (1.10) (p. 31).** The right-limit argument needs bounds above a, unavailable at a = 1.
  *Repair:* take C_d ≥ 1 (`limitLaw_Iic_le`, constant max C 1). *Found by:* SV-G2 (F10.6), AUD-G1 (G-A1), AUD-G2
  (G-9), G2-P10a, PG-A5.
- **I-G9. The last step of (1.7) and (9.9).** Both need a_ξ ≤ 1 (or a bound on ξQ_ξ). *Found by:* AUD-G2 (G-7, G-8).
- **I-G10. (1.10)'s lower bound.** The closed-set Portmanteau gives P[Y ≥ A]; one needs A′ ↓ A. *Found by:* SV-G1
  (G1-F5).
- **I-G11. Orthogonal covariance (§1.1 (iii), (1.1), p. 2, "[C, Lemma 1.2]").** The website version of [C] has no
  Lemma 1.2 (its Hypothesis 1.2 assumes rotations), and orthogonal covariance is a theorem needed pathwise (Lemma 4.4,
  "Z_xy has the law of Z"). For a field h + f with continuous f, Weyl scaling must also commute with the pullback.
  *Repair:* `ae_rot_eq` (d ≥ 3), `Planar.planar_orthogonal` (d = 2); G uses (1.1) only for the pinned field. *Found by:*
  SV-G1 (G1-F1, G1-F18), SV-C (G-C1), LG-P (I-1), PR-ROT3.
- **I-G12. The planar metric's parameter (p. 2, l. 60–66, "the LQG metric of [GM, GMc]").** G uses, without saying
  so, Q_{ξ_γ} = 2/γ + γ/2 and that every small ξ is some ξ_γ (= I-F3). *Repair:* `distExp_two_xiGamma`,
  `exists_xiGamma_eq`. *Found by:* PR-DX2 (G-DX2), ST-G (G-3), LG-H (2).
- **I-G13. The field in (1.3) (p. 3).** The right side of (1.3) is the metric of a field defined only on ϕ(V), which
  needs [C]'s domain family or an extension. *Repair:* the coupled form: h∘ψ + Q log σ_ψ agrees on ϕ(V) with a
  whole-space h̄ + f, and the right side is the internal metric of D_{h̄+f} on ϕ(V) (`IsMobCoupling`, `mobMetric`,
  `exists_mobCoupling_extension'`). *Found by:* PR-C0, SV-C.
- **I-G14. "Möbius" in d = 2 (p. 3, p. 26).** The planar covariance [GMc] covers only orientation-preserving maps.
  G's bends are orientation preserving, so G is fine as used; the formalization also proves the reflection case
  (`Mob.mobCovRd_two`). *Found by:* AUD-C0, PR-C17.
- **I-G15. Uniformity windows (§3).** "For ξ ≤ ξ₀, E M^p ≤ C_p" reads as one window for every p; in d = 2 the window
  depends on p. Every consumer needs finitely many orders at a time. *Found by:* PLAN-G (PLAN-G-I1).

*§§2–5 (pp. 6–16).*

- **I-G16. Bessel's inequality for a signed measure ((2.5), (4.5)).** (2.5) is stated for one measure; (4.5) uses it
  for ν − μ₀. *Repair:* pair the band vector of (ν, μ₀) directly. *Found by:* SV-G1 (G1-F8), PG-BS.
- **I-G17. The log-Sobolev step ((2.7), (3.17)).** The extension from smooth g to e^{tF} with F only shift-Lipschitz
  needs projections, joint convexity and Lévy's upward theorem (route not needed in the end, S-G1). *Found by:* SV-G1
  (G1-F9).
- **I-G18. Notation (§§3–4).** A/𝒜, K/K(P)/K and L/L_n/L clash. *Found by:* SV-G1 (G1-F11).
- **I-G19. Lemma 3.1 (p. 8).** (3.6) is stated with one K(P) but the proof uses several orders; take the maximal
  order. *Found by:* SV-G1 (G1-F12).
- **I-G20. (3.13), the majorant (p. 9).** T ≤ C_d (A/I)⁴ misses the radius-8 floor of the first scale: the argument
  gives T ≤ max(8, 16(A/I)⁴) (`norm_le_of_crossDecay`). *Found by:* PG-MJ (PG-MJ-3).
- **I-G21. The truncation before (3.20) (p. 11).** "Its gradient is bounded by that of F" holds only almost
  everywhere for pointwise coordinate derivatives (see S-G4 for the route without truncation). *Found by:* PG-CC
  (PG-CC-2).
- **I-G22. Lemma 4.1 (pp. 11–12), "Fubini gives this at almost every t".** Fubini needs a jointly measurable
  differentiability event, which is not automatic. *Repair:* test differentiability by rational difference quotients
  (`G/Geodesic/Unique.lean`). Also the transfer from t to 0 composes Weyl scalings, and the shift by f is not pinned
  (G1-F15). *Found by:* PG-L41 (PG-L41-1), SV-G1 (G1-F15).
- **I-G23. Lemma 4.2 (p. 12).** The compact Hölder estimate with exponent 1/2 and mesh ξ⁴: with a uniform input only
  some fixed β ∈ (0, 1) is available, so the mesh is ξ^m with mβ ≥ 2; a grid covering B̄₃ has points outside B₃, so
  the Hölder constant is taken on B̄₈. *Found by:* PG-L42.
- **I-G24. (4.4) (p. 13).** "(3.15) bounds the energy by C(U + 1)": (3.15) bounds the frame sum Σ_j⟨e_j, ν⟩², not
  ‖ν − μ₀‖²_{H*}; only the frame sum is needed for (4.5). Also ⟨h, μ₀⟩ must be a measurable functional with frame
  derivatives ∫e_j dμ₀ (G1-F17). *Found by:* PG-L43 (G-L43-1), SV-G1 (G1-F17).
- **I-G25. Lemma 4.3's four-kernel bound (p. 13).** The layer-cake argument needs the coupling displacement ≤ 1:
  take u = min(C(M + Δ), 1); (4.7) needs only some A r^s, 0 < s ≤ 1, with log max(1, A). *Found by:* PG-FK (G-FK-2,
  G-FK-3).
- **I-G26. Lemma 4.4's identity (p. 14, l. 717).** H_xy = h_r(x) + H_{0e₁}(h^{x,r,O}) holds almost surely for each
  fixed (x, r, O), not as an identity for every distribution (`segPairing_simField`). *Found by:* PG-SPX.
- **I-G27. Lemma 5.1 (p. 14).** The range of r in μ(B_r(x)) + ν(B_r(x)) ≤ Cr is not stated; the lemma is stated for
  positive measures of equal mass, but only probability measures are used. *Found by:* SV-G1 (G1-F19), PG-GML.
- **I-G28. Lemma 5.2 (p. 15).** The decomposition arc(P) − arc(S) = s_P(µ_P − µ_S) + (s_P − s)µ_S uses linearity of
  the pairing across measures, which is constructed only for segments: split at the chord point instead; the far case
  H > s omits the chord term L_ac (harmless); the coupling size after rescaling is 4H/s (G1-F20). *Found by:* PG-L52,
  SV-G1 (G1-F20).

*§§6–8 (pp. 16–26).*

- **I-G29. The minus chain (p. 17).** "Reflection about t = 1/2" maps the minus chain to the plus chain only when
  1/h_n ∈ ℤ. *Repair:* the point reflection z ↦ e₁ − z (`chainMinus`). *Found by:* G2-P6a (F1), G2-P6c.
- **I-G30. The per-edge loss (p. 17).** The bound C(|w|²/h + (R/τ)²h) needs the longitudinal coordinate of the anchor
  to be ≳ τ; it holds with c = 1/4 on every interval of (6.1) (`Jint_bounds`). *Found by:* G2-P6a (F4).
- **I-G31. Step 2 of Lemma 6.1 (p. 17).** "The maximum absolute coarse-edge error has L^q norm at most a constant times
  B_q" and "the endpoint nearer J has chord length comparable to τ" are used without detail. *Found by:* SV-G2.
- **I-G32. The "maximum inequality" (p. 22).** For the non-Gaussian U it is the elementary
  ‖max_{i ≤ N} X_i‖_q ≤ N^{1/q} max_i ‖X_i‖_q, which gives exactly G's threshold q > 32d/9. *Found by:* SV-G2 (F7.5),
  G2-P6c.
- **I-G33. (7.2) (p. 18).** Applying (7.1) with u = ℓ needs ℓ ≤ 1/2. *Repair:* (7.1) holds for all u ≥ 0, and (7.2)
  with C = 19 for every ξ ∈ (0, 1]. *Found by:* SV-G2 (F7.1), G2-LV.
- **I-G34. Proposition 7.2 (p. 19).** m_p and the event {R < M ≤ 2R} refer to "the" geodesic (measurability, I-G4);
  "(4.3) forces 0 < t < 1" needs 3Δ < (√2 − 1)R, read as 9b ≤ R; "Δ = o(S)" and the Markov step for "their
  intersection has positive probability" need detail. *Found by:* G2-P7c, SV-G2.
- **I-G35. Lemma 7.3 (p. 19).** "The basic concentration estimate gives E|e^X − 1 − X| ≤ Cξ²": (3.20)–(3.21)
  control only the metric summand of X; the Gaussian summand needs (2.3). *Found by:* G2-P7d.
- **I-G36. Lemma 7.4 (p. 20).** The proof assumes λ ≤ λ₀ < 1/8, which the statement does not; (7.9) needs L^{2p}
  bounds on the triangle defects, while Lemma 5.2 is an L² bound and the defects are never said to be Gaussian; the
  Markov step needs measurability of M. *Repair:* |1 − ξQ_ξ| ≤ √(2d)ξ forces λ ≤ 1/8 for small ξ; the defects are
  centred Gaussian (`hasGaussianLaw_triDef`). *Found by:* SV-G2 (F7.4), G2-P7e.
- **I-G37. Theorem B (p. 21).** (1.11) concerns Q_ξ alone, but its proof needs a strong metric at ξ and an
  almost-sure geodesic family; the case λ ≤ 0 needs ξ ≤ 1; Lyapunov's inequality needs M measurable. *Repair:*
  `theoremB_exponent_bound` with `R2.Inputs.strongAt_window` and the Borel geodesic selector. *Found by:* G2-P7f.
- **I-G38. Proposition 7.5 (p. 22).** "Absorb the fixed-p error into δ² by making ξ small" needs Lemma 7.1 with ε
  depending on C_q (`remainder_arith`); (7.14)'s geodesic-witness step also needs 9Δ ≤ R. *Found by:* G2-P7g (G-P7g-2,
  G-P7g-3), SV-G2.
- **I-G39. (7.11) (p. 22).** "Enlarging the prefactor covers the bounded remaining range 1 ≤ A < eC_d p₀^{1/3}"
  needs explicit constants (K = e^{p₀}, c = (eC)^{−3}). *Found by:* SV-G2, PG-A3.
- **I-G40. (7.4) on its cylinder (p. 19).** Stated without a constant and only sketched; the exact hypotheses are
  R ≤ |v| ≤ min(t, 1 − t) ≤ τ, with c = 1/3 (`detour_lower`). *Found by:* PG-AG.
- **I-G41. (8.1) (p. 23).** It holds only for small ξ depending on q. *Found by:* G2-P8a.
- **I-G42. Lemma 8.1 (p. 24).** The count 6(d − 1) of rounded endpoints over-counts (harmless); for the inward chain
  the signs of the "upper bound" sum must be checked. *Found by:* SV-G2 (F8.1), G2-P8b.
- **I-G43. Theorem C's proof (pp. 25–26).** κ is reused for q/4 − 4d − 1; "|t − t_s| ≤ τ_N + 5Δ" and (8.2) hold with
  2Δ; "these times are increasing in s" needs t_s := inf{t : P₁(t) = s} and the path to start on or below {x₁ = 0} and
  end on or above {x₁ = 1}. *Found by:* SV-G2 (F8.2), G2-P8c, G2-P8e.

*§9 (pp. 26–30).*

- **I-G44. Pinning h∘ψ (p. 29).** "h̃_k = h∘ψ_{u_k} − ⟨h∘ψ_{u_k}, σ_d⟩ has exactly the canonical pinned law on that
  ball" needs to be read modulo constants, with mean-zero tests supported in the ball. *Found by:* SV-G2 (F9.2).
- **I-G45. The orientation of O_θ (p. 27).** Not specified; it must send e₁ to cos θ e₁ + sin θ v
  (`bendPhi_midpoint`). *Found by:* SV-G2 (F9.4), G2-P9a, PR-C0.
- **I-G46. The norm (9.2) (p. 28).** It is stated for the pinned f; the dual Cameron–Martin bound needs no pinning.
  *Found by:* SV-G2 (F9.5).
- **I-G47. Propositions 9.1–9.2 (p. 27, p. 30).** "The 0-to-e₁ geodesic exists and is almost surely unique" is a
  hypothesis there; it should come from Lemma 4.1. *Found by:* SV-G2 (F9.6).
- **I-G48. The bends preserve the plane H (p. 27).** Only off the pole; all domains used lie in B(0, 3), where the
  denominator is bounded below (`bendDen_bendA_pos`). *Found by:* G2-P9a (P9a-I1).
- **I-G49. The Lipschitz half of (9.4) (p. 28).** "The same identity applies after differentiation in b" needs a
  mean-value inequality for the H_d-valued map b ↦ f_{b,R}, hence differentiability that G does not discuss.
  *Repair:* bound the difference directly (Faà di Bruno for the rescaled logarithm). *Found by:* G2-P9f (P9f-I1).
- **I-G50. Nets for (9.6) (p. 29).** Representatives must be chosen inside the index set, where the (9.4) bounds hold.
  *Found by:* G2-P9h.
- **I-G51. Measurability in Proposition 9.1 (p. 29, "p ≤ P[B_k(h + f)]").** The event lives on an extension of the
  probability space; G uses analytic sets and completions. *Repair:* the pairings of the coupled field on U_R are a.s.
  measurable functions of h (`measure_tube_le_lintegral_win`). *Found by:* G2-P9k.
- **I-G52. Measurability in Proposition 9.2 (p. 30).** A_r = {M ≤ r} is treated as an event, and B_r as universally
  measurable. *Repair:* window events (Borel after the σ₀ functional) and outer measures. "The two tubes lie in U_R"
  needs r < K_dR. *Found by:* G2-P9l (P9l-I1), SV-G2.

### 2.2 SIMPLER items

- **S-G1. Uniform estimates without the entropy bootstrap (§3, (2.7), (3.17)–(3.19)).** With uniform unit-scale
  moments in both regimes, the bootstrap and the Gaussian log-Sobolev inequality are not needed; (3.19) is Hölder
  (`G/Unif/`). *Found by:* SV-G1 (G1-F10), PLAN-G (PLAN-G-S1), LG-P (S-1), PG-MJ (PG-MJ-2).
- **S-G2. Moments of the metric (iv), p. 3.** All moments for every d ≥ 2 are available; the order restriction and
  its bookkeeping are not needed. *Found by:* SV-G1 (G1-F2).
- **S-G3. ℓ = |1 − a_ξ| ≤ √(2d)ξ (§1.2, (4.1)).** Hence ω = O(ξL²), Lemma 4.2's event is {Δ ≤ CξL}, and the
  ℓ log(e/ℓ) terms are superfluous. *Found by:* SV-G1 (G1-F3, G1-F16), PG-L42, PG-L43 (G-L43-2).
- **S-G4. No truncation before (3.20) (p. 11).** The Gaussian L<sup>p</sup> inequality needs only F ∈ L¹
  (`gaussian_Lp_inequality_of_integrable`); no fixed-parameter higher moments are needed. *Found by:* SV-G1 (G1-F14),
  PG-CC (PG-CC-1, PG-CC-3).
- **S-G5. Bessel as an upper bound (2.5).** §§3–5 use (2.5) only as an inequality. *Found by:* SV-G1 (G1-F7).
- **S-G6. No measurable geodesic choice in (3.16).** *Found by:* SV-G1 (G1-F13).
- **S-G7. (5.3) is not used.** *Found by:* SV-G1 (G1-F21).
- **S-G8. Lemma 3.1's net (3.10) and the scaling (3.8).** A fixed δ/4-net and the length property give
  J^{−q} ≤ Σ_z L_z^{−q} (`uniform_sepInf_moments_of_input`); only dilations about the origin are used. *Found by:*
  PG-INSC.
- **S-G9. The majorant's U (3.11), (3.14).** The inverse moment of one fixed crossing distance replaces the
  log-moments of F. *Found by:* PG-MJ (PG-MJ-1).
- **S-G10. Lemma 4.1 (pp. 11–12).** Differentiability at t is differentiability at 0 for h + tf; a countable family
  of bumps detects points of the geodesic image; only the pair (0, e₁) in global form is needed. *Found by:* PG-L41
  (PG-L41-2, PG-L41-3), PLAN-G (PLAN-G-S2).
- **S-G11. Lemma 4.3 by Ptolemy's inequality (p. 13).** One pointwise bound Φ ≤ log(1 + u²/(|x − y||t − s|)) covers
  both regions, with no derivatives and no truncation. *Found by:* PG-FK (G-FK-1).
- **S-G12. Lemmas 4.2, 4.3, 4.4, 5.1, 5.2.** Lemma 4.2 needs no sup |r^a − r| step; (4.7) can use A = 2B; Lemma 4.4's
  leading term is exactly r‖Z‖_q and all moments of X come from one exponential moment; (5.4) by the moment generating
  function with C = 2; Lemma 5.1 for every u ≥ 0 and every scale; Lemma 5.2's sub-case s/4 < H ≤ s is not needed; one
  fixed β in (3.22) suffices. *Found by:* PG-L42, PG-L43 (G-L43-3), PG-L44, PG-GML, PG-L52, PLAN-G (PLAN-G-S3).
- **S-G13. Theorem A's first sentence holds for every subcritical ξ (l. 143).** Lemma 4.1 needs no smallness.
  *Found by:* PG-A2.
- **S-G14. (1.13) and Theorem C's limit clauses (p. 26, p. 31).** (1.13) follows from Lemma 4.2's good event and (8.2)
  alone; the upper tail of ‖X‖∞ follows from ‖X_ξ‖∞ ≤ longDev + M_ξ/δ, and X(0) = X(1) = 0, ⟨X, e₁⟩ ≡ 0 from (1.13) and
  Portmanteau, without tightness. *Found by:* PG-A4.
- **S-G15. (1.7), (1.9) lower bounds and (1.14) (§10).** Only ξQ_ξ ≤ 2 on a window is needed, not Lemma 7.3
  (`exists_param_window`); (1.14) follows from M(η) ≤ s‖X‖∞ by two inclusions. *Found by:* PG-A5.
- **S-G16. The γ-transfer (p. 3, l. 133–137).** It needs only ξ_γ < γ < Lξ_γ eventually, not γ/ξ_γ → d; ξ_γ is
  unique. *Found by:* G2-P10d, AUD-G1 (G-A3).
- **S-G17. Lemma 7.1 and (7.2) (p. 18).** (7.1) for every u ≥ 0 with C_ε = 1 + 1/(2ε). *Found by:* G2-LV.
- **S-G18. Lemma 6.1 (pp. 17–20).** e^{1−λ} − e ≤ 8λe^{3/4} replaces the monotonicity argument for short edges; a
  tangent-line bound replaces the subinterval argument for long chords; finite chains and continuity replace a.s.
  summability; V needs no lower bound on q. *Found by:* G2-P6a (F2, F3), G2-P6c.
- **S-G19. Proposition 7.2, Lemma 7.3, Lemma 7.4, Theorem B, Proposition 7.5.** M^p ≤ ξ^pM^{2p} + ξ^{−p} replaces
  Cauchy–Schwarz off G_K (also in Prop 7.5); p > 16d/9 suffices in Prop 7.2; AM–GM decouples Lemma 7.3; Lemma 4.2's
  m_p → 0 and the separate sup_z|T(z)| step are not needed in Lemma 7.4 (`chain_lower_det`); the step "m ≤ C_dδ" is
  not needed for (1.6). *Found by:* G2-P7c, G2-P7d, G2-P7e, G2-P7f, G2-P7g (G-P7g-4).
- **S-G20. Lemma 8.1 (pp. 23–25).** Each level step is a signed sum of six triangle defects (`T_step`), so Lemma 5.2
  alone suffices (no transport lemma, no uniform-estimates input); no a.s. summability; no countable dense set.
  *Found by:* G2-P8b.
- **S-G21. Theorem C's proof (pp. 25–26).** An algebraic triangle-excess bound (`triangleExcess_lower`); (8.2) with
  2Δ by Cauchy–Schwarz and the clock identities (`abs_inner_sub_le`); a crude cell bound C τ^{1+κ}; W ≤ τ/100 from the
  chord bound; sup norms from the first moment of M (`maxDev_markov`, `big_prob`). *Found by:* G2-P8c, G2-P8e, PG-AG.
- **S-G22. Window events instead of internal minimizers (pp. 29–30).** Midline window events (Borel, scale
  invariant, deterministically disjoint) replace the events B_k, which need internal uniqueness and analytic sets; two
  disjoint windows give P(B_r) ≤ 1 − p. *Found by:* SV-G2 (F9.1, F9.7), G2-P9l (P9l-S2).
- **S-G23. (9.6) by a finite maximum (p. 29).** Only E max_{k ≤ N} L_{b_k} ≤ C_d uniformly in N is used; chaining in
  exponential form avoids (5.4) and the series (`lintegral_iSup_cmLik_le`). *Found by:* SV-G2 (F9.3), G2-P9h.
- **S-G24. (9.3) and (9.4) (pp. 27–28).** (9.3) holds for every r ≤ R with explicit K_d = 200, R_d = 1/1000; no
  trigonometry is needed; (9.4) follows from real-space scaling of L² norms in every d, with no Fourier change of
  variables and no smoothness in R at 0. *Found by:* G2-P9a (P9a-S1, P9a-S2), G2-P9e, G2-P9f (P9f-S1).
- **S-G25. Proposition 9.1's count and gauge (p. 29).** A cubic lattice of spacing 5r replaces a maximal separated
  family; additive constants never enter, since Cameron–Martin and the σ₀ functional read only mean-zero pairings.
  *Found by:* G2-P9k.
- **S-G26. No re-pinning of h∘ψ_u (p. 29, p. 30).** The coupled field already has the law of h
  (`isNormalizedLGF_snd_of_map_eq`); the pinned shift only needs to equal Q log σ_ψ on U_R. *Found by:* AUD-C0, PR-C4,
  G2-P9l (P9l-S1).
- **S-G27. (1.3) is used only for the unperturbed field (p. 3).** G §9 applies it only to the pinned h; continuous
  perturbations enter only inside [C]'s own reverse step; "Möbius" can be replaced by the distance-identity class
  (`bendS_dist_sq`, `isMobNbhd_bend`). *Found by:* SV-C (G-C2), PR-C0.

---

## 3. Cited works

### 3.1 [C], the conformal-covariance note (website version), G's input (1.3)

G uses [C] only in §9, for endpoint-fixing Möbius bends on whole-space fields, both directions, up to a positive
constant. That case is proved here for every d ≥ 2 (`Conformal/`). Findings in [C]:

- **C-F7 (GAP, external, bypassed).** Lemma 2.1 quotes interior smoothness [5, Theorem 8.3]; G's case does not need it.
- **C-F3 (IMPRECISE).** Proposition 3.4 (3.4) and Corollary 3.5 (3.12) claim two-sided closeness; the proof gives only
  the upper half, which is all that is used. *Found by:* SV-C, PR-C9, PR-C12, PR-C13.
- **C-F8 (IMPRECISE).** Corollary 3.5 applies Proposition 3.4 to an n-dependent field; proved uniformly over couplings
  (`core_seq`, `MobSmallScaleLE`). *Found by:* SV-C, PR-C9.
- **C-F1, C-F2, C-F6 (IMPRECISE).** Rotations are available only at Q = Q_d(ξ); Hypothesis 1.2 (ii) (one Borel rule
  for all inputs, simultaneously in f) is stronger than needed and is derived here from per-law locality
  (`universalLocalityRd`, `exists_isSigma0MetricRd`); d ≥ 3 is not needed beyond the inputs. *Found by:* SV-C, PR-C7,
  PR-C9, PR-C15.
- **C-F4, C-F5, C-F9 (SIMPLER).** Countable Gaussian pairings replace the Sobolev realization; the whole-space
  Möbius case in coupled form needs no domain family and no Liouville theorem; properness is already proved, so
  Lemma 4.5 reduces to confinement. *Found by:* SV-C, PR-C9, PR-C14.
- **Lemma 3.1 and its coupling.** The coupling exists only on an extension of the probability space
  (`exists_mobCoupling_extension'`) (IMPRECISE, PR-C4); merely conformal C¹ maps are Möbius in d ≥ 3 only by
  Liouville, which is never invoked — the distance-identity class suffices (IMPRECISE C1-2); C⁰ convergence suffices
  where "smoothly" is written (SIMPLER C1-1). *Found by:* PR-C1, PR-C4.
- **Lemma 3.3.** Subdivision points need not be moved; no information on ∂(ψ_nW) is needed (SIMPLER C8-1, C8-2); the
  hypothesis on ψ_n is used only through two consequences, one left implicit (IMPRECISE C8-3) (`internal_limsup_le`).
  *Found by:* PR-C8.
- **Proposition 3.4's proof.** Comparing on a fixed image domain with equal-law coordinates avoids Skorokhod and a.s.
  subsequences (SIMPLER C9-F1, `exists_exhaust_prob`); ϕ_n(W) eventually contains compact subsets of SW (IMPRECISE
  C9-F2); infinite internal distances are handled by a bounded transform (C9-F3, `exists_thetaE_internal_le`).
  *Found by:* PR-C9.
- **Lemma 4.1.** Dyadic radii and mesh ε²/(10d) suffice (SIMPLER C10-S1, `coverRd_prob`); the neighbourhood must be
  fixed before applying the hypothesis (IMPRECISE C10-I1, `coverLemmaRd`). *Found by:* PR-C10.
- **Lemma 4.2.** Weaker hypotheses on D₁, D₂ suffice and termination follows from a Euclidean step bound (SIMPLER
  C11-F1, C11-F2, `HigherDimLQGMetric.exists_sphere_exits`); the chain's end bound is 2ε (C11-F3). *Found by:* PR-C11.
- **Lemma 4.3 and 4.4.** The law identification in (4.9) is not needed (SIMPLER C12-F1); measurability of the events
  (4.7) and G_{z,r} holds only up to null sets and needs continuity (IMPRECISE C12-F2, C13-I1); the coanalytic
  machinery of the planar library is not needed (SIMPLER C13-S1, C13-S2); the constant is independent of the map
  (C12-F3). *Found by:* PR-C12, PR-C13.
- **Proposition 4.6 and §5.** The step construction is replaced by a supremum argument; (4.12)–(4.13) are used only in
  weaker forms (SIMPLER); the event {E ≤ C D_U} need not be measurable for real C, so C is improved along countably many
  steps (IMPRECISE, `mobCovLE_of_biLip_improve`); the reversal needs one more Weyl step (IMPRECISE, `mobCovRd_of_oneSided`).
  *Found by:* PR-C14, PR-C15.

### 3.2 [3], F's planar source (route not taken)

The survey of the route through [3] (blueprint R3; [3] has 47 pages and no website version) recorded **two GAPs** — Proposition 6.1's
proof asserts that every constant of [DG21, §§2.2–3.4] is uniform in ξ (R3-G1), and §§8.3–8.4 cite the channel and
gate arguments of [DG22, §5.4, Lemmas 5.23–5.25] with only the new clearances written out (R3-G2) — eleven IMPRECISE
items (R3-I1 to R3-I11: path classes, normalizations, corrections of an earlier work, the profile's modulus, a
text-version exponent, Lipschitz norms, a thin-geodesic constant, the calibration (8.4), a citation of a supercritical
paper for subcritical geodesic uniqueness, the tower form of (10.2), an uncited corrected recurrence) and three SIMPLER
items (R3-S1 to R3-S3). These are findings in [3], not in F, and the formalization does not use [3] (F-G2).

### 3.3 Other website manuscripts

- **The parameter-Hölder-continuity paper** (`lqg-parameter-holder-continuity.pdf`, (3)/(92)): its increment bound
  holds on compact I ⋐ (0, ξ_c) with constants depending on I, so it is not uniform as a ↓ 0 and cannot replace [4]'s
  comparison in F §7 (IMPRECISE). Not used. *Found by:* RS-B (4), blueprint RB (F-RB-4).

---

## 4. Not listed

Findings about the project's own documents and interfaces, which are not flaws of F or G: the route documents for the
planar leads (RB-LEAD2-1 to -4, LEAD-ABC-1 to -3, LEAD-DG-1 to -4, LEAD-EF-1 to -5, AUD-R2-1), the blueprint rows and
plan dependency lists (RB-GEN-1/2, RB-L41-1/2, RB-P37V-1/2, RB-FAT2's normalization item, PF-SLAB-3, PF-FACE's plan
item, PF-CF-2, T12-1, the planned coefficient of Lemma 6.1 in G2-P6c and G-P7g-1, G2-P7e item 6, PG-IN2, PF-510's and
PF-ALPHA's dependency notes), the Lean interface of the higher-dimensional continuity release (F-RB-5, RB-WIN-1), and a
ruling's reference to a theorem name (LEDGER).
