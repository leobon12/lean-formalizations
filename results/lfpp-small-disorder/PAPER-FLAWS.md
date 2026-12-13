# Paper flaws: The small-disorder constant for exponential metrics of the whole-space log-correlated field

Every flaw the formalization found in the paper (SD) and in the accompanying manuscripts it cites, collected from the statement audits, the surveys, the proof-plan audits, the packet reports and the seal audit, with duplicates merged. Back to the [guide](README.md).

Each item says how it was settled: **proved** (the missing step is a Lean theorem), **avoided** (the formal route does not
need it) or **not used** (outside what Theorem 1.1 consumes). No statement of SD was found false as printed. Line numbers refer to the text extractions of the pinned PDFs (SD: SHA-256 `910c4a7f…`). The labels in parentheses name the report or audit that found the flaw.

**SD.**
- **GAP (l. 61–74, (1.4)–(1.5); L1-F2, G1 §8 SD-15):** SD cites [1] App. A, which gives the exponent in probability for a band
  field. The step from there to the lower median of the *mollified* field is not written. **Proved:** B4,
  `P_B4_bridge_median_exponent`.
- **GAP (l. 510, §2.6; `SD:eq2.4#m-component`):** "The same convexity comparison applies" to m components is not written.
  **Avoided:** U4's covariance domination holds for m components by Jensen over sites and copies, and Route U runs on finite
  Gibbs sums (`P_U7_routeU_finite`).
- **GAP (l. 277, 405; `SD:eq2.4#field-growth`):** the subquadratic growth and the integrable envelope are asserted without
  proof. **Avoided:** no continuous field is used.
- **GAP, minor (l. 274–276; `SD:eq2.4#bounded-interp`):** Gaussian interpolation for continuum integrals. **Avoided:** at
  finite index the interpolation needs no truncation (U7).
- **GAP, numerical (l. 659–676, 715–752; (3.7), (3.10)–(3.13), J_*; `SD:eq3.7`, `SD:s3.3-k2-bound#*`):** the integer sum
  over 65,536 cells, the rationals, the enclosures and the substitution are asserted as the output of a script (l. 751–752)
  that is not supplied. **Proved** with our own exact certificates (LS5):
  - `CellCert.cSum_eq` / `P_LC_cGeo_cert` (H₀ = 3, 4,096 cells);
  - `LD.P_LD_J2_cert`, with the one-sided bounds (3.11);
  - the substitution `LE.substitution`.
  The decimal threshold is paired with the certified lower enclosure, not with SD's 35-digit value.
- **IMPRECISE (l. 38, 79–100):** k_d is written without φ, although φ is fixed per d and (1.9) varies d (ST-LS, AUD-STLS-1/2,
  G1 §8 SD-14). **Settled:** the frozen statement asserts one `k` for every φ (LS8). It is proved because the median exponent
  is 1 − ξQ_d(ξ), with no φ.
- **IMPRECISE (l. 30–35):** centring is left implicit, and "the representative whose average over ∂B₁(0) is zero" needs the
  sphere average of a distribution as an L²/a.s. limit (AUD-STLS-1/2). **Settled** by the host carriers (`IsWholeSpaceLGF` is
  centred, and `sphereAvg` is defined in the host).
- **IMPRECISE (l. 59–61, (1.4)):** measurability of D is not mentioned, and "med" is not unique (AUD-STLS-1, ST-LS).
  **Proved:** `measurable_lfppDistance_sdField` (rational polygons, `HigherDimLFPP.lfppDistOn_eq_iInf_ratPoly`). The lower
  median is used.
- **IMPRECISE (l. 61, 73–74):** (1.5) is stated for "sufficiently small ξ" but holds for every ξ > 0 (L1-F5). **Proved** for
  every ξ > 0; the statement keeps `∃ ξ₀`.
- **IMPRECISE / SIMPLER (l. 85):** existence and positivity of k_d are attributed to [1] *and* [2]. **Settled:** [2] is not
  needed. Positivity follows from SD's own lower bound (3.14) + (3.8) (L1-F4).
- **IMPRECISE (l. 217–220, (1.22); L2-F1, L2-F2):** (1.22) needs [2] Theorem 1.1, not only Prop 3.2 + Thm 4.1, and the
  separable realization is at [2] l. 417–424. **Avoided:** route S1 needs only the one-sided inequality at l. 527.
- **IMPRECISE (l. 209, (1.21); l. 447):** "lim_{T→∞}", the "separable realization" and the sup over the uncountable V_{n,d}
  (SD-3, L2-F4, LS-INPUTS IMPRECISE-2). **Settled:** the finite-family sup form, with sup_T = limsup_T by concatenation on
  H¹₀. The limit is never needed (U10).
- **IMPRECISE (l. 271, 294, 364):** "lim" in (2.4), (2.7) and (2.10). Once [5, 6] are not used, no limit is shown to exist
  (G1 §8 SD-4; BAK6 IMPRECISE-2). **Settled:** only one-sided bounds are stated and used: (2.4) at finite N, the Guerra upper
  half of (2.7), and (2.10) as an upper bound.
- **IMPRECISE (l. 356, (2.10)):** the passage ∫_{z_β}^q K_h(H) → ∫₀^q is not written. **Proved:** K > 0 (`U8.Kterm_le`).
- **IMPRECISE (l. 436, (2.15)):** "pinned" must mean pinned at both ends, H¹₀ (LS-SURVEY-PF IMPRECISE-1). **Settled:** the
  path class `DyPath` is pinned at both ends.
- **IMPRECISE (l. 389, (2.12)):** the statement is true, but its one-line justification fails (LS-SURVEY-PF IMPRECISE-4).
  **Proved:** `P_U9_Kres_le`.
- **IMPRECISE, harmless (l. 465–483, §2.5):** the trial f_ε is given only on [0, ∞) (U11). **Settled:** a C¹ extension by the
  integral of the slope. It gives the same leading constant C∞.
- **IMPRECISE (l. 537, 583–590):** Proposition 3.1's symmetric measurable selector needs null ties and sign symmetry, and
  (3.5) uses a different hypothesis than the proposition states (LS-SURVEY-PF IMPRECISE-6). **Proved differently:**
  `LB2.prop31_sym`, by sign-flip averaging. SIMPLER: the premise 0 ∈ F is never used (GRAPH-LS-X5).
- **IMPRECISE (l. 601, 614–627):** the "pinned atom" is undefined, and G₂ is used off ⋃V_{n,2} (G1 §8 SD-9, LB2).
  **Settled:** atoms in H¹₀ with φ ≥ 0, and a PSD kernel for scalar paths.
- **IMPRECISE, minor (l. 631–660, 764–765):** §3.2 silently specializes to ϕ = t(1 − t), and the amplitude scaling in (3.14) is
  applied at the finite level (GRAPH-LS-X5). **Settled:** the headline uses t(1 − t), and (3.14) comes from the sealed
  `HigherDimLFPP.dimension_comparison`.
- **IMPRECISE (l. 537, 773, 1190–1198):** the amplitude √(cv) in Props 3.1 and 4.1, and Prop 4.1's implicit premises (at least
  two paths, E ≤ 1, c ≥ c_n) at (5.27) (G1 §8 SD-18, X6 IMPRECISE-8). **Settled:** checked against the PDF, and the premises
  are explicit in `P_P4_prop41`.
- **IMPRECISE (l. 974–999, (5.8)–(5.10); G1 §8 SD-10…13; AUD-HESS R1, R2):**
  - Q's finiteness is never stated, and its ε-dependence is suppressed;
  - l. 979 restricts to µ₀ > 0, while the route needs µ₀ ≥ 0;
  - the integrand of (5.10) is not shown to be integrable;
  - "inf_{s>0}" is written over ℝ.
  **Settled:** Lemma F, continuity of the integrand, the infimum over the subtype `Set.Ioi 0`, and per-family statements with
  `0 ≤ µ0`.
- **IMPRECISE (l. 974–999):** (5.8) uses that P_{β,q}(ζ) does not depend on the cut q*, which §2 does not prove, and §5.2 rests
  on the hard Parisi half from [5, 6] (LS-SURVEY-PF5 I1–I2, LS-SURVEY-IN IMPRECISE-3). **Avoided:** Theorem HESS
  (`P_H8_thmHESS`) uses no Parisi formula.
- **IMPRECISE (l. 1042, 1044–1045):** the text drops the square in e^{−n²} (the PDF has it), and "lower/upper tail" refer to
  u > 1 and u < ε² (P5c). **Proved** in the PDF form.
- **IMPRECISE, cosmetic (l. 494, 1088, 1181):** (2.20)'s α-minimization is consumed separately; Prop 5.1's proof
  under-cites; (5.25)–(5.26) over-cite (G1 §8 SD-21, X6 IMPRECISE-3/7). **No effect.**
- **SIMPLER** (each is used by the Lean proof):
  - only the liminf direction of the Laplace step (2.13) is needed;
  - the §5.2–5.5 exhaustions (l. 936–937) are unnecessary;
  - the periodic-image positivity (l. 1013–1014) follows from a closed form;
  - the random cut and the measurable maximizer of §5.5 (l. 1061–1087) are replaced by a finite-family embedding
    (`P5e.gEM_per_le_Seps`);
  - Dudley's integral for (5.24) is replaced by an energy-norm net with the explicit C = 100 (`Modulus.modulus_le`);
  - the E3 headline does not need (5.21);
  - z_β needs only existence, and B′(∞) = 0 follows from convexity (U8);
  - Jensen on `DyPath` suffices for (2.15) (U10);
  - a one-dimensional quadrature for p(0) replaces the Hermite expansion in (3.12) (LS-INPUTS SIMPLER-3).

**[1].** The flaws found in [1] itself were repaired in the HigherDimLFPP audits. The following concern its use here:
- **IMPRECISE ([1] Lemma A.1, l. 1340–1395):** the unit-sphere normalization is treated only in d = 2, with a smooth ν_*
  otherwise. **Proved:** σ₁ has finite logarithmic energy, so the difference is one Gaussian constant (B2/B4).
- **IMPRECISE ([1] l. 107, 1308):** App. A.1 fixes the kernel, while the bridge uses exponents at two kernels (R1-F2).
  **Settled:** the sealed `HigherDimLFPP.theorem11` holds for every admissible kernel.
- **IMPRECISE (HA1-F2):** an expected sup over the uncountable V_{n,d}. **Settled:** the finite-family form.
- **SIMPLER ([1] l. 92):** positivity of κ_d does not need the planar input; it follows from SD's own lower bound.
- **IMPRECISE ([1] l. 502–510):** Lemma 3.4(b) is not the penalized bound LS-INPUTS cites (INP-1). **Not used:** that is
  route R, which was not built.

**[2]** is not used. Its flaws L2-F5 to L2-F9 are kept in the development records (the survey of [2]).

**Route documents** (the BAK5/BAK6 surveys, LS-HESS and the plan). These are not SD's text, but they were the actual proof
sources:
- **GAP (`RU:U8#Afull-matches-BAK5`, BAK5 l. 242, 247; F3):** A^full is never written down or matched to [5] (3.15).
  **Proved differently:** the pointwise Bregman inequality `P_U6_parisi_ge_Afull`, without [5] §3. [5]'s top-matching
  multiplier fails pointwise in 12,948 of 20,000 random cases.
- **GAP (`RU:U7#per-shell`, BAK5 l. 236–247; F6):** the per-shell constant uniform in λ. It is **false as stated**: it fails
  as r ↓ 0 at fixed δ, and it holds on [r₀, R₀] (AUD-U7 R-2). **Avoided:** the explicit-λ `P_U4_shell_bound`, the
  cube–Jensen `P_U5_cavity_cube`, and multipliers ≤ β³ in `P_U7_routeU_finite` (PACKETS-LS §2.2; AUD-U7 VALID WITH REPAIRS).
- **GAP (AUD-U7 R-1, the plan's U7 card):** counting the inner region with Euclidean packing loses ½ log n per coordinate.
  **Settled:** U7 bounds the inner region through U4 at k = 0, a variant of R-1.
- **GAP (BAK5 F7, F9; BAK6 F13, F14, l. 317):** the innermost piece, the tail variance, a continuous realization of W, and "K
  Lipschitz, easy". **Proved or avoided:** `P_U1_Kres_lipschitz`; Poincaré at finite index with no truncation (U7); finite
  Gaussian vectors only.
- **IMPRECISE, material (BAK5 F1, l. 212, 232):** θ is normalized by +ξ̄(0), so the literal remainder exceeds the sharp one by
  ½B̃(2r). **Proved:** the sharp remainder (U3/U4).
- **GAP in the plan (LS18):** LS-HESS's Prop SL (ii) with Lemma A2, and Lemma T5, had no headline. **Proved:**
  `P_H6_balanced_vector_whp`, `P_H4b_restrictedHess_law`.
- **IMPRECISE (AUD-HESS R1–R3):** `⨅ s > 0` over ℝ is 0 for a positive integrand; the `.toReal` forms need 0 < µ₀; one
  numerical table was conservative. **Settled** in every headline (LS7).
- **GAP, minor (LS-L1, `L1:N3#ratpoly-inf`, `L1:N7#block-tail`):** each was justified only by a Lean pointer. **Proved:**
  `lfppDistance_eq_iInf_ratPoly_cube` (B1) and `sdB3_sup_tail` via `HigherDimLQGMetric.vecSup_tail` (B3).

The per-slice lists, with every IMPRECISE item of the route documents, are kept in the development records (the global graph review, §8).

