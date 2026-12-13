# Small-parameter exponential metrics in every dimension d ≥ 2: first-order fluctuations and transverse geodesics

A Lean formalization of two companion papers, developed under Leonardo Bonanno's direction with AI assistance:

- **F**: *Almost sure and L<sup>p</sup> first-order fluctuations of exponential metrics in every dimension* (PDF of
  26 October 2026, 21 pages; SHA-256 `d1b1c411fc1df728d6d6edee09cbbbb71bb3e434a4689499b4f34249cb33c782`; AI-generated
  and unrefereed): **Theorems 1.1 and 1.2 and Corollary 8.2**.
  [Paper](https://leobon12.github.io/papers/lqg-2026-10-26/almost-sure-first-order.pdf)
- **G**: *The transverse scale of small-parameter exponential geodesics* (PDF of 26 October 2026, 32 pages; SHA-256
  `c728a556a104a215957f3b10a630c3b20af93e78cbb54782e5f62b5a6501a7c0`; an AI-assisted research manuscript, unrefereed):
  **Theorems A, B and C**.
  [Paper](https://leobon12.github.io/papers/lqg-2026-10-26/higher-dimensional-geodesics-revised.pdf)

The formalization proves all six results **in full, for every dimension d ≥ 2, with no assumptions**: each theorem
depends only on `propext`, `Classical.choice` and `Quot.sound`. Both papers state their higher-dimensional conclusions
as conditional on other manuscripts (F: the strong-metric characterization and a higher-dimensional comparison theorem;
G: the characterization [U] and the conformal-covariance note [C]). Nothing is assumed here:

- the characterization, the parameter-continuity theorem and its comparison estimates come from the fully proved
  [higher-dimensional exponential metrics](../higher-dimensional-lqg-metric/) and
  [higher-dimensional LQG continuity](../higher-dimensional-lqg-continuity/) releases (`HigherDimLQGMetric`,
  `HigherDimLQGContinuity`);
- the conformal covariance (1.3) that G imports from [C] is proved here for every d ≥ 2 (`Conformal/`);
- F's planar route imports six results of a 47-page manuscript that no library contains. It is replaced by a port of
  the d ≥ 3 continuity argument to d = 2 (`R2/`), so one proof of F's parameter control serves every d ≥ 2.

The planar predecessors of both papers, already in this repository as
[first-order fluctuations of small-γ LQG distance](../gaussian-lqg-distance/) (`GaussianLQG`) and
[small-parameter LQG geodesics](../small-parameter-lqg-geodesics/) (`SmallGammaGeodesics`), are imported and unchanged.

[F Theorem 1.1, almost surely](../../SmallParameterAllDim/Frozen/F/Thm11AS.lean#L52-L70) ·
[in L<sup>p</sup>](../../SmallParameterAllDim/Frozen/F/Thm11Lp.lean#L51-L75) ·
[G Theorem A, (1.6)](../../SmallParameterAllDim/Frozen/G/MomentBound.lean#L49-L60) ·
[G Theorem C](../../SmallParameterAllDim/Frozen/G/PathTightness.lean#L49-L62) ·
[Frozen statements](../../SmallParameterAllDim/Frozen/) ·
[Providers](../../SmallParameterAllDim/Frozen/Provider/) ·
[Paper flaws](PAPER-FLAWS.md) · [Focused certificate](Check.lean)

## The theorems

**Setting.** Fix d ≥ 2. h is the whole-space log-correlated Gaussian field of ℝ^d with unit-sphere average zero, on any
probability space (`IsNormalizedLGF h P`). For ξ > 0, Q_ξ = Q_d(ξ) is the LFPP distance exponent (`distExp d ξ`), and a
*strong metric at (ξ, Q)* is an exponential metric of the higher-dimensional characterization (`IsStrongExpMetric d ξ Q
E`: measurability, length metric, locality, Weyl scaling, translation and dilation covariance with exponent Q). In
d = 2 it is the Gwynne–Miller LQG metric. The parameters are linked by Q_d(ξ) = d/γ + γ/2 (`IsParam d γ ξ`, F (1.7)).
F's limit objects are H_d = ⟨h, μ_[0,e₁]⟩, the pairing of h with the uniform probability measure on the segment
[0, e₁] (`segPairing`), and L_h(x, y) = |x − y|⟨h, μ_[x,y]⟩ (`segLenPairing`).

**F Theorem 1.1.** Let d ≥ 2.

1. *Almost surely ((1.8)–(1.9)).* There are γ₁ ∈ (0, √(2d)] and one jointly measurable family D^γ, 0 < γ < γ₁, of the
   metrics normalized by med D^γ_h(0, e₁) = 1, a version at each γ of every such strong metric and almost surely
   continuous in γ up to a deterministic positive factor, such that almost surely
   (D^γ_h(0, e₁) − 1)/γ → H_d/d as γ ↓ 0 through all real γ, and for every 0 < β < β_d the difference is O(γ^β), with
   β₂ = 1/512 and β_d = 1/24 for d ≥ 3.
2. *In L<sup>p</sup> ((1.8), (1.10)).* For every 1 ≤ p < ∞, (E_h(0, e₁) − 1)/γ − H_d/d → 0 in L<sup>p</sup>, uniformly
   over the normalized strong metrics E at the parameters of γ and over probability spaces; for every r < 1/24 its
   L<sup>p</sup> norm is at most Cγ^r for small γ.
3. *The limit law ((1.11)).* H_d/d has law N(0, v_d) with v_d = d⁻²(3/2 + 2∫₀¹ j_d(te₁) dt − c_d) > 0, and v₂ = 3/8.

**F Theorem 1.2** (d = 2). There is a family as in Theorem 1.1 such that almost surely, for every compact K ⊂ ℝ² and
every β < 1/512, sup_{x,y ∈ K} |(D^γ_h(x, y) − |x − y|)/γ − L_h(x, y)/2| = O(γ^β) as γ ↓ 0. For every compact K and
1 ≤ p < ∞ this supremum is a.e.-measurable and its L<sup>p</sup> norm is at most Cγ^{1/512}, uniformly over the
normalized strong metrics.

**F Corollary 8.2.** Let d ≥ 2 and q_d the median of min_{y ∈ [0,1]^{d−1}} ⟨h, μ_[(0,y),(1,y)]⟩. Then q_d < 0, and
for the metrics normalized by the median of the unrestricted distance between the opposite faces {x₁ = 0} and
{x₁ = 1} of the unit cube, (D^γ_h(0, e₁) − 1)/γ → (H_d − q_d)/d almost surely (for one family as above) and in every
L<sup>p</sup> (uniformly over the normalized strong metrics).

For G, D(ξ) is a strong metric at (ξ, Q_ξ) for each ξ in some interval (0, ξ₀), η(ξ) is any family of constant-speed
D(ξ)-geodesics from 0 to e₁ (each holding almost surely, measurable or not), M_ξ = max_t dist(η(t), [0, e₁]) is the
transverse height (`maxDev`) and a_ξ = ξQ_ξ (`aXi`). Constants depend only on d (and on p, q, ε); thresholds may also
depend on the family D.

**G Theorem A.** Let d ≥ 2.

- For every small ξ the geodesic from 0 to e₁ exists and is almost surely unique; a measurable choice exists, and every
  almost-sure choice is a.e.-measurable.
- (1.6) E M_ξ^p ≤ C ξ^{2p/3} for every p > 0.
- (1.7) P[M_ξ ≤ aξ^{2/3}] ≤ C a^{d−1} for a ∈ (0, 1].
- (1.8) M_ξ/ξ^{2/3} is tight and bounded away from 0 in probability; E (M_ξ/ξ^{2/3})^{−q} ≤ K for 0 < q < d − 1.
- (1.9) ¼e^{−CA³} ≤ liminf P[M_ξ > Aξ^{2/3}] ≤ limsup P[M_ξ > Aξ^{2/3}] ≤ Ce^{−cA³} for A ≥ 1, as ξ ↓ 0.
- (1.10) Weak subsequential limits ν of the laws of M_ξ/ξ^{2/3} exist, and every one satisfies ν[0, a] ≤ C a^{d−1}
  and ¼e^{−CA³} ≤ ν(A, ∞) ≤ Ce^{−cA³}.
- The same conclusions hold in the γ-parameterization ξ = ξ_γ, Q_d(ξ_γ) = d/γ + γ/2, at scale γ^{2/3}, and the
  exponent 2/3 is selected: M/γ^s → 0 in probability for s < 2/3, and P[M/γ^s ≤ K] → 0 for s > 2/3 and every K.

**G Theorem B.** −Cξ² ≤ 1 − a_ξ ≤ Cξ^{4/3} for small ξ (with (1.6) above).

**G Theorem C.** The rescaled path X_ξ(t) = (η(t) − te₁)/ξ^{2/3} is a.e.-measurable and its laws are tight in
C([0, 1], ℝ^d) along every sequence ξ_n ↓ 0 ((1.12)); sup_t |X_{ξ,1}(t)| → 0 in probability ((1.13)); every
subsequential limit X has X(0) = X(1) = 0 and first coordinate 0, P[‖X‖∞ ≤ a] ≤ C a^{d−1} and
¼e^{−CA³} ≤ P[‖X‖∞ > A] ≤ Ce^{−cA³} ((1.14)).

Two statements, copied from the frozen files (namespaces `SmallParameterAllDim` and `SmallParameterAllDim.STG`, with
`open MeasureTheory Filter Topology Set` and `open scoped ENNReal`):

```lean
theorem theorem11_as :
    ∀ d : ℕ, 2 ≤ d →
    ∃ γ₁ : ℝ, 0 < γ₁ ∧ γ₁ ≤ Real.sqrt (2 * d) ∧
    ∃ D : ℝ → DistRd d → C(Rd d × Rd d, ℝ),
      IsCommonFieldFamilyS d (IsLowerMedianOne d) γ₁ D ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistRd d), IsNormalizedLGF h P →
        ∀ᵐ ω ∂P,
          Tendsto (fun γ : ℝ => (D γ (h ω) (0, e₁ d) - 1) / γ) (𝓝[>] 0)
            (𝓝 (segPairing (h ω) 0 (e₁ d) / d)) ∧
          ∀ β : ℝ, 0 < β → β < betaD d →
            (fun γ : ℝ => (D γ (h ω) (0, e₁ d) - 1) / γ - segPairing (h ω) 0 (e₁ d) / d)
              =O[𝓝[>] 0] fun γ : ℝ => γ ^ β :=
```

```lean
theorem moment_bound :
    ∀ (d : ℕ), 2 ≤ d → ∀ p : ℝ, 0 < p → ∃ C : ℝ,
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∃ ξ₁ : ℝ, 0 < ξ₁ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
    ∀ ξ ∈ Ioo (0 : ℝ) ξ₁,
      ∫⁻ ω, ENNReal.ofReal (maxDev d (η ξ ω)) ^ p ∂P ≤ ENNReal.ofReal (C * ξ ^ (2 * p / 3)) :=
```

**The Lean names.** All 97 frozen declarations are in [`Frozen/`](../../SmallParameterAllDim/Frozen/), one per file:
21 definitions and 76 theorems.

| Paper | Lean (`SmallParameterAllDim.`…) | File in `Frozen/` |
|---|---|---|
| F Theorem 1.1, a.s. (1.8)–(1.9) | `theorem11_as` | `F/Thm11AS.lean` |
| F Theorem 1.1, L<sup>p</sup> (1.8), (1.10) | `theorem11_lp` | `F/Thm11Lp.lean` |
| F (1.11) and v₂ = 3/8 | `theorem11_law`, `firstOrderVar_two` | `F/Thm11Law.lean`, `F/VarianceTwo.lean` |
| F Theorem 1.2 | `theorem12_as`, `theorem12_lp` | `F/Thm12AS.lean`, `F/Thm12Lp.lean` |
| F Corollary 8.2 (with q_d < 0) | `corollary82_as`, `corollary82_lp` | `F/Cor82AS.lean`, `F/Cor82Lp.lean` |
| F Lemma 2.1 (continuous version of the pairing) | `segPairing_spec` | `F/SegPairingSpec.lean` |
| F companions: non-vacuity, uniqueness of the common-field family | `nonvacuity`, `commonField_indist`, `IsCommonFieldFamilyS.mono`, `indist_small` | `F/NonVacuity.lean`, `F/CommonField*.lean`, `F/IndistSmall.lean` |
| G Theorem A: geodesic, (1.6), (1.7) | `STG.geodesic_ae_unique`, `STG.moment_bound`, `STG.small_height` | `G/GeodesicAeUnique.lean`, `G/MomentBound.lean`, `G/SmallHeight.lean` |
| G Theorem A: (1.8), negative moments | `STG.tight_separation_upper`, `STG.tight_separation_lower`, `STG.neg_moments` | `G/TightSeparation*.lean`, `G/NegMoments.lean` |
| G Theorem A: (1.9), (1.10) | `STG.upper_tail_limsup`, `STG.upper_tail_liminf`, `STG.limit_laws_upper`, `STG.limit_laws_lower`, `STG.subseqLawLimit_exists` | `G/Tails*.lean`, `G/LimitLaws*.lean`, `G/SubseqLawLimitExists.lean` |
| G Theorem A: γ-parameterization | `STG.*_gamma*` (nine theorems), `STG.subseqLawLimit_exists_gamma`, `STG.gamma_param_nonempty` | `G/*Gamma*.lean` |
| G Theorem A: selection of the exponent | `STG.exponent_selection_lt`, `STG.exponent_selection_gt` | `G/ExponentSelection*.lean` |
| G Theorem B (1.11) | `STG.exponent_bound` | `G/ExponentBound.lean` |
| G Theorem C (1.12)–(1.14) | `STG.path_tightness`, `STG.longitudinal_vanishing`, `STG.path_limit_laws_upper`, `STG.path_limit_laws_lower` | `G/PathTightness.lean`, `G/LongitudinalVanishing.lean`, `G/PathLimitLaws*.lean` |
| G companions | `STG.hypotheses_nonempty`, `STG.shared_constants_of_split`, `STG.shared_constants_gamma_of_split`, `STG.SplitEquiv.*` (eight) | `G/HypothesesNonempty.lean`, `G/SharedConstants*.lean`, `G/Split/` |

The other 23 theorems are sanity lemmas about the definitions (`F/Sanity/`, `G/Sanity/`), for example
`betaD_two : betaD 2 = 1/512` and `maxDev_straightPath : maxDev d (straightPath d) = 0`.

**Statement conventions** (approved by the statement audits AUD-F1, AUD-F2, AUD-F3 for F, AUD-G1, AUD-G2, AUD-G3 for
G, and AUD-C0 for the conformal vocabulary):

- *Parameters.* ξ is defined by the single equation Q_d(ξ) = d/γ + γ/2 in every dimension (`IsParam`). In d = 2 this
  is Gwynne–Miller's ξ_γ = γ/d_γ (`distExp_two_xiGamma` in [`Bridge/DistExpTwo.lean`](../../SmallParameterAllDim/Bridge/DistExpTwo.lean)).
  For d ≥ 3, F's "d_γ = the metric Hausdorff dimension" is neither used nor defined.
- *F's metrics.* The L<sup>p</sup> statements hold uniformly over every strong metric at the parameters of γ with the
  given normalization. The almost-sure statements assert one common-field family (`IsCommonFieldFamilyS`): jointly
  measurable, a version of every such metric at each γ, and almost surely continuous in γ up to a deterministic positive
  factor, as F's own constructions are. Any two such families agree on one almost-sure event for all γ
  (`commonField_indist`), so the statement does not depend on the construction.
- *Medians* are lower medians under the law of the normalized field (`IsLowerMedianOne`, `IsFaceMedianOne`). The face
  distance of Corollary 8.2 is the unrestricted whole-space distance, as F p. 3 prescribes for all set distances.
- *Pairings.* `segPairing` is the limit of mollified pairings; `segPairing_spec` (F Lemma 2.1) says that almost surely
  the limit exists at every pair of endpoints and is continuous, so suprema over compact sets and the minimum defining
  q_d refer to F's continuous version.
- *G's quantifiers.* Each clause holds for every almost-sure geodesic family, not only for a measurable selection.
  Constants are chosen before the family of metrics, thresholds after it. The clauses that use the conformal covariance
  (1.3) are separate frozen theorems (the lower halves). The eight `SplitEquiv` theorems prove each split pair equivalent
  to the joint clause, and `shared_constants_of_split` shows that one pair (c, C) serves (1.7), (1.9), (1.10) and (1.14),
  as G prints them. Weak subsequential limits are defined by bounded continuous test functions (`IsSubseqLawLimit`).
- *Docstrings.* The statement text of every frozen file was fixed before the proofs. Its header therefore still says
  "State DRAFT_SORRY" and refers to development files that are not part of this release. Every theorem anchor is sealed:
  its body is `by exact` its provider.

**Not covered.** Nothing in F's Theorems 1.1 and 1.2 and Corollary 8.2 or in G's Theorems A, B and C is omitted.
Several internal theorems are stronger than the printed statements: F's Proposition 7.1 for every β < 1/16 in every
d ≥ 2 (`F.prop71_pathwise_sixteenth`), the exponent rate α(ξ) = 1 + O(ξ^{1+1/16})
(`F.phiXi_sub_one_rate_sixteenth`), the L<sup>p</sup> rate of Theorem 1.1 for every r < 1/8 (`F.rate_all`), the
L<sup>p</sup> half of Theorem 1.2 in every dimension (`F.theorem12_lp_all`) and v_d ≥ (1 − log 2)/(2d²)
(`FLaw.firstOrderVar_pos`).

## What the formalization found

No statement of F or G was found false. [PAPER-FLAWS.md](PAPER-FLAWS.md) lists every GAP (a step the text does not
justify), IMPRECISE item (a statement or step that needs a missing hypothesis or a precise reading) and SIMPLER item (a
shorter or weaker-input route the proofs took) recorded during the project, with the Lean repair: in F, 4 GAPs,
22 IMPRECISE and 29 SIMPLER items; in G, no GAP, 52 IMPRECISE and 27 SIMPLER items; and the findings in the works they
cite. The most substantial items are in F:

- **Corollary 8.2 rests on an unavailable input.** The proof cites the face-median expansion of another manuscript,
  and the unique median of the face minimum M_d and q_d < 0 are not proved. Proved here in every d ≥ 2:
  `faceMin_median_unique` and `faceMedian_neg` ([`F/FaceMedian.lean`](../../SmallParameterAllDim/F/FaceMedian.lean)),
  through one Cameron–Martin shift that moves every face pairing by the same amount, and the face expansion in
  [`F/Face/`](../../SmallParameterAllDim/F/Face/).
- **The planar case uses a higher-dimensional routing step.** F applies the parameter comparison of its
  higher-dimensional source at d = 2, but that source routes its two leads only for d ≥ 3. The planar two-lead lemma is
  proved here (`R2.Routing.exists_leads_two`, by Janiszewski's theorem on coarse lattices).
- **The planar almost-sure route imports a 47-page manuscript** (the six inputs of F §4) that no library contains and
  whose own text asserts two uniformity steps by reference. It is replaced by the port `R2/`.
- **Nondegeneracy of the limit law** is asserted without argument; v_d ≥ (1 − log 2)/(2d²) is proved.
- **Statement level, in both papers.** Orthogonal covariance is presented as an axiom of the metric but is a theorem
  (`ae_rot_eq` for d ≥ 3, `Planar.planar_orthogonal` for d = 2); the d = 2 identity Q₂(γ/d_γ) = 2/γ + γ/2 is used without
  citation; F's "simultaneous version" is specified only by constructions; G's Theorem A is stated "under (i)–(iv)"
  although several clauses use (1.3), and G cites a "[C, Lemma 1.2]" that the cited note does not contain.

## The proof

The sealed providers in [`Frozen/Provider/`](../../SmallParameterAllDim/Frozen/Provider/) are one-line applications of
the assemblies to the discharged inputs ([`Discharge/Batch1.lean`](../../SmallParameterAllDim/Discharge/Batch1.lean)
to `Batch5.lean`). For example, `theorem11_as`, `theorem12_as` and `corollary82_as` are the F assemblies
`*_as_of_inputs` applied to the planar leads `Discharge.leads_two`, and `path_tightness` is
`G.path_tightness_of` applied to G's Proposition 7.2, Lemma 7.4 and Lemma 8.1.

- **Every-dimension bridges.** [`Planar/`](../../SmallParameterAllDim/Planar/): uniqueness and orthogonal covariance of
  planar strong metrics; [`Covariance/OrthogonalHigh.lean`](../../SmallParameterAllDim/Covariance/OrthogonalHigh.lean):
  pathwise orthogonal covariance for d ≥ 3; [`Bridge/DistExpTwo.lean`](../../SmallParameterAllDim/Bridge/DistExpTwo.lean):
  the planar parameter identity and existence of planar strong metrics.
- **F.** The pairing and its law ([`F/SegPairing/`](../../SmallParameterAllDim/F/SegPairing/), `F/Law*.lean`); the
  common L<sup>p</sup> estimate (F §3), from G's Lemmas 4.2–4.4 ([`F/Lp/`](../../SmallParameterAllDim/F/Lp/)); the
  continuum first-order expansion (F Proposition 5.1) in every dimension and the exponent rate
  ([`F/Spatial/`](../../SmallParameterAllDim/F/Spatial/)); the parameter control of F §7 for every d ≥ 2, including the
  spatial version that replaces F §6 ([`F/Param/`](../../SmallParameterAllDim/F/Param/)); the normalizations
  ([`F/Median/`](../../SmallParameterAllDim/F/Median/), [`F/Face/`](../../SmallParameterAllDim/F/Face/),
  `F/FaceMedian.lean`); the assemblies ([`F/Assembly/`](../../SmallParameterAllDim/F/Assembly/)).
- **Route R2: F's parameter control at d = 2.** [`R2/`](../../SmallParameterAllDim/R2/) ports the higher-dimensional
  parameter comparison (Proposition 3.7 of the continuity paper, with its continuous version) to the plane: the
  generalized comparison (`Gen/`), the window version (`Win/`), the uniform estimates at d = 2 (`UE2/`, `Continuum/`),
  the planar Lemma 4.1′ (`Topology/`) and the planar leads (`Routing/`).
- **G.** Uniform metric estimates without the entropy bootstrap ([`G/Unif/`](../../SmallParameterAllDim/G/Unif/), §3);
  almost-sure uniqueness of the geodesic ([`G/Geodesic/`](../../SmallParameterAllDim/G/Geodesic/), Lemma 4.1); the
  first-order remainder and Gaussian line integrals ([`G/Remainder/`](../../SmallParameterAllDim/G/Remainder/),
  [`G/Line/`](../../SmallParameterAllDim/G/Line/), §§4–5); random endpoints ([`G/Chain/`](../../SmallParameterAllDim/G/Chain/),
  §6); height and exponent bounds and Theorem B ([`G/Height/`](../../SmallParameterAllDim/G/Height/),
  [`G/Geometry/`](../../SmallParameterAllDim/G/Geometry/), §7); path tightness ([`G/Path/`](../../SmallParameterAllDim/G/Path/),
  §8); the lower tail through Cameron–Martin likelihoods of conformally bent tubes
  ([`G/Lower/`](../../SmallParameterAllDim/G/Lower/), §9); the assemblies ([`G/Assembly/`](../../SmallParameterAllDim/G/Assembly/)).
- **The conformal covariance (1.3).** [`Conformal/`](../../SmallParameterAllDim/Conformal/) proves the whole-space
  Möbius case of the note [C] that G uses, for every d ≥ 2: the one-sided comparison (`Mob.mobCovLE_holds`, [C]
  Proposition 4.6), its reversal (`Mob.mobCovRd_of_oneSided`), and the planar case with reflections (`Mob.mobCovRd_two`);
  `Discharge.mobCovRd_holds` gives it for every d ≥ 2.

## How the statement was checked

- **Axioms.** [`Check.lean`](Check.lean) runs `assert_no_sorry` and `#print axioms` on all 76 frozen theorems and
  `assert_no_sorry` on the 21 frozen definitions. Each report lists only `propext`, `Classical.choice` and
  `Quot.sound`. It also walks every declaration of the included project modules and fails on any other axiom. No file
  of the released library contains `sorry`, declares an `axiom`, or uses `native_decide` or `maxHeartbeats 0`.
- **Frozen statements.** F's statements were audited against the paper by AUD-F1 and AUD-F2 (independent) and AUD-F3
  (confirmation), G's by AUD-G1 and AUD-G2 (independent) and AUD-G3; all 97 were frozen on 12 December 2026 with the
  author's delegated approval. A guard checked at every step that no frozen statement and none of the 67 pinned inputs
  (62 library files, both papers, three tools) changed by a single byte.
- **Two-key seals.** Key 1: only the proof body changed (`by exact` the provider), the statement hash is unchanged,
  standard axioms. Key 2: an independent refute-first audit of the proof route and the seal's mechanics (AUD-SEAL-1 to
  AUD-SEAL-5). All 76 theorems carry both keys (12 December 2026).
- **Kernel replay.** In the development workspace, `lake env leanchecker --fresh` on the module importing exactly the 97
  frozen files (the same imports as the root [`SmallParameterAllDim.lean`](../../SmallParameterAllDim.lean)) re-checked
  them and their whole import closure, Mathlib included, in a fresh environment: exit 0 on 12 December 2026
  (47 minutes).
- **Public certificate.** `scripts/verify.py` compiles [`Check.lean`](Check.lean) after the fresh build of all modules.

The released library has 337 Lean files (about 84,000 lines): exactly the import closure of the 97 frozen modules,
imported by the root [`SmallParameterAllDim.lean`](../../SmallParameterAllDim.lean). The development's unused routes are
not included. Of the 5,842 modules in the closure, the other 5,505 belong to the libraries released earlier
(`LQGMetric`, `HigherDimLQGMetric`, `QuantumZipper`, `HigherDimLQGContinuity`, `GaussianLQG`, `LQGDimension`,
`HigherDimLFPP`, `SmallGammaGeodesics`, `ConformalDimension`, `PositiveQMetric`) and are unchanged.

## Paper sections and Lean folders

| Paper | Lean |
|---|---|
| F §1, G §1 (statements, inputs, (1.3)) | `Frozen/`, `Planar/`, `Covariance/`, `Bridge/`, `Conformal/` |
| F §2 (Gaussian pairings with segments, Lemma 2.1, (1.11)) | `F/SegPairing/`, `F/SegPairing.lean`, `F/Law*.lean` |
| F §3 (the common L<sup>p</sup> estimate) | `F/Lp/`, `F/ParamRate.lean`, with `G/Remainder/` |
| F §§4–6 (planar estimates, Propositions 5.1 and 6.1) | `F/Spatial/`, `F/Param/Prop61.lean`, `R2/` |
| F §7 (parameter control) | `F/Param/`, `F/Inputs/`, `R2/` (d = 2) |
| F §8 (normalization, Corollary 8.2) | `F/Median/`, `F/MedianStability.lean`, `F/StrongSmul.lean`, `F/Face/`, `F/FaceMedian.lean`, `F/Assembly/` |
| G §§2–3 (Gaussian calculus, uniform metric estimates) | `G/Unif/` |
| G §4 (the first-order remainder, Lemmas 4.1–4.4) | `G/Geodesic/`, `G/Remainder/` |
| G §5 (Gaussian line integrals) | `G/Line/` |
| G §6 (random endpoints, Lemma 6.1) | `G/Chain/` |
| G §7 (height and exponent bounds, Theorem B) | `G/Height/`, `G/Geometry/` |
| G §8 (path tightness, Lemma 8.1) | `G/Path/` |
| G §9 (the lower tail) | `G/Lower/`, `Conformal/` |
| G §10 (completion of the main results) | `G/Assembly/`, `G/Dispatch.lean`, `Discharge/` |

## Reproduce

```sh
lake exe cache get
lake build SmallParameterAllDim
lake env lean results/small-parameter-every-dimension/Check.lean
lake env leanchecker --fresh SmallParameterAllDim
```
