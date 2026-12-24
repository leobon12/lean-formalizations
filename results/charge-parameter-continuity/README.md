# Almost sure continuity of log-correlated metrics in the Weyl parameter, in every dimension d ≥ 2

A Lean formalization of *Almost sure continuity of log-correlated metrics in the Weyl parameter* (PDF of 23 December 2026, 46 pages;
SHA-256 `b1b3557fc08aa16b08282eca64603b3348f5770b3c1d418b8c27b16c4e0831d5`; AI-generated and unrefereed), developed under Leonardo
Bonanno's direction with AI assistance. [Paper](https://leobon12.github.io/papers/all-charge-parameter-continuity.pdf)

Three results are proved **in full**, for every dimension d ≥ 2: the **Main theorem**, **Corollary 8.3** on the whole axis ψ > 0, and
**Corollary 9.2**. The Main theorem has the hypotheses of the paper: Definition 1.1 at each single parameter, and the normalization (N).
Corollary 9.2 has **no hypothesis left**: the paper assumes the construction of the metrics at a fixed parameter, and here that
construction is a theorem. All proofs depend only on `propext`, `Classical.choice` and `Quot.sound`.

[Main theorem](../../ChargeContinuity/Proofs.lean#L40) ·
[Corollary 8.3](../../ChargeContinuity/Proofs.lean#L47) ·
[Corollary 9.2](../../ChargeContinuity/Proofs.lean#L67) ·
[Definition 1.1](../../ChargeContinuity/StatementAssignment.lean#L84) ·
[What the Main theorem asserts](../../ChargeContinuity/StatementModification.lean#L63) ·
[Numbered results](RESULTS.md) · [Focused certificate](Check.lean)

## The theorems

Fix d ≥ 2. Let h be the whole-space log-correlated Gaussian field on ℝ^d, with covariance log 1/|x − y| modulo constants and with average
zero on the unit sphere. The same field h is used for all Weyl parameters ψ > 0.

For each ψ > 0 let g ↦ D_ψ^g be a *metric assignment* (Definition 1.1): a Borel map from distributions to lower semicontinuous metrics on ℝ^d
with values in [0, ∞], such that, for every field g which is the whole-space field plus a continuous function (random, and possibly depending
on the field),

- D_ψ^g is almost surely a length metric, its curves of finite length are continuous for the Euclidean topology, and the internal distance of
  two disjoint balls in a connected open set is finite (i);
- its internal metrics are local functions of the field, D_ψ^(g+f) = e^(ψf) · D_ψ^g for all continuous f at once, and
  D_ψ^g(z + rOx, z + rOy) = r^χ(ψ) D_ψ^(g(z+rO·))(x, y) for z ∈ ℝ^d, r > 0 and O orthogonal, with some real exponent χ(ψ) (ii);
- for some β ∈ [0, √(2d)), two points sampled in two disjoint balls from the chaos of −X with coefficient β have finite internal
  distance (iii); X is the stationary field of (1.5).

The number q(ψ) = χ(ψ)/ψ is the charge. It may be positive, zero or negative. Nothing is assumed about the dependence on ψ, not even
measurability. The normalization (N) says that the distance between the cube C_ρ and the boundary of C_(2ρ) has lower median one, where C_r = [−r, r]^d and
ρ = 1/(200√d).

**Main theorem.** The family (D_ψ) has a modification D̂, jointly measurable in the field and in ψ > 0. For each fixed ψ, almost surely
D̂_ψ^h = D_ψ^h for all pairs of points. On one event of probability one, every D̂_ψ^h, ψ > 0, is a separating lower semicontinuous extended
length metric, and for every sequence ψ_n → ψ > 0 and all x, y:

- (L) D̂_ψ(x, y) ≤ lim inf D̂_(ψ_n)(x_n, y_n) whenever (x_n, y_n) → (x, y);
- (R) D̂_ψ(x, y) = lim D̂_(ψ_n)(x_n, y_n) for some (x_n, y_n) → (x, y).

**Corollary 8.3 (on the whole axis, p. 44).** Write ᾱ(x) = lim sup h_k(x)/(k log 2), where h_k(x) is a smooth average of h at distance 2^(−k)
around x. Almost surely, simultaneously for all t > 0 and all x, y with max(ᾱ(x), ᾱ(y)) < q(t): the value D̂_t(x, y) is finite, and
s ↦ D̂_s(x, y) is continuous at t.

**Corollary 9.2.** For each d ≥ 2 the canonical metrics of the field h (d = 2: the Liouville quantum gravity metrics of every ψ > 0; d ≥ 3: the
strong exponential metrics at the set-to-set charge), normalized by (N), have such a modification on all of (0, ∞), also through every parameter at which
the charge vanishes.

The Lean statements (in `namespace ChargeContinuity.Proofs`):

```lean
theorem continuous_modification {d : ℕ} [NeZero d] (hd : 2 ≤ d) (K : NoiseKernel d) (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d))
    (hD : ∀ ψ : ℝ, 0 < ψ → IsMetricAssignment K ψ (χ ψ) (D ψ)) (hN : ∀ ψ : ℝ, 0 < ψ → IsNormalized (D ψ)) :
    ∃ Dhat : Distr d → ℝ → LSCMetric (Space d), IsContinuousModification D Dhat

theorem continuousAt_values {d : ℕ} [NeZero d] (hd : 2 ≤ d) (K : NoiseKernel d) (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d))
    (hD : ∀ ψ : ℝ, 0 < ψ → IsMetricAssignment K ψ (χ ψ) (D ψ)) (hN : ∀ ψ : ℝ, 0 < ψ → IsNormalized (D ψ))
    (Dhat : Distr d → ℝ → LSCMetric (Space d)) (hDhat : IsContinuousModification D Dhat)
    (φ : PinDensity (Space d)) (hφ : tsupport φ.toFun ⊆ Metric.closedBall 0 1)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distr d) (hh : IsSpherePinnedField h P) :
    ∀ᵐ ω ∂P, ∀ (t : ℝ) (x y : Space d), 0 < t → max (upperThickness φ (h ω) x) (upperThickness φ (h ω) y) < ((χ t / t : ℝ) : EReal) →
      Dhat (h ω) t (x, y) < ∞ ∧ ContinuousAt (fun s => Dhat (h ω) s (x, y)) t

theorem canonical_continuous_modification {d : ℕ} (hd : 2 ≤ d) (q : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d))
    (hD : ∀ ψ : ℝ, 0 < ψ → IsCanonicalMetric ψ d (q ψ) (D ψ)) (hN : ∀ ψ : ℝ, 0 < ψ → IsNormalized (D ψ)) :
    ∃ Dhat : Distr d → ℝ → LSCMetric (Space d), IsContinuousModification D Dhat
```

The conclusion of the first and the third is this structure, printed without its comments:

```lean
structure IsContinuousModification (D : ℝ → Distr d → LSCMetric (Space d)) (Dhat : Distr d → ℝ → LSCMetric (Space d)) : Prop where
  measurable : Measurable[(AllChargeCovariance.cylinder ⊤).prod inferInstance] fun p : Distr d × Ioi (0 : ℝ) => Dhat p.1 p.2
  modification : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distr d), IsSpherePinnedField h P → ∀ ψ : ℝ, 0 < ψ → ∀ᵐ ω ∂P, ∀ x y : Space d, Dhat (h ω) ψ (x, y) = D ψ (h ω) (x, y)
  length : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distr d), IsSpherePinnedField h P → ∀ᵐ ω ∂P, ∀ ψ : ℝ, 0 < ψ → (Dhat (h ω) ψ).toExtMetric.IsLength
  curves : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distr d), IsSpherePinnedField h P → ∀ᵐ ω ∂P, ∀ ψ : ℝ, 0 < ψ → ∀ (γ : ℝ → Space d) (a b : ℝ),
    (Dhat (h ω) ψ).toExtMetric.IsCurve γ a b → (Dhat (h ω) ψ).toExtMetric.len γ a b ≠ ∞ → ContinuousOn γ (Icc a b)
  continuous : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distr d), IsSpherePinnedField h P → ∀ᵐ ω ∂P, LscContinuous (Dhat (h ω))
```

For Corollary 9.2 two more theorems are proved. The canonical metrics satisfy Definition 1.1, and with the normalization (N) they exist, so
the corollary is not void:

```lean
theorem canonical_isMetricAssignment {d : ℕ} [NeZero d] (K : NoiseKernel d) {ψ q : ℝ} {D : Distr d → LSCMetric (Space d)} (hD : IsCanonicalMetric ψ d q D) :
    IsMetricAssignment K ψ (ψ * q) D

theorem exists_canonical_normalized {d : ℕ} (hd : 2 ≤ d) :
    ∃ (q : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)), ∀ ψ : ℝ, 0 < ψ → IsCanonicalMetric ψ d (q ψ) (D ψ) ∧ IsNormalized (D ψ)
```

[`canonical_continuousAt_values`](../../ChargeContinuity/Proofs.lean#L73) is Corollary 8.3 for the canonical metrics.

### How to read them

| Paper | Lean | File |
|---|---|---|
| h, with average zero on the unit sphere | `IsSpherePinnedField h P` | [`StatementAssignment.lean`](../../ChargeContinuity/StatementAssignment.lean#L46) |
| admissible field | `IsAdmissible g P` | [`AllChargeCovariance/StatementField.lean`](../../AllChargeCovariance/StatementField.lean#L63) |
| lower semicontinuous extended metrics, with the epigraph topology | `LSCMetric (Space d)` | [`LowerSemicontinuous.lean`](../../PositiveQMetric/Metric/LowerSemicontinuous.lean#L21) |
| X and the cutoff fields H_k of (1.5) | `S.Hfine ω`, `S.H 0 k x ω` for `S : Setup K P` | [`NonposCharge/Defs/Field.lean`](../../NonposCharge/Defs/Field.lean#L41) |
| Definition 1.1, exponent χ at the parameter t | `IsMetricAssignment K t χ D` | [`StatementAssignment.lean`](../../ChargeContinuity/StatementAssignment.lean#L84) |
| internal distance D(x, y; U) | `intDist D U x y` | [`AllChargeCovariance/StatementField.lean`](../../AllChargeCovariance/StatementField.lean#L88) |
| the chaos of −X with coefficient β | `chaos S β ω` | [`StatementAssignment.lean`](../../ChargeContinuity/StatementAssignment.lean#L64) |
| (N), and T(D) = D(C_ρ, ∂C_(2ρ)) | `IsNormalized D`; `shellCrossing D` | [`StatementModification.lean`](../../ChargeContinuity/StatementModification.lean#L44), [T(D)](../../ChargeContinuity/StatementModification.lean#L38) |
| (L) and (R) | `LscConverges Dn D`, fields `lower` and `recovery` | [`StatementModification.lean`](../../ChargeContinuity/StatementModification.lean#L50) |
| ᾱ | `upperThickness φ h x`, with values in [−∞, ∞] | [`StatementModification.lean`](../../ChargeContinuity/StatementModification.lean#L82) |
| canonical metric at ψ, with charge q | `IsCanonicalMetric ψ d q D` | [`StatementCanonical.lean`](../../ChargeContinuity/StatementCanonical.lean#L30) |

- **Families.** `D : ℝ → …`, `χ`, `q` are arbitrary functions of ψ. Their values at ψ ≤ 0 are never used.
- **One function.** `Dhat` is one Borel function of the field and the parameter, the same for every probability space; no completion of a
  σ-algebra is needed. Two continuous modifications agree almost surely at all ψ > 0 at once
  ([`modification_unique`](../../ChargeContinuity/StatementCheckTopology.lean#L60)). So Corollary 8.3 is stated for every continuous modification.
- **The topology.** (L) and (R) together are convergence in the topology of `LSCMetric`, that is, of the closed epigraphs
  ([`lscConverges_iff`](../../ChargeContinuity/StatementCheckTopology.lean#L28), [`lscContinuous_iff`](../../ChargeContinuity/StatementCheckTopology.lean#L40)).
- **Length metrics.** `length` says that a distance is the infimum of the lengths of the paths which are continuous for the metric. The clause `curves` adds that such
  paths of finite length are continuous for the Euclidean topology, as on p. 3 of the paper.
- **Values.** An assignment has values in `LSCMetric` for every field. One which has these properties only almost surely can be changed on a null set.
- **The averages in ᾱ** use any smooth probability density supported in the unit ball. It need not be radial.
- **The median** in (N) is the infimum of all a with P(Y ≤ a) ≥ 1/2; this infimum is attained ([`lowerMedian_spec`](../../ChargeContinuity/StatementCheckTopology.lean#L105)). The law of h is unique
  ([`spherePinned_law_unique`](../../ChargeContinuity/StatementCheckAssignment.lean#L47)), so (N) does not depend on the probability space.
- **The chaos** is defined as a limit of measures. Lean's value is the zero measure if there is no limit; for 0 ≤ β < √(2d) the limit is proved to
  exist, with positive finite mass on every ball ([`ae_chaos_facts`](../../ChargeContinuity/CanHiChaosPos.lean#L122)).
- **Canonical metrics, d = 2.** They are the strong LQG metrics on ℂ of the [release on the critical and supercritical metrics](../supercritical-lqg-uniqueness/),
  carried to ℝ² by x + iy ↦ (x, y). **d ≥ 3.** They are the metrics of the [positive-Q release](../positive-q-metric/) if q > 0 and of the
  [release at nonpositive charge](../nonpositive-charge-metric/) if q ≤ 0.
- "Almost surely" is `∀ᵐ`. Probability spaces are in `Type`; the assertions concern laws on standard Borel spaces, so this is no restriction of the mathematics.
- `K` is the kernel of the white noise in (1.5). It occurs only in the clause `sampled` of Definition 1.1.

**What is not included.** As in the paper, nothing is said about ψ ≤ 0 or ψ → 0, there is no rate of convergence in the theorems, and the values D̂_ψ(x, y) at points
which violate the condition of Corollary 8.3 need not be continuous in ψ. The remark on p. 4, that the median of the distance of two points cannot
serve as normalization, is not stated as a theorem. The estimates of Sections 2 to 7 are proved in the form which this proof uses; the table in
[RESULTS.md](RESULTS.md) says where that form differs from the text.

## The proof

The proof keeps the plan of the paper: estimates on a grid which are uniform for ψ in a compact interval, a comparison of two nearby
parameters with a factor arbitrarily close to one (Theorem 7.2), a modification by chaining over finer and finer sets of parameters, and continuity of the median of
the crossing. The main differences:

- **Good points instead of sampled vertices.** The paper puts a random point, sampled from the chaos, at each site of the grid. Here the grid uses points with good
  connections; that there are such points follows from the clause on sampled points. Tilting of the measure is used at finite depth only.
- **The exponent.** The limit (2.4) of Proposition 2.2 is not proved in that form. Its consequences are proved: χ is √(2d)-Lipschitz on (0, ∞) and q(t) ≥ 1/t − √(2d), formula
  (2.5), and the lower bound (3.6) for chains of points. The rest of the proof needs only these.
- **Concentration without martingales.** In Section 3 the paper represents a variable by a stochastic integral. Here an inequality for averages of functions of
  finitely many Gaussian variables, with derivative bounds, takes its place ([`avg_ineq_meas`](../../ChargeContinuity/SkelCAvg.lean#L109)).
- **A round barrier.** In Section 6 the paper uses a radial surface which is adjusted near two directions. Here the surface is a sphere, a finite set of
  frames chosen in advance serves all positions of the two contacts, and the corridors follow polygons.
- **Quantitative thresholds.** The paper remarks on p. 23 that the starting depths in Lemmas 4.1 and 4.3 are linear in the depth data. The proof of Proposition 5.2 needs this,
  and it is part of the statements proved here.
- **Measurability.** The events about paths are proved to be measurable for the completed law. The modification itself is a Borel function of the field and the parameter.
- **Corollary 9.2** has no assumptions. In d ≥ 3 the clause on sampled points is proved by connections at all scales around a point where the field is thin, instead of by a limit
  under a tilted law; in d = 2 it holds with β = 0.

| Part | Lean files | Content |
|---|---|---|
| Statements | `Statement*` | definitions; small theorems which test them (`StatementCheck*`) |
| Tools | `A1*` to `A7*` | bounds for the averages of the field, Cameron–Martin shifts, locality, measurability, weights, paths |
| Separated observations | `Sep*` | Lemma 1.2 |
| Grid, exponent, attachment | `B*` | Section 2 |
| Uniform bound of the grid costs | `C1*` to `C11*` | Section 3, Proposition 3.1 |
| Accessible points, calibration | `D*` | Section 4 |
| Comparison from an annular test | `P*` | Section 5, Proposition 5.2 |
| Two entrances | `Q*` | Section 6, Proposition 6.1 |
| Improvement of the factor | `R*` | Section 7, Theorem 7.2 |
| One event for all parameters | `S1*` to `S10*` | Section 8, Proposition 8.2 and Corollary 8.3 |
| Median, normalization | `U*` | Section 9.1 |
| Canonical metrics | `Can*` | Section 9.2 |
| Exact statements of all steps, and how they fit together | `Skel*`, `Closing`, `Proofs` | each step is a `def St… : Prop`, which a theorem proves |

[RESULTS.md](RESULTS.md) goes through the numbered results of the paper one by one.

## How the statements were checked

- **Axioms.** [`Check.lean`](Check.lean) runs `assert_no_sorry` and `#print axioms` on the theorems. It also walks through every declaration of
  the project modules which they import and fails on any axiom other than the three standard ones.
- **Statements.** The Lean statements and all definitions below them were compared with the paper by two independent reviewers (AI agents), one for the wording,
  sentence by sentence, and one who tried degenerate and extreme cases. Both asked for the clause `curves`, which was added. The statements were then fixed by checksum before
  the main theorems were proved.
- **Kernel.** The 447 modules of the development sources below the theorems were built from scratch in a separate copy, without an error, and Lean's `leanchecker`
  replayed all of them in the kernel, again without an error, on 24 December 2026. The files here have the same proofs; they differ from those sources in comments and in
  the place where the statements of the main theorems are written out.
- **Public certificate.** `scripts/verify.py` compiles [`Check.lean`](Check.lean) after the fresh build of all modules.

The library has 447 Lean files (about 60,000 lines). It uses released libraries of this repository, mainly
[`NonposCharge`](../nonpositive-charge-metric/), [`PositiveQMetric`](../positive-q-metric/), [`AllChargeCovariance`](../all-charge-conformal-covariance/),
[`SupercriticalLQGUniqueness`](../supercritical-lqg-uniqueness/) and [`HigherDimLQGMetric`](../higher-dimensional-lqg-metric/), and the files in
`StrongConfluence`: supporting files on geodesics and exponential metrics at every charge.

## Reproduce

```sh
lake exe cache get
lake build ChargeContinuity
lake env lean results/charge-parameter-continuity/Check.lean
```
