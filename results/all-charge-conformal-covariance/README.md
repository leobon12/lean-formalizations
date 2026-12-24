# Conformal covariance of exponential metrics at every set-to-set charge, in every dimension d ≥ 2

A Lean formalization of **Theorem 1.1** of *Conformal covariance of exponential metrics at every set-to-set charge* (PDF of
11 December 2026, 14 pages; SHA-256 `dc9b3e5276345b56a030c9bddf33cced7ac8e79d7e40be7fb5f04b5a8568d73e`;
AI-generated and unrefereed), developed under Leonardo Bonanno's direction with AI assistance.
[Paper](https://leobon12.github.io/papers/all-charge-conformal-covariance.pdf)

The theorem is proved **in full**, for every dimension d ≥ 2, every ψ > 0, every sign of the charge, every conformal
diffeomorphism between open sets and every locally admissible field, with **no other assumptions**: it depends only on `propext`,
`Classical.choice` and `Quot.sound`. The paper assumes the construction of the metric and the local estimates of its Section 2.
Here nothing of this kind is assumed: what the proof needs is proved in this repository.

[Theorem 1.1 for d ≥ 3](../../AllChargeCovariance/ProofFinal.lean#L22) ·
[Theorem 1.1 for d = 2](../../AllChargeCovariance/ProofFinal.lean#L30) ·
[What they assert: (4), (5), (6)](../../AllChargeCovariance/StatementDefs.lean#L59) ·
[Numbered results](RESULTS.md) · [Focused certificate](Check.lean)

## The theorem

Fix d ≥ 2 and ψ > 0. Let h be the whole-space log-correlated Gaussian field on ℝ^d, modulo constants, with covariance
log 1/|x − y| (formula (1)). Let g ↦ D_g be a metric for this field with parameters ψ and q, where q is the *set-to-set charge*:
the median distance across a fixed shell, for the field cut off at scale ε, is ε^(1−ψq+o(1)). The number q can be positive, zero
or negative. D_g has values in [0, ∞]; it satisfies the Weyl law D_(h+f) = e^(ψf) · D_h for continuous f (formula (2)) and the
similarity law D_h(ru+z, rv+z) = D_(h(r·+z)+q log r)(u, v) (formula (3)).

A random distribution h on an open set U is *locally admissible* if near every point of U it can be coupled with a whole-space field
plus a continuous function, which may be random and may depend on the field. Such an h has a *domain metric* D_h^U on U.

For a conformal diffeomorphism φ : U → V put λ_φ(x) = |det Dφ(x)|^(1/d) and h^φ = h ∘ φ⁻¹ + q log λ_(φ⁻¹).

**Theorem 1.1.** Let φ : U → V be a deterministic conformal diffeomorphism between open subsets of ℝ^d.

1. For every locally admissible h on U, almost surely, for all x, y ∈ U simultaneously,

     D_h^U(x, y) = D_(h^φ)^V(φ(x), φ(y))  (4).

2. Equivalently, for every locally admissible h on V, almost surely, for all x, y ∈ U simultaneously,

     D_(h∘φ + q log λ_φ)^U(x, y) = D_h^V(φ(x), φ(y))  (5).

3. In particular, for the inversion I(x) = x/|x|², an open set V which does not contain 0, and h on V, almost surely, for all
   x, y ∈ I⁻¹(V) simultaneously,

     D_(h∘I − 2q log|·|)^(I⁻¹V)(x, y) = D_h^V(Ix, Iy)  (6).

These are equalities in [0, ∞], so a distance is infinite on one side exactly if it is infinite on the other. The metric D, with its
normalization, is the same on both sides. For countably many maps and fields there is one almost sure event.

The Lean statements (in `namespace AllChargeCovariance.Proofs`):

```lean
theorem coordinate_change {d : ℕ} (hd : 3 ≤ d) (K : NoiseKernel d) {ψ : ℝ} (hψ : 0 < ψ) {D : Distribution d → LSCMetric (Space d)}
    (hD : IsStrongMetric ψ (setCharge K ψ) D) : CoordinateChange D (setCharge K ψ)

theorem coordinate_change_plane (ψ : Set.Ioi (0 : ℝ)) {Q : ℝ} (hQ : SupercriticalLQGUniqueness.IsLFPPExponent ψ Q)
    {D : LQGMetric.DistC → SupercriticalLQGUniqueness.LSCMetric} (hD : SupercriticalLQGUniqueness.IsStrongLQGMetric ψ Q D) :
    CoordinateChange (E := ℂ) (fun g => LSCMetric.ofPlanar (D g)) Q
```

The conclusion of both is the structure [`CoordinateChange D q`](../../AllChargeCovariance/StatementDefs.lean#L59). These are its clauses for (4), (5)
and (6), without their comments; `D` is the metric, `q` the charge, and `E` is ℝ^d:

```lean
eq4 : ∀ {U V : Opens E} (φ : ConformalDiffeo U V) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → 𝓓'(U, ℝ)),
  IsLocallyAdmissible P h → ∀ (dU : Ω → ExtMetric U) (dV : Ω → ExtMetric V), IsDomainMetric D P h dU →
    IsDomainMetric D P (fun ω => confPush q φ (h ω)) dV → ∀ᵐ ω ∂P, ∀ x y : U, dU ω (x, y) = dV ω (φ.pt x, φ.pt y)

eq5 : ∀ {U V : Opens E} (φ : ConformalDiffeo U V) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → 𝓓'(V, ℝ)),
  IsLocallyAdmissible P h → IsLocallyAdmissible P (fun ω => confPull q φ (h ω)) ∧
    ∀ (dU : Ω → ExtMetric U) (dV : Ω → ExtMetric V), IsDomainMetric D P (fun ω => confPull q φ (h ω)) dU →
      IsDomainMetric D P h dV → ∀ᵐ ω ∂P, ∀ x y : U, dU ω (x, y) = dV ω (φ.pt x, φ.pt y)

eq6 : ∀ {V : Opens E} (h0 : (0 : E) ∉ V) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → 𝓓'(V, ℝ)), IsLocallyAdmissible P h →
  let hI : Ω → 𝓓'(invOpens V h0, ℝ) := fun ω =>
    compDist (inversion V h0) (h ω) + Distribution.ofFun (invOpens V h0) (fun x => -2 * q * Real.log ‖x‖) volume ⊤
  IsLocallyAdmissible P hI ∧ ∀ (dI : Ω → ExtMetric (invOpens V h0)) (dV : Ω → ExtMetric V), IsDomainMetric D P hI dI → IsDomainMetric D P h dV →
    ∀ᵐ ω ∂P, ∀ x y : invOpens V h0, dI ω (x, y) = dV ω (⟨inv0 x, x.2⟩, ⟨inv0 y, y.2⟩)
```

Its other clauses say that every locally admissible field has a domain metric, which is a Borel function of the field
(`exists_domainMetric`), that this metric is unique up to almost sure equality (`unique`), that h^φ is again locally admissible
(`admissible`), and that (4) holds on one event for countably many maps and fields (`countable`).

### How to read them

| Paper | Lean | File |
|---|---|---|
| field (1), modulo constants | `IsWholeSpaceField g P` | [`StatementField.lean`](../../AllChargeCovariance/StatementField.lean#L54) |
| whole-space field plus a dependent continuous function | `IsAdmissible g P` | [`StatementField.lean`](../../AllChargeCovariance/StatementField.lean#L63) |
| locally admissible field on U | `IsLocallyAdmissible P h` | [`StatementField.lean`](../../AllChargeCovariance/StatementField.lean#L82) |
| d is the domain metric D_h^U | `IsDomainMetric D P h d` | [`StatementField.lean`](../../AllChargeCovariance/StatementField.lean#L102) |
| conformal diffeomorphism φ : U → V; λ_φ | `ConformalDiffeo U V`; `lam φ` | [`StatementDiffeo.lean`](../../AllChargeCovariance/StatementDiffeo.lean#L37), [λ_φ](../../AllChargeCovariance/StatementDiffeo.lean#L115) |
| h ∘ φ; h ∘ φ + q log λ_φ; h^φ | `compDist φ h`; `confPull q φ h`; `confPush q φ h` | [h ∘ φ](../../AllChargeCovariance/StatementDiffeo.lean#L281), [(5)](../../AllChargeCovariance/StatementDiffeo.lean#L285), [h^φ](../../AllChargeCovariance/StatementDiffeo.lean#L289) |
| I(x) = x/\|x\|²; I⁻¹(V); I : I⁻¹(V) → V | `inv0`; `invOpens V h0`; `inversion V h0` | [`StatementInversion.lean`](../../AllChargeCovariance/StatementInversion.lean#L20) |
| charge q = Q̃_d(ψ), d ≥ 3 | `setCharge K ψ` | [`StatementDefs.lean`](../../AllChargeCovariance/StatementDefs.lean#L41), defined through [`NonposCharge.charge`](../../NonposCharge/Defs/Crossing.lean#L87) |
| the metric, d ≥ 3; laws (2) and (3) | `IsStrongMetric ψ q D`; its fields `strong.weyl`, `strong.covariance` | [`StatementDefs.lean`](../../AllChargeCovariance/StatementDefs.lean#L46), [`NonposCharge/Defs/Axioms.lean`](../../NonposCharge/Defs/Axioms.lean#L102) |
| charge and metric, d = 2 | `IsLFPPExponent ψ Q`; `IsStrongLQGMetric ψ Q D` | [`IsLFPPExponent.lean`](../../SupercriticalLQGUniqueness/Frozen/IsLFPPExponent.lean#L22), [`IsStrongLQGMetric.lean`](../../SupercriticalLQGUniqueness/Frozen/IsStrongLQGMetric.lean#L30) |

- **"Fix one metric normalization."** The theorem holds for every metric D with parameters (ψ, q). For d ≥ 3 such a D exists for every
  ψ > 0 ([`exists_isStrongMetric`](../../AllChargeCovariance/StatementCheckMetric.lean#L133)), and any two differ by one deterministic factor
  ([`isStrongMetric_unique`](../../AllChargeCovariance/StatementCheckMetric.lean#L151)). For d = 2 both facts are in the
  [release on the critical and supercritical metrics](../supercritical-lqg-uniqueness/).
- **One notion of metric for every sign, d ≥ 3.** `IsStrongMetric` is the notion of the
  [positive-Q release](../positive-q-metric/) if q > 0 and that of the
  [release at nonpositive charge](../nonpositive-charge-metric/) if q ≤ 0. This is proved:
  [`isStrongMetric_iff_of_pos`](../../AllChargeCovariance/StatementCheckMetric.lean#L105),
  [`isStrongMetric_iff_of_nonpos`](../../AllChargeCovariance/StatementCheckMetric.lean#L57).
- **The charge.** For d ≥ 3 it does not depend on the white-noise kernel `K`
  ([`setCharge_kernel`](../../AllChargeCovariance/StatementCheckMetric.lean#L33)). For d = 2 it is defined by the left–right crossing of the unit square.
- **"On every relatively compact chart"** is read as: near every point. If one asks for a coupling on every open set with
  compact closure in U, the condition is stronger, so the theorem here covers those fields as well
  ([`isLocallyAdmissible_of_forall`](../../AllChargeCovariance/StatementCheckField.lean#L92)).
- **Couplings** live on an extension of the probability space.
- **The domain metric** is described by three properties: it is a length metric on U; its curves of finite length are continuous for the
  Euclidean topology; and wherever the field agrees with an admissible field g on ℝ^d, on an open W ⊆ U, the two metrics have the same
  internal distances in W. The clauses `exists_domainMetric` and `unique` show that these properties determine it. For h = g restricted
  to U it is the internal metric of D_g in U ([`isDomainMetric_internal`](../../AllChargeCovariance/StatementCheckInternal.lean#L112)). The Borel
  function in `exists_domainMetric` may depend on the law of the field.
- **U and V** are any open sets, also disconnected ones. **Conformal maps** are C^∞ with C^∞ inverse, and may reverse the orientation;
  in the plane the antiholomorphic maps are included.
- "Almost surely" is `∀ᵐ`: the exceptional outcomes lie in a measurable null set, which may depend on D, φ and the field.
- Probability spaces are in `Type`. All assertions concern laws on standard Borel spaces, so this is no restriction of the mathematics.
- `countable` keeps ψ, D and q fixed. For countably many parameters, intersect the events.

**What is not included.** The remarks of the paper's Section 9 on finite-distance components, their completions and the point
represented by escape to infinity are consequences of (4) and (6); they are not stated here as theorems. As in the paper, there is no claim
of one event for uncountably many maps or parameters.

## The proof

The statement is that of the paper; in d ≥ 3 the proof keeps its plan (compare the two metrics up to a constant, then show that the constant
is one, because near a point a conformal map looks like a similarity) but replaces most of the steps. The main differences:

- **No conditional inputs.** The estimates of Section 2 are replaced by results of this repository's libraries, or are proved here. For
  q ≤ 0 the local certificates come from `NonposCharge`; for q > 0 they are derived here from `PositiveQMetric`.
- **Only lower bounds are needed for the transformed metric.** With D̄ the metric and M the one obtained through the map, the proof shows
  D̄ ≤ M and then applies this to the inverse map. The paper's two-sided comparison (14) is not needed.
- **The law is exactly invariant.** In d ≥ 3 the whole-space field modulo constants is exactly invariant in law under Möbius maps. So the
  comparison at small scales is a statement about one field and a sequence of maps tending to an isometry, and the total-variation
  argument is not needed.
- **No sewing at prescribed endpoints.** Lemma 6.1 and Proposition 7.1 are replaced by a one-sided limit argument: at most scales the
  distance D̄ around a point is not much larger than M. The occupation bound (9) and the span cap (12) are not used.
- **Orthogonal maps.** The paper says that covariance under them follows from radial approximations. Here it is derived from the uniqueness
  of the metric.
- **Dimension two** is deduced from Theorem 1.1 of the
  [release on the supercritical metric](../supercritical-conformal-covariance/) (whose proof covers every ψ > 0), applied to disks,
  with complex conjugation for the maps which reverse the orientation, and a gluing argument for arbitrary open sets.

| Part | Lean files | Content |
|---|---|---|
| Conformal maps | `Moebius*`, `Cha*` | Liouville's theorem for C⁴ maps in d ≥ 3; \|φ(x) − φ(y)\|² = λ_φ(x) λ_φ(y) \|x − y\|²; normalized inversions as charts |
| Orthogonal maps | `Rot*` | covariance under orthogonal maps and all similarities |
| The transformed field | `Adm*` | the field modulo constants is invariant in law; h^φ is locally admissible |
| Domain metrics | `Plane*`, `Glu*` | existence and uniqueness; gluing; reduction of (4) to a bound near the points; the case d = 2 |
| Metric pulled back by a chart | `Pul*` | existence, measurability, locality, Weyl law, change of scale |
| Certificates of the metric | `Cer*` | for every sign of q, at most scales around every point the metric satisfies fixed two-sided local bounds |
| Lower bounds for the pulled-back metric | `Coa*`, `Low*` | the same lower bounds at most scales, with constants uniform in the chart |
| Small scales | `Clo*`, `Den*`, `Few*` | convergence of fields and metrics as the chart tends to an isometry; at most scales the pulled-back metric is not much smaller |
| Conclusion | `Ske*`, `ProofFinal` | D̄ ≤ c · M for some c; a constant larger than one can be improved; so c = 1 |

[RESULTS.md](RESULTS.md) goes through the numbered results of the paper one by one. The files `StatementCheck*` contain small theorems
which show that the definitions mean what they should and are not empty.

## How the statements were checked

- **Axioms.** [`Check.lean`](Check.lean) runs `assert_no_sorry` and `#print axioms` on both theorems. It also walks through every
  declaration of the project modules which they import and fails on any axiom other than the three standard ones. No file of the
  release contains `sorry`, declares an `axiom`, or uses `native_decide`.
- **Statements.** The Lean statements and all definitions below them were compared with the paper by two independent reviewers
  (AI agents), sentence by sentence for the wording, and by trying degenerate and extreme cases for the truth. They were then fixed by
  checksum before the proofs of the theorem began.
- **Kernel.** The 116 modules of this library below the two theorems were built from scratch in a separate copy of the development
  sources, without an error, and Lean's `leanchecker` replayed all of them in the kernel, again without an error, on 23 December 2026.
  After the compile of the exported text, `leanchecker` also replayed all 117 modules with declarations of this library, and the 22 other
  modules compiled with them, without an error (the remaining file, the library root, contains only imports).
- **Public certificate.** `scripts/verify.py` compiles [`Check.lean`](Check.lean) after the fresh build of all modules.

The library has 118 Lean files (about 16,600 lines): the import closure of the two theorems, and the check files of the statement. It
uses the released libraries of this repository, mainly [`NonposCharge`](../nonpositive-charge-metric/),
[`PositiveQMetric`](../positive-q-metric/), [`HigherDimLQGMetric`](../higher-dimensional-lqg-metric/),
[`SupercriticalConformalCovariance`](../supercritical-conformal-covariance/) and
[`SupercriticalLQGUniqueness`](../supercritical-lqg-uniqueness/).

## Reproduce

```sh
lake exe cache get
lake build AllChargeCovariance
lake env lean results/all-charge-conformal-covariance/Check.lean
```
