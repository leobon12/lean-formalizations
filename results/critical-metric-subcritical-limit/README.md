# Critical exponential metrics in higher dimensions: Euclidean topology and the subcritical limit

A Lean formalization of *Critical exponential metrics in higher dimensions: Euclidean topology and the subcritical limit* (PDF of 26 October 2026, 28 pages;
SHA-256 `1813dfd08de290c80c40196745a366357b8a09e550a0d2841cef7fb344346578`; AI-generated and unrefereed), developed under Leonardo
Bonanno's direction with AI assistance. [Paper](https://leobon12.github.io/papers/lqg-2026-10-26/critical-topology-and-subcritical-limit.pdf)

**Theorem A** and **Theorem B** are proved **in full**, for every dimension d ≥ 3, with **no other assumptions**: they depend only on `propext`,
`Classical.choice` and `Quot.sound`. The metrics in question are proved to exist and to be unique in this repository.

The proof here takes a different route from the paper in several places. The intermediate statements which it replaces are not formalized, and nothing is
asserted about them; [RESULTS.md](RESULTS.md) lists them.

[Theorem A](../../SubcriticalLimit/Proofs/CriticalTopology.lean#L21) ·
[Theorem B](../../SubcriticalLimit/Proofs/SubcriticalLimit.lean#L18) ·
[What Theorem A asserts](../../SubcriticalLimit/StatementDefs.lean#L79) ·
[What Theorem B asserts](../../SubcriticalLimit/StatementDefs.lean#L106) ·
[Numbered results](RESULTS.md) · [Focused certificate](Check.lean)

## The theorems

Fix d ≥ 3. Let h be the whole-space log-correlated Gaussian field on ℝ^d with average zero on the unit sphere, and e₁ = (1, 0, …, 0). Smooth h at scale ε, and
take the infimum over paths P from 0 to e₁ in a fixed box of ∫_P e^(ζh_ε) |dz|. It is ε^(1 − ζQ_d(ζ) + o(1)) in probability; this defines the exponent Q_d(ζ). Put

  c = sup {ζ > 0 : Q_d(ζ) > √(2d)}.

This is the critical Weyl parameter, and Q_d(c) = √(2d). For 0 < ζ ≤ c let D^ζ_h be the strong exponential metric of h with Weyl parameter ζ and exponent Q_d(ζ),
normalized so that D^ζ_h(0, e₁) has median one (1.1).

**Theorem A (Critical topology).** Almost surely, D^c_h is finite and induces the Euclidean topology. Moreover, for every compact K and every
0 < θ < c/(2√(2d)) there is a finite random C such that, for all x, y ∈ K with 0 < |x − y| ≤ 1/2,

  D^c_h(x, y) ≤ C (log 1/|x − y|)^(−θ)  (1.2).

In particular the critical metric has no singular points, that is, no points at infinite distance from all other points.

**Theorem B (The subcritical limit).** The metrics D^ζ_h, 0 < ζ ≤ c, have a modification, defined from the same field h, such that almost surely

  sup over x, y ∈ K of |D^ζ_h(x, y) − D^c_h(x, y)| → 0 as ζ ↑ c, for every compact K  (1.3),

where ζ runs through all real parameters. For every 0 < θ < c/(2√(2d)) there is a deterministic ε_θ > 0 such that almost surely, for every compact K, the bound (1.2)
holds with one finite C for all ζ ∈ [c − ε_θ, c] (1.4).

The Lean statements (in `namespace SubcriticalLimit.Proofs`):

```lean
theorem critical_topology {d : ℕ} (hd : 3 ≤ d) {D : Distribution d → LSCMetric (Space d)} (hD : IsStrongMetric (zetaC d) (Q d (zetaC d)) D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, HasCriticalTopology (D (h ω))

theorem subcritical_limit {d : ℕ} (hd : 3 ≤ d) :
    ∃ (Dhat : ℝ → Distribution d → ContMetric d) (ε : ℝ → ℝ), IsModification d Dhat ∧ (∀ θ ∈ Ioo 0 (zetaC d / (2 * √(2 * d))), 0 < ε θ ∧ ε θ < zetaC d) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P →
        ∀ᵐ ω ∂P, HasSubcriticalLimit ε fun ζ => Dhat ζ (h ω)
```

Their conclusions are these structures, printed without comments:

```lean
structure HasCriticalTopology (D : LSCMetric (Space d)) : Prop where
  finite : ∀ x y : Space d, D (x, y) < ∞
  topology : InducesEuclideanTopology D
  modulus : ∀ K : Set (Space d), IsCompact K → ∀ θ ∈ Ioo 0 (zetaC d / (2 * √(2 * d))), ∃ C : ℝ, ∀ x ∈ K, ∀ y ∈ K, 0 < ‖x - y‖ → ‖x - y‖ ≤ 1 / 2 →
    D (x, y) ≤ ENNReal.ofReal (C * Real.log (1 / ‖x - y‖) ^ (-θ))
  no_singular : ∀ x : Space d, ¬ NonposCharge.IsSingular D.toExtMetric x

structure IsModification (d : ℕ) (Dhat : ℝ → Distribution d → ContMetric d) : Prop where
  measurable : Measurable fun p : ℝ × Distribution d => Dhat p.1 p.2
  eq_metric : ∀ ζ ∈ Ioc 0 (zetaC d), ∀ D : Distribution d → LSCMetric (Space d), IsMedianMetric d ζ D →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P →
      ∀ᵐ ω ∂P, ∀ x y : Space d, D (h ω) (x, y) = ENNReal.ofReal ((Dhat ζ (h ω)).1 (x, y))

structure HasSubcriticalLimit (ε : ℝ → ℝ) (M : ℝ → ContMetric d) : Prop where
  continuous : ∀ ζ₀ ∈ Ioo 0 (zetaC d), ∀ K : Set (Space d), IsCompact K → Tendsto (fun ζ => supDiff K (M ζ) (M ζ₀)) (𝓝 ζ₀) (𝓝 0)
  limit : ∀ K : Set (Space d), IsCompact K → Tendsto (fun ζ => supDiff K (M ζ) (M (zetaC d))) (𝓝[<] zetaC d) (𝓝 0)
  modulus : ∀ θ ∈ Ioo 0 (zetaC d / (2 * √(2 * d))), ∀ K : Set (Space d), IsCompact K → ∃ C : ℝ, ∀ ζ ∈ Icc (zetaC d - ε θ) (zetaC d), ∀ x ∈ K, ∀ y ∈ K,
    0 < ‖x - y‖ → ‖x - y‖ ≤ 1 / 2 → (M ζ).1 (x, y) ≤ C * Real.log (1 / ‖x - y‖) ^ (-θ)
```

The metrics with median one exist, and any two are almost surely equal, so the theorems speak of one object:

```lean
theorem exists_isMedianMetric (hd : 3 ≤ d) {ζ : ℝ} (hζ : ζ ∈ Ioc 0 (zetaC d)) : ∃ D : Distribution d → LSCMetric (Space d), IsMedianMetric d ζ D

theorem isMedianMetric_unique (hd : 3 ≤ d) {ζ : ℝ} (hζ : ζ ∈ Ioc 0 (zetaC d)) {D E : Distribution d → LSCMetric (Space d)} (hD : IsMedianMetric d ζ D) (hE : IsMedianMetric d ζ E)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d) (hh : IsNormalizedLGF h P) : ∀ᵐ ω ∂P, ∀ x y : Space d, E (h ω) (x, y) = D (h ω) (x, y)
```

### How to read them

| Paper | Lean | File |
|---|---|---|
| h, with average zero on the unit sphere; its law | `IsNormalizedLGF h P`; `normLGFLaw d` | [`IsNormalizedLGF.lean`](../../HigherDimLQGMetric/Frozen/IsNormalizedLGF.lean#L26), [`NormLGFLaw.lean`](../../HigherDimLQGMetric/Frozen/NormLGFLaw.lean#L29) |
| Q_d(ζ) | `Q d ζ` | [`StatementDefs.lean`](../../SubcriticalLimit/StatementDefs.lean#L56), by [`IsDistanceExponent.lean`](../../HigherDimLQGMetric/Frozen/IsDistanceExponent.lean#L32) |
| c | `zetaC d` | [`StatementDefs.lean`](../../SubcriticalLimit/StatementDefs.lean#L59) |
| strong exponential metric, a function g ↦ D_g of the field | `IsStrongMetric ζ (Q d ζ) D` | [`AllChargeCovariance/StatementDefs.lean`](../../AllChargeCovariance/StatementDefs.lean#L46) |
| extended metrics, lower semicontinuous for the Euclidean topology | `LSCMetric (Space d)` | [`LowerSemicontinuous.lean`](../../PositiveQMetric/Metric/LowerSemicontinuous.lean#L21) |
| finite metrics which induce the Euclidean topology | `ContMetric d`; `M.1` is the distance function | [`ContMetric.lean`](../../HigherDimLQGMetric/Frozen/ContMetric.lean#L26) |
| D^ζ, with (1.1) | `IsMedianMetric d ζ D`, `MedianOne D` | [`StatementDefs.lean`](../../SubcriticalLimit/StatementDefs.lean#L68) |
| "induces the Euclidean topology" | `InducesEuclideanTopology D` | [`StatementDefs.lean`](../../SubcriticalLimit/StatementDefs.lean#L76) |
| sup over x, y ∈ K of \|M(x, y) − N(x, y)\| | `supDiff K M N`, with values in [0, ∞] | [`StatementDefs.lean`](../../SubcriticalLimit/StatementDefs.lean#L93) |
| same-field modification | `IsModification d Dhat` | [`StatementDefs.lean`](../../SubcriticalLimit/StatementDefs.lean#L99) |

- **Theorem A for every normalization.** `critical_topology` holds for every strong metric D with parameter c, not only for the one with median one. There is one event for all K and θ.
- **Continuity before the endpoint.** The clause `continuous` in Theorem B says that ζ ↦ D^ζ_h is continuous on all of (0, c) for locally uniform convergence. The paper fixes such a
  modification near c before it takes the limit. With this clause the family is unique up to one null set ([`modification_unique`](../../SubcriticalLimit/StatementCheckUse.lean#L50)).
- **The modification** is one Borel function of the field and of ζ, the same for every probability space. All its values are finite metrics which induce the Euclidean topology.
  For ζ outside (0, c] they are never used.
- **(1.3) and (1.4) in other words.** `supDiff` tends to zero exactly if the distances converge uniformly on K × K ([`tendsto_supDiff_iff`](../../SubcriticalLimit/StatementCheckForms.lean#L39));
  [`limit_to_critical`](../../SubcriticalLimit/StatementCheckUse.lean#L76) is (1.3) with the critical metric itself, and [`modulus_literal`](../../SubcriticalLimit/StatementCheckUse.lean#L85) is (1.4) with the supremum over ζ.
- **The topology.** `InducesEuclideanTopology D` is equivalent to equality of the two topologies ([`inducesEuclideanTopology_iff`](../../SubcriticalLimit/StatementCheckForms.lean#L23)).
- **The exponent.** For ζ > 0 there is exactly one number with the property which defines Q_d(ζ) ([`isDistanceExponent_iff`](../../SubcriticalLimit/StatementCheckQ.lean#L26)). Q_d(ζ) > √(2d) holds exactly
  for 0 < ζ < c ([`subcritical_iff`](../../SubcriticalLimit/StatementCheckQ.lean#L38)), Q_d(c) = √(2d) ([`Q_zetaC`](../../SubcriticalLimit/StatementCheckQ.lean#L41)), and 0 < c ≤ √(2d) − √(2d − 2) ([`zetaC_le`](../../SubcriticalLimit/StatementCheckQ.lean#L36)).
- **The metrics** are those of the [positive-Q release](../positive-q-metric/) ([`strong_iff_positiveQ`](../../SubcriticalLimit/StatementCheckMetric.lean#L87)), which is reference [1] of the paper.
- **The median** in (1.1) is the lower median. It is the only one: the law of the distance gives positive probability to every interval ([`N2`](../../SubcriticalLimit/Cn2Full.lean#L61)).
- "Almost surely" is `∀ᵐ`. Probability spaces are in `Type`; this is no restriction ([`ae_of_type`](../../SubcriticalLimit/StatementCheckMetric.lean#L47)).

**What is not included.** Measurability of the random constants C is not asserted. As in the paper, there is no rate in (1.3), nothing is claimed for θ ≥ c/(2√(2d)), and nothing for d = 2.
Lemma 8.1 of the paper also says that its metrics are proper geodesic metrics; this is not part of the theorem here.

## The proof

**The height of the field (Sections 2 and 4).** As in the paper, D^c is small near a point if the field stays below the critical line: the height V_n(z) = √(2d) n − H_n(z), with H_n the field
at scale e^(−n), must grow. Lemma 2.1, Lemma 2.2, Lemma 4.1, Proposition 4.2 and Corollary 4.3 are proved: V_n is at least a constant times log n at all points of a grid, and the sum over n ≥ m of
e^(−ηV_n) is at most a constant times m^(−θ). The ballot estimate, for which the paper cites the literature, is proved here.

**From the field to distances (Section 3).** Here the proof is different. The paper joins the scales by separating surfaces, made of boundaries of cubes, and by paths which cross them. This proof uses a lattice at every scale: an edge is *good* if its
end points have small distance after rescaling, bad edges have a finite range of dependence, and percolation estimates give an infinite cluster of good edges with small holes. Clusters of two successive scales meet, so chains of good edges
connect neighbouring points and scales. Their cost has exponential moments of every order, which together with the height gives (1.2). The bound (1.2) shows that D^c is finite and
continuous. That convergence for D^c implies Euclidean convergence is known for strong metrics, and so the two topologies agree.

**The limit (Sections 5 to 10).** The paper proves convergence on fixed surfaces, by a comparison of the metrics at two parameters along geodesics. Here this part is replaced by a theorem of this repository: the exponential metrics are almost surely
[continuous in the parameter](../charge-parameter-continuity/) in the topology of closed epigraphs, on the whole half-line. It gives convergence as ζ → c in this weaker sense. Then:

1. This convergence bounds the cost of the middle part of an edge for all rational ζ near c at the same time. The end parts are small copies of the same problem, so the bound for the
   whole edge follows by absorption.
2. The proof of (1.2) works for a countable family of parameters, with constants which do not depend on the family. So (1.2) holds with one constant for all rational ζ near c.
3. Convergence of epigraphs together with a common modulus of continuity is locally uniform convergence.
4. The medians converge, which gives the normalization (1.1).
5. Continuity on (0, c), from the release on [continuity in the subcritical regime](../higher-dimensional-lqg-continuity/), carries the result from rational to all real ζ.

| Part | Lean files | Content |
|---|---|---|
| Statements | `Statement*` | definitions; small theorems which test them (`StatementCheck*`) |
| Field | `Mx*` | Section 2: Lemmas 2.1 and 2.2 |
| Bridges | `Br*` | Section 4: Lemma 4.1, Proposition 4.2, Corollary 4.3 |
| Lattice | `A01*` to `A05*` | good edges, locality, holes, clusters which meet |
| Costs | `A06*` to `A10*` | chains of edges, their cost, exponential moments, comparison with the height |
| Theorem A | `A11*` to `A17*` | field event, the modulus (1.2) for a family of parameters, topology |
| Theorem B | `B01*` to `B05*`, `Bridge` | convergence at c, the middle of an edge, absorption, common modulus |
| Below c, and medians | `Cn1*`, `Cn2*` | the modification on (0, c); Section 10 |
| Exact statements of the steps, and how they fit together | `Skel*`, `Proofs/*` | each step is a `def St… : Prop`, which a theorem proves |

[RESULTS.md](RESULTS.md) goes through the numbered results of the paper one by one.

## How the statements were checked

- **Axioms.** [`Check.lean`](Check.lean) runs `assert_no_sorry` and `#print axioms` on the theorems. It also walks through every declaration of
  the project modules which they import and fails on any axiom other than the three standard ones.
- **Statements.** The Lean statements and all definitions below them were compared with the paper by two independent reviewers (AI agents). Neither asked for a change. The statements were then
  fixed by checksum before the theorems were proved.
- **Tests.** The Euclidean metric satisfies the conclusions of both theorems, and the metric with all distances infinite does not satisfy that of Theorem A
  ([`euclid_hasCriticalTopology`](../../SubcriticalLimit/StatementCheckForms.lean#L73), [`const_hasSubcriticalLimit`](../../SubcriticalLimit/StatementCheckUse.lean#L39),
  [`not_hasCriticalTopology_discrete`](../../SubcriticalLimit/StatementCheckForms.lean#L104)).
- **Kernel.** The 80 modules of the development sources below the theorems were built from scratch in a separate copy, without an error, and Lean's `leanchecker`
  replayed them in the kernel one by one, again without an error, on 24 December 2026. (One of them only imports others and has no declarations.) The files here have the same
  proofs; they differ from those sources in comments only.
- **Public certificate.** `scripts/verify.py` compiles [`Check.lean`](Check.lean) after the fresh build of all modules.

The library has 81 Lean files (about 9,600 lines). It uses released libraries of this repository, mainly
[`NonposCharge`](../nonpositive-charge-metric/), [`HigherDimLQGMetric`](../higher-dimensional-lqg-metric/), [`PositiveQMetric`](../positive-q-metric/),
[`AllChargeCovariance`](../all-charge-conformal-covariance/), [`HigherDimLQGContinuity`](../higher-dimensional-lqg-continuity/) and, for Theorem B only,
[`ChargeContinuity`](../charge-parameter-continuity/) with the files in `StrongConfluence`: supporting files on geodesics and exponential metrics at every charge.

## Reproduce

```sh
lake exe cache get
lake build SubcriticalLimit
lake env lean results/critical-metric-subcritical-limit/Check.lean
```
