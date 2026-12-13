# Conformal dimension of subcritical and critical exponential metrics

Lean formalization of *Conformal dimension of subcritical and critical exponential metrics* (PDF of 23 November 2026,
32 pages; SHA-256 `3ac0f6d38941f89e74a2fea78105d6d17aac2be5712f2ef9634ed54fb171ead0`; AI-generated and unrefereed),
developed under Leonardo Bonanno's direction with AI assistance.
[Paper](https://leobon12.github.io/papers/conformal-dimension-exponential-metrics-d-ge-2.pdf)

This guide covers both cases of the paper:

- **[Subcritical case](#subcritical-case-0--γ--2d) 0 < γ < √(2d)**, with **no assumptions**: Theorem 1.2, Corollary
  1.3 and the planar part of Corollary 1.4 (library `ConformalDimension`).
- **[Critical case](#critical-case-γ--γ_c--2d) γ = γ_c = √(2d)**: Theorem 1.2, **conditional on the existence of the
  critical metric, which is not constructed in Lean** (library `CriticalCase`, shared with the
  [Minkowski-content guide](../minkowski-content/)).

Every theorem below depends only on `propext`, `Classical.choice` and `Quot.sound`.

> **Non-vacuity disclosure for the critical case: the critical metric is assumed, not constructed.** The critical
> theorem is proved **for every** metric `D` with `IsStrongExpMetric d ξ Q D` at the critical value Q = √(2d). **No such
> metric is constructed in Lean.** Until one is, the hypothesis may have no instance, and then the theorem is vacuous. It
> is conditional on an existence result for the continuous critical metric: for d ≥ 3, Theorem A of the paper's
> reference [11]; for d = 2, Ding–Gwynne, arXiv:2108.12067 (the paper's reference [3]). The proof does not use the
> existence of such a metric. The [positive-Q release](../positive-q-metric/) proves existence for d ≥ 3 and every Q > 0,
> but only of lower semicontinuous `ℝ≥0∞`-valued metrics, in a vocabulary not bridged to `IsStrongExpMetric`. Details
> below, under [Non-vacuity](#non-vacuity-the-critical-metric-is-assumed-not-constructed). The subcritical theorems are
> not affected: their non-vacuity is proved in Lean.

[Theorem 1.2](../../ConformalDimension/Frozen/Theorem12.lean#L42-L49) ·
[Theorem 1.2 at γ = √(2d)](../../CriticalCase/Frozen/CD/Theorem12Crit.lean#L49-L56) ·
[Frozen statements](../../ConformalDimension/Frozen/) and [at criticality](../../CriticalCase/Frozen/CD/) ·
[Providers](../../ConformalDimension/Assembly/) and [at criticality](../../CriticalCase/Frozen/Provider/CD/) ·
[Final chain](../../ConformalDimension/Main/Final.lean) · [Paper flaws at criticality](PAPER-FLAWS.md) ·
[Focused certificate](Check.lean)

## Subcritical case 0 < γ < √(2d)

The formalization proves, for every dimension d ≥ 2 and every 0 < γ < √(2d), that the exponential metric of the
whole-space log-correlated Gaussian field has conformal dimension d almost surely, with **no assumptions**: the theorems
depend only on `propext`, `Classical.choice` and `Quot.sound`. The metric inputs that the paper collects in its
Proposition 1.1, the Gaussian multiplicative chaos facts, the rooting identities, Brouwer's fixed point theorem in every
dimension and every other step are proved here or imported from the fully proved libraries of this repository.

### The results

The statements are frozen, one declaration per file, in [`ConformalDimension/Frozen/`](../../ConformalDimension/Frozen/),
all in the namespace `ConformalDimension`. Each is proved by a provider in
[`ConformalDimension/Assembly/`](../../ConformalDimension/Assembly/) that restates it verbatim.

| Paper | What the Lean statement says | Lean |
| --- | --- | --- |
| (1.1), §1 | quasisymmetric maps between metric spaces; the ordinary conformal dimension Cdim | `IsQuasisymmetric`, `MetricOn`, `confDim` |
| Theorem 1.2 | for every d ≥ 2, 0 < γ < √(2d), every ξ > 0 and every strong exponential metric D at (ξ, d/γ + γ/2): almost surely Cdim(ℝ^d, D_h) = d; and for each fixed p > d, almost surely some metric δ_p makes the identity (ℝ^d, D_h) → (ℝ^d, δ_p) quasisymmetric and has H^p_{δ_p}(ℝ^d) = 0 | [`theorem12`](../../ConformalDimension/Frozen/Theorem12.lean#L42-L49) |
| Corollary 1.3, d ≥ 3 | every weak subcritical exponential metric (the Contreras Hip–Zhuang weak class, arbitrary normalizers) has Cdim = d almost surely | [`corollary13`](../../ConformalDimension/Frozen/Corollary13.lean#L36-L41) |
| Corollary 1.3, d = 2 | every weak γ-LQG metric, 0 < γ < 2, has Cdim = 2 almost surely for the whole-plane GFF | [`corollary13_planar`](../../ConformalDimension/Frozen/Corollary13Planar.lean#L32-L37) |
| Corollary 1.4, planar part | the γ-LQG metric of Gwynne–Miller, 0 < γ < 2, has Cdim = 2 almost surely | [`corollary14_planar`](../../ConformalDimension/Frozen/Corollary14Planar.lean#L33-L38) |
| non-vacuity | the paper's metrics satisfy the hypotheses of Theorem 1.2: for d ≥ 3 at Q_d(ξ) = d/γ + γ/2, and for d = 2 (Gwynne–Miller's metric transported to ℝ²) | [`strong_nonempty_ge_three`](../../ConformalDimension/Frozen/StrongNonemptyGeThree.lean#L34-L37), [`strong_nonempty_two`](../../ConformalDimension/Frozen/StrongNonemptyTwo.lean#L36-L39) |

The statement of Theorem 1.2, copied from
[`ConformalDimension/Frozen/Theorem12.lean`](../../ConformalDimension/Frozen/Theorem12.lean#L42-L49) (inside
`namespace ConformalDimension`, with `open MeasureTheory Set` and `open HigherDimLQGMetric`):

```lean
theorem theorem12 :
    ∀ (d : ℕ) (γ ξ : ℝ), 2 ≤ d → 0 < γ → γ < Real.sqrt (2 * d) → 0 < ξ →
    ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      (∀ᵐ ω ∂P, confDim (D (h ω)).Space = d) ∧
      ∀ p : ℝ, (d : ℝ) < p → ∀ᵐ ω ∂P, ∃ δ : MetricOn (D (h ω)).Space,
        IsQuasisymmetric δ.pt ∧ μH[p] (univ : Set δ.Space) = 0 :=
```

The field, the strong and weak metric classes and the planar LQG metric are the frozen definitions of the
[higher-dimensional exponential metrics](../higher-dimensional-lqg-metric/) and [LQG metric](../lqg-metric/) releases
(`IsWholeSpaceLGF`, `IsStrongExpMetric`, `IsWeakExpMetric`, `LQGMetric.IsStrongLQGMetric`,
`LQGMetric.IsWeakLQGMetric`, `LQGMetric.IsWholePlaneGFF`); they are not redefined here.

**Not covered in this part.** The critical case γ = √(2d), which is the [next part](#critical-case-γ--γ_c--2d). The
sentence of Corollary 1.4 about the γ-LQG sphere: its proof in the paper is a sketch based on the three-insertion
representation of the sphere, whose objects are not available in Lean.

**Stronger than printed.** Theorem 1.2 holds for every strong metric at (ξ, d/γ + γ/2) and every ξ > 0; the relation
Q_d(ξ) = Q is never used. The paper's metric is covered by the two non-vacuity theorems.

### What the formalization found (subcritical)

Two gaps in the paper's argument were repaired, and every repaired statement is proved.

- **The metric at a sampled root (§7.3).** The proof of Proposition 7.2 reads the metric in coordinates centred at a
  point sampled from the chaos. The axioms give translation covariance only for each fixed translation, almost surely,
  and the chaos is singular to Lebesgue measure. The formalization proves instead that for Lebesgue-almost every point
  x, almost surely, the metric of the rooted field is the unrooted metric reweighted by the weight singular at x
  (`ae_ae_rooted_eq_singWeylScale`).
- **The metric of a field with a logarithmic singularity (§§5.1, 7).** The strong axioms do not determine D at such a
  field. The environment metric is defined as the monotone limit of D at fields whose insertion is cut off at radius
  1/(n + 1), and identified with the reweighted metric above (`envMetric`, `ae_ae_envMetric_eq`).

Smaller corrections: Lemma 4.3 needs a range hypothesis, which holds in both of its uses; Proposition 4.4(b) needs a
bounded offset in the radii. The lower half of the across-distance moments cited from Contreras Hip–Zhuang (Proposition
1.1(iii)) and Brouwer's fixed point theorem in every dimension (Milnor–Rogers route) are proved here. Several steps are
simpler in the subcritical case and are replaced: the hulls are sublevel sets of an escape level (no Alexander duality);
the stationary radial law is built from Brownian motion with drift; Lemma 6.1 follows from a union bound.

### How the subcritical statements were checked

- **Frozen statements.** The 14 frozen anchors (8 definitions, 6 theorems) were audited independently against the
  paper, with no required changes. Each theorem anchor's body is `by exact` its provider.
- **Two-key seals.** Each theorem was sealed when its proof landed (only the body changed, statement hash unchanged,
  standard axioms), and its proof route was then audited independently.
- **Kernel replay.** In the development workspace, `lake env leanchecker --fresh ConformalDimension.AllTargets`
  re-checked the whole library, the six theorems and their import closure, Mathlib included, in a fresh environment:
  exit 0 on 8 December 2026 (24 minutes), on the Lean sources exported here.

The library has 210 Lean files (about 49,000 lines). The four files in `ConformalDimension/Inputs/Dim2/` are verbatim
copies of HigherDimLQGMetric declarations with the hypothesis `3 ≤ d` relaxed to `2 ≤ d`.

## Critical case γ = γ_c = √(2d)

**Theorem 1.2 at γ = γ_c = √(2d)**, every d ≥ 2, is proved for every strong exponential metric at Q = √(2d), **conditional
on the existence of the critical metric, not constructed in Lean** (see the disclosure above and
[Non-vacuity](#non-vacuity-the-critical-metric-is-assumed-not-constructed) below). Apart from this hypothesis the theorem
assumes nothing. It is in the library [`CriticalCase`](../../CriticalCase/), which also proves the critical case of the
companion paper on Minkowski content ([guide](../minkowski-content/#critical-case-γ--2d)); the two share the critical
chaos and the probability tools. The library reuses `ConformalDimension` unchanged and proves what changes at
criticality.

### The theorem

The statement is frozen in [`CriticalCase/Frozen/CD/Theorem12Crit.lean`](../../CriticalCase/Frozen/CD/Theorem12Crit.lean#L49-L56).
It is proved by `by exact` its provider in [`Frozen/Provider/CD/`](../../CriticalCase/Frozen/Provider/CD/), which applies
the assembly `CriticalCase.CD.Assembly.theorem12_crit_impl`
([`CD/Assembly/FinalPlug.lean`](../../CriticalCase/CD/Assembly/FinalPlug.lean)).

| Paper | What the Lean statement says | Lean |
| --- | --- | --- |
| Theorem 1.2 at γ = γ_c = √(2d) (l. 125–135; convention (1.2), l. 58–72) | for every d ≥ 2, every ξ > 0 and every strong exponential metric D at (ξ, √(2d)), and every whole-space log-correlated field h on any probability space: almost surely Cdim(ℝ^d, D_h) = d; and for each fixed p > d, almost surely some metric δ_p makes the identity (ℝ^d, D_h) → (ℝ^d, δ_p) quasisymmetric and has H^p_{δ_p}(ℝ^d) = 0 | [`CriticalCase.CD.theorem12_crit`](../../CriticalCase/Frozen/CD/Theorem12Crit.lean#L49-L56) |

In plain words: fix d ≥ 2, **any ξ > 0** and any `D : DistRd d → ContMetric d` with
`IsStrongExpMetric d ξ (√(2d)) D`. Let `h : Ω → DistRd d` be any whole-space log-correlated Gaussian field
(`IsWholeSpaceLGF h P`, modulo constants) on any probability space (Ω, P) (with `Ω : Type`). Then:

- **(a)** almost surely `confDim (ℝ^d, D_h) = d`: no metric quasisymmetrically equivalent to D_h has Hausdorff
  dimension below d;
- **(b)** for each fixed p > d, almost surely there is a metric δ on ℝ^d such that the identity (ℝ^d, D_h) → (ℝ^d, δ) is
  quasisymmetric and the p-dimensional Hausdorff measure of (ℝ^d, δ) is 0.

There is no common exceptional event over p, no claim that the infimum is attained, and no claim of quasisymmetry to the
Euclidean metric, exactly as in the paper (l. 133–135). The statement has the same form as the subcritical
`ConformalDimension.theorem12`.

```lean
theorem CriticalCase.CD.theorem12_crit :
    ∀ (d : ℕ) (ξ : ℝ), 2 ≤ d → 0 < ξ →
    ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      (∀ᵐ ω ∂P, confDim (D (h ω)).Space = d) ∧
      ∀ p : ℝ, (d : ℝ) < p → ∀ᵐ ω ∂P, ∃ δ : MetricOn (D (h ω)).Space,
        IsQuasisymmetric δ.pt ∧ μH[p] (univ : Set δ.Space) = 0
```

(namespace `CriticalCase.CD`, with `open ConformalDimension HigherDimLQGMetric`.) The vocabulary is not redefined:
`IsStrongExpMetric`, `ContMetric`, `IsWholeSpaceLGF` and `DistRd` come from
[`HigherDimLQGMetric`](../higher-dimensional-lqg-metric/) (`ContMetric d` is the type of continuous metrics on ℝ^d that
induce the Euclidean topology; `IsStrongExpMetric d ξ Q` adds measurability, the length property, locality, Weyl scaling
simultaneous in f and the fixed-similarity coordinate change); `confDim`, `MetricOn` and `IsQuasisymmetric` are the
frozen definitions of the subcritical part.

**Every ξ > 0.** The paper fixes ξ = ξ_c = sup{t > 0 : Q_d(t) > √(2d)} (l. 66–68) and adds a convention for a plateau
of Q_d at √(2d) (l. 70–72). The theorem holds for every ξ > 0, which covers ξ_c (`HigherDimLQGContinuity.xiCrit`, with
`distExp_xiCrit` and `xiCrit_pos`) and every plateau value. The paper uses ξ_c only to cite the existence of the critical
metric, which the statement does not assert.

**Not covered at criticality.** Corollary 1.4 at γ = 2 (the planar critical case, which uses Ding–Gwynne [3] for the
Euclidean topology). Corollary 1.3 is subcritical in the paper itself and is in the subcritical part. The existence of
the critical metric (next section).

### Non-vacuity: the critical metric is assumed, not constructed

The theorem is proved **for every** metric `D` with `IsStrongExpMetric d ξ Q D` at the critical value Q = √(2d).
**No such metric is constructed in Lean.** Until one is, the hypothesis may have no instance, and then the theorem is
vacuous. It is conditional on an existence result for the continuous critical metric being supplied:

- **d ≥ 3:** the paper's reference [11], *Critical exponential metrics in higher dimensions: Euclidean topology and the
  subcritical limit* (AI-assisted research manuscript, 28 pages,
  [PDF](https://leobon12.github.io/papers/lqg-2026-10-26/critical-topology-and-subcritical-limit.pdf)), Theorem A. It
  gives finiteness at every point and the Euclidean topology at ξ = ξ_c (l. 104–106).
- **d = 2:** the paper's reference [3], J. Ding and E. Gwynne, *The critical Liouville quantum gravity metric induces the
  Euclidean topology*, arXiv:2108.12067. The paper cites [8, 4] for the construction and covariance.

What Lean does have does not close the gap:

- The [positive-Q release](../positive-q-metric/) (`PositiveQMetric.STMTREC.theorem12`) proves existence and uniqueness
  of the strong assignment for every Q > 0, so Q = √(2d) is included. But it covers only d ≥ 3, and its values are
  `LSCMetric`s: lower semicontinuous, `ℝ≥0∞`-valued metrics. They are not shown to be continuous, finite everywhere, or
  to induce the Euclidean topology.
- `PositiveQMetric` is stated in its own vocabulary (`Assembly.Rule`), which is not bridged to `ContMetric` and
  `IsStrongExpMetric`. No `PositiveQMetric` module is imported by `CriticalCase`.
- Nothing in Lean gives the critical metric for d = 2.

The proof does not use the existence of such a metric: the paper cites [11] and [3] only for existence. That is why the
existence result is out of scope rather than an unproved input. Apart from this hypothesis, the theorem assumes nothing:
every other input that the paper cites at criticality (the critical chaos, the crossing moments, the maximum tail, the
Bessel and CIR facts) is proved here or bypassed ([PAPER-FLAWS](PAPER-FLAWS.md) §2). The same disclosure applies to the
critical case of the [Minkowski-content guide](../minkowski-content/#non-vacuity-the-critical-metric-is-assumed-not-constructed).

### What the formalization found (critical)

The theorem was not found false as printed. [PAPER-FLAWS.md](PAPER-FLAWS.md) lists every GAP (a step the text does not
justify), IMPRECISE item (a statement or step that needs a missing hypothesis or a precise reading) and SIMPLER item (a
shorter or weaker-input route the proof took) recorded at criticality, with the Lean repair: 9 GAPs (two of them minor),
29 IMPRECISE and 11 SIMPLER entries (an entry may group several related findings). The most substantial:

- **From the covariant version back to D, and from the white-noise field to every field.** Proposition 10.2 works with a
  covariant version L "without changing D_h" and never returns from L to D; the proof of Theorem 1.2 is written for the
  white-noise field. Both transfers are proved here (`cd_thm_1_2_crit_version_transfer`;
  [`CD/Assembly/Transfer.lean`](../../CriticalCase/CD/Assembly/Transfer.lean)).
- **Root completion under the stationary law.** Moving the root completion from the barrier laws to the stationary law
  P_* needs P_*(sup of the inward path < ∞) = 1, which Lemma 7.1 does not give (its absolute continuity runs the other
  way). Proved (`ae_bddAbove_critPastLaw`, then `critLaw_null_of_barrierEnvLaw_null`).
- **The critical rooting identity (7.5).** "Passage to the chaos limits" is not automatic when the first moment is
  infinite. Proved by Fatou applied to an event and its complement plus the mean identity, with no martingale or L² bound.
- **Lemma 7.1.** The boundary asymptotic that fixes the constant ξ/2 is not justified (avoided: only the finiteness of an
  unknown constant is used), and the identification of the time-reversed CIR path with (7.4) is a sketch (proved:
  `CriticalCase.CD.Radial.reversalIdentification`, with (7.4) as the definition of P_*).
- **Statement level.** (4.10) is false for v < 0 (its only consumer has v ≥ 0); Proposition 5.1 hides that K₀ is chosen
  last; Lemma 8.1 omits the smallness 64α^{1−ζ} < 1; the completed rooted metric is never said to be a length metric;
  (7.7)–(7.8) need a root-completion premise. The critical crossing moments that Proposition 1.1 cites follow from the
  strong axioms for every Q ≥ 0, and the Ding–Roy–Zeitouni maximum tail is replaceable by a one-point tilt.

### The proof (critical)

- **The critical chaos** ([`Chaos/`](../../CriticalCase/Chaos/)), built once for both papers from §10 of the
  Minkowski-content paper at δ = 0 (the barrier tail, the critical harmonic martingale and the critical derivative
  measure: see that [guide](../minkowski-content/#the-proof-critical)), with (10.5) as measures for every compact set
  at once ([`Exact.lean`](../../CriticalCase/Chaos/Exact.lean)) and the chaos facts that §§6–7 cite: the coarse
  decomposition (6.2), negative moments, logarithmic deficit growth on a grid (replacing the Ding–Roy–Zeitouni tail) and
  the rooting identity (7.5) ([`Decomp.lean`](../../CriticalCase/Chaos/Decomp.lean),
  [`NegMoment.lean`](../../CriticalCase/Chaos/NegMoment.lean), [`Grid.lean`](../../CriticalCase/Chaos/Grid.lean),
  [`Rooting.lean`](../../CriticalCase/Chaos/Rooting.lean), [`CDFacts.lean`](../../CriticalCase/Chaos/CDFacts.lean)).
- **Probability tools** ([`Prob/`](../../CriticalCase/Prob/), shared): continuous-time submartingale convergence,
  Gaussian walks below a barrier, time reversal of stationary chains, the inverse Palm formula and the Bessel and
  Laplace facts of Lemma 7.1.
- **The paper at a = 0** ([`CD/`](../../CriticalCase/CD/)): Proposition 1.1 at criticality
  ([`CD/Relax/`](../../CriticalCase/CD/Relax/)); the critical radial law P_* defined by (7.4), its stationarity, the
  estimates of §4 at a = 0, Lemma 7.1, Proposition 5.1 and the root completion
  ([`CD/Radial/`](../../CriticalCase/CD/Radial/)); deficits and ball masses at Q = γ_c, Lemma 6.1 and Proposition 6.2
  ([`CD/Deficit/`](../../CriticalCase/CD/Deficit/), [`CD/BallMass/`](../../CriticalCase/CD/BallMass/)); the rooted
  field, the rooting identity and the identification (7.7)–(7.8) ([`CD/Rooting/`](../../CriticalCase/CD/Rooting/));
  Proposition 7.2 ([`CD/Main/`](../../CriticalCase/CD/Main/)); and the assembly of Theorem 1.2 with the transfers from L
  to D and from the white-noise field to every field ([`CD/Assembly/`](../../CriticalCase/CD/Assembly/)). The parts of
  the paper that do not change at criticality (the filled balls of §2, the global quasisymmetric metric of §8, the
  dimension calculation of §9 and the step from Proposition 7.2 to Theorem 1.2) are imported from the subcritical
  `ConformalDimension` library.

| Paper | Lean |
|---|---|
| §1 (statement) | `CriticalCase/Frozen/CD/`, `Frozen/Provider/CD/` |
| Proposition 1.1 (metric inputs at criticality) | `CD/Relax/` |
| §2 (filled balls and annular paths) | `ConformalDimension` (reused) |
| §§3–4 (the stationary radial parameter at a = 0, annular marks) | `CD/Radial/`, `Prob/` |
| §5 (products of geometric weights, Proposition 5.1, root completion) | `CD/Radial/Prop51.lean`, `CD/Radial/RootCompletion.lean`, `CD/Radial/EnvProper.lean` |
| §6 (uniform mass of metric balls at Q = γ_c) | `Chaos/`, `CD/Deficit/`, `CD/BallMass/` |
| §7 (critical rooting, Lemma 7.1, Proposition 7.2) | `CD/Radial/Lemma71.lean`, `CD/Radial/Stationary.lean`, `CD/Rooting/`, `CD/Main/` |
| §§8–9 (the global quasisymmetric metric, the dimension calculation) | `ConformalDimension` (reused), `CD/Assembly/` |
| §10 (simultaneous covariance) | `CD/Relax/Prop11.lean`, `CD/Assembly/Main.lean` |

### How the critical statement was checked

- **Frozen statement.** The statement was audited against the paper by two independent statement audits (AUD-STCD-1
  and AUD-STCD-2), both passing with no excess hypothesis. The author approved the exact Lean code before any proof work
  began (12 December 2026); it was frozen, together with the Minkowski-content statement, with 65 pinned inputs (60
  library files, both papers, three tools), and a guard checked at every step that no frozen statement or pin changed
  by a single byte. A cosmetic defect remains: the docstring of the frozen file still says "State `DRAFT_SORRY`: the
  body is exactly `by sorry`". That text lies in the frozen bytes and could not change; the body is the `by exact` line.
- **Two-key seal.** Key 1: only the proof body changed (`by exact` the provider), the statement hash is unchanged,
  standard axioms. Key 2: an independent refute-first audit of the proof route and the seal's mechanics (AUD-SEAL-CD).
- **Kernel replay.** In the development workspace, `lake env leanchecker --fresh CriticalCase.Frozen.CD.Theorem12Crit`
  re-checked the theorem and its whole import closure, Mathlib included, in a fresh environment, on 13 December 2026: 19
  minutes, exit 0. The released files are byte-identical to the replayed ones.
- **Source dependency graph.** The proof structure of the paper at criticality was extracted from the frozen root (283
  nodes, 696 edges) and reviewed. Every node marked as a gap in the source was a proof obligation, never an assumption;
  each was proved or avoided.

`CriticalCase` has 150 Lean files (72,148 lines) and the root [`CriticalCase.lean`](../../CriticalCase.lean): exactly the
import closure of the two frozen critical theorems (this one and the Minkowski-content one); 109 of the files are in the
closure of this theorem. The development's unused routes are not included. Every other module of the closure belongs
to a library released earlier and is unchanged.

## The focused certificate

[`Check.lean`](Check.lean) covers both cases. It runs `assert_no_sorry` and `#print axioms` on the six subcritical
theorems and on `CriticalCase.CD.theorem12_crit`, `assert_no_sorry` on the critical provider, prints the frozen
definitions, and walks every declaration of the included project modules (`ConformalDimension`, `CriticalCase` and the
libraries they import), failing on any axiom other than `propext`, `Classical.choice` and `Quot.sound`. No file of
either library contains `sorry`, declares an `axiom`, or uses `native_decide`. `scripts/verify.py` compiles it after the
fresh build of all modules.

## Reproduce

```sh
lake exe cache get
lake build ConformalDimension.AllTargets CriticalCase.Frozen.CD.Theorem12Crit
lake env lean results/conformal-dimension-exponential-metrics/Check.lean
lake env leanchecker --fresh ConformalDimension.AllTargets
lake env leanchecker --fresh CriticalCase.Frozen.CD.Theorem12Crit
```
