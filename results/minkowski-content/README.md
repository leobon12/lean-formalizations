# Almost sure Minkowski content for subcritical and critical exponential metrics in every dimension

Lean formalization of *Almost sure Minkowski content for subcritical and critical exponential metrics in every
dimension* (PDF of 23 November 2026, 40 pages; SHA-256
`1b35f7559010596963b71777b3d35ebedf60adea35512030a90c0334c1aa6966`; AI-generated and unrefereed), developed under
Leonardo Bonanno's direction with AI assistance. [Paper](https://leobon12.github.io/papers/minkowski-content-all-dimensions.pdf)

This guide covers both cases of the paper's Theorem 1.1:

- **[Subcritical case](#subcritical-case-0--γ--2d) 0 < γ < √(2d)**, with **no assumptions** (library
  `MinkowskiContent`).
- **[Critical case](#critical-case-γ--2d) γ = √(2d)**, with the critical derivative measure, **conditional on the
  existence of the critical metric, which is not constructed in Lean** (library `CriticalCase`, shared with the
  [conformal-dimension guide](../conformal-dimension-exponential-metrics/)).

Both theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

> **Non-vacuity disclosure for the critical case: the critical metric is assumed, not constructed.** The critical
> theorem is proved **for every** metric `D` with `IsStrongExpMetric d ξ Q D` at the critical value Q = √(2d). **No such
> metric is constructed in Lean.** Until one is, the hypothesis may have no instance, and then the theorem is vacuous. It
> is conditional on an existence result for the continuous critical metric: for d ≥ 3, Theorem A of reference [11] of
> the companion conformal-dimension paper; for d = 2, Ding–Gwynne, arXiv:2108.12067. The proof does not use the
> existence of such a metric, and the paper asserts no construction (l. 26–27). The
> [positive-Q release](../positive-q-metric/) proves existence for d ≥ 3 and every Q > 0, but only of lower
> semicontinuous `ℝ≥0∞`-valued metrics, in a vocabulary not bridged to `IsStrongExpMetric`. Details below, under
> [Non-vacuity](#non-vacuity-the-critical-metric-is-assumed-not-constructed). The subcritical theorem is not affected.

[Theorem 1.1](../../MinkowskiContent/Frozen/Theorem11.lean#L43-L54) ·
[Theorem 1.1 at γ = √(2d)](../../CriticalCase/Frozen/MK/Theorem11Crit.lean#L54-L73) ·
[Frozen statements](../../MinkowskiContent/Frozen/) and [at criticality](../../CriticalCase/Frozen/MK/) ·
[Provider](../../MinkowskiContent/Assembly/Theorem11.lean) and [at criticality](../../CriticalCase/Frozen/Provider/MK/) ·
[Final chain](../../MinkowskiContent/Final/Chain.lean) and [at criticality](../../CriticalCase/MK/Final/Chain.lean) ·
[Paper flaws at criticality](PAPER-FLAWS.md) · [Focused certificate](Check.lean)

## Subcritical case 0 < γ < √(2d)

The formalization proves Theorem 1.1 for every dimension d ≥ 2 and every 0 < γ < √(2d) with **no assumptions**: the
theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. The local metric moments, the boundary covering
estimates, the killed one-dimensional Brownian motion, the chaos M_X, the sampled-occupation theorems, the identification
of M_X with the Gaussian multiplicative chaos of the field and every other step are proved here or imported from the
fully proved libraries of this repository, in particular the [conformal dimension](../conformal-dimension-exponential-metrics/)
and [Liouville Brownian motion](../liouville-brownian-motion/) releases.

### The theorem

Write N_ε(A; D) for the least number of closed D-balls of radius ε, with centres anywhere, that cover A, and Δ = γ/ξ.
For every d ≥ 2, 0 < γ < √(2d), ξ > 0 and every strong exponential metric D at (ξ, Q = d/γ + γ/2), there is a
deterministic constant c ∈ (0, ∞) such that, for every whole-space log-correlated Gaussian field h on any probability
space, almost surely, simultaneously for every continuous f and every bounded Borel set A with µ_{h+f}(∂A) = 0 (both may
depend on the field),

ε^Δ N_ε(A; D_{h+f}) → c µ_{h+f}(A) as ε ↓ 0 through all positive radii,

and the same holds with open balls. Here µ_{h+f} = e^{γf} µ_h, where µ_h is the canonical (sphere-average) Gaussian
multiplicative chaos of h from the [Liouville Brownian motion release](../liouville-brownian-motion/).

The statement, copied from [`MinkowskiContent/Frozen/Theorem11.lean`](../../MinkowskiContent/Frozen/Theorem11.lean#L43-L54)
(inside `namespace MinkowskiContent`, with `open MeasureTheory Set Filter Topology`, `open HigherDimLQGMetric` and
`open HigherDimLFPP (Rd)`):

```lean
theorem theorem11 :
    ∀ (d : ℕ) (γ ξ : ℝ), 2 ≤ d → 0 < γ → γ < Real.sqrt (2 * d) → 0 < ξ →
    ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D →
    ∃ c : ℝ, 0 < c ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsWholeSpaceLGF h P →
      ∀ᵐ ω ∂P, ∀ f : C(Rd d, ℝ), ∀ A : Set (Rd d), Bornology.IsBounded A → MeasurableSet A →
        LBMHigherDim.gmcAddFun γ (h ω) f (frontier A) = 0 →
        Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ (γ / ξ)) * (coverNum (D (addFun (h ω) f)) ε A : ℝ≥0∞))
            (𝓝[>] 0) (𝓝 (ENNReal.ofReal c * LBMHigherDim.gmcAddFun γ (h ω) f A)) ∧
        Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ (γ / ξ)) * (openCoverNum (D (addFun (h ω) f)) ε A : ℝ≥0∞))
            (𝓝[>] 0) (𝓝 (ENNReal.ofReal c * LBMHigherDim.gmcAddFun γ (h ω) f A)) :=
```

`coverNum` and `openCoverNum` are frozen definitions of this library (Mathlib's external covering number of A in the
metric space of D, with closed and with open balls). The metric axioms and the field are the frozen definitions of the
[higher-dimensional exponential metrics release](../higher-dimensional-lqg-metric/).

**The normalization of the measure.** The paper normalizes µ by its white-noise construction (µ_{X+f} = e^{γf} M_X) and
allows any fixed deterministic positive normalization. The Lean statement uses the canonical chaos of h, a measurable
function of the field. On the white-noise space, where the normalized field is X + F with F continuous, almost surely
the canonical chaos equals c_K e^{γF} M_X with a deterministic c_K ∈ (0, ∞) (`Identify.canonGMC_hbar_eq`,
`Identify.cK_pos`), so the constant of `theorem11` is c = c_*/c_K, as in the paper.

**Not covered in this part.** The critical case γ = √(2d), with its derivative measure, which is the
[next part](#critical-case-γ--2d).

**Stronger than printed.** The open-ball limit holds for every bounded Borel continuity set; the paper states it on
compact sets. Every ξ > 0 is allowed, with no relation between Q_d(ξ) and Q.

### What the formalization found (subcritical)

No statement of the paper on the subcritical route was found false. One step is missing: in §14, "the measure covariance
gives µ_h = c_K e^{γF} M_X" is, for a chaos defined from the field itself, a Gaussian multiplicative chaos identification
theorem rather than a convention; it is proved here for the canonical chaos, together with the transfer from the
white-noise space to a field on any probability space. Several parts of the argument that the paper writes to cover the
critical case are not needed when Q > √(2d) and are replaced by shorter subcritical arguments: the barrier-truncated and
trimmed trees of §§6.2–7, the exponential barrier tail (6.4), Lemma 8.1 with the pair sums of §9, the Itô calculus of
Lemma 10.1, and the restriction p < 3/2 in Theorem 11.2. (At criticality these parts are needed and are formalized in
the next part.)

### The proof (subcritical)

`theorem11_impl` applies `Final.theorem11_of_three` ([`MinkowskiContent/Final/Chain.lean`](../../MinkowskiContent/Final/Chain.lean))
to three proved inputs: the occupation limit of §12 (`CoarseOcc.bOccStatement_holds`), the toll estimates (12.1)–(12.2)
for the unit-cube characteristic of §13 (`Prop92.hToll`), and the positivity of the constant for one radius density
(`Positivity.hPos`). The cube assembly of §13 gives the limit for finite unions of dyadic boxes on the white-noise space;
the transfer (`Transfer.theorem11_of_inputs`), the identification of the chaos and the deterministic endgame of §14 give
the frozen statement.

### How the subcritical statement was checked

- **Frozen statement.** The three frozen anchors (`coverNum`, `openCoverNum`, `theorem11`) were audited independently
  against the paper, with no change to any Lean statement.
- **Two-key seal.** Key 1: only the proof body changed, the statement hash is unchanged, standard axioms. Key 2: three
  independent audits of the proof route, with no required changes.
- **Kernel replay.** In the development workspace, `lake env leanchecker --fresh MinkowskiContent.AllTargets` re-checked
  the library, the theorem and its import closure, Mathlib included, in a fresh environment: exit 0 on 8 December 2026
  (31 minutes), on the Lean sources exported here.

The library has 156 Lean files (about 42,000 lines).

## Critical case γ = √(2d)

**Theorem 1.1 at γ = √(2d)**, every d ≥ 2, with the critical derivative measure, is proved for every strong exponential
metric at Q = √(2d), **conditional on the existence of the critical metric, not constructed in Lean** (see the
disclosure above and [Non-vacuity](#non-vacuity-the-critical-metric-is-assumed-not-constructed) below). Apart from this
hypothesis the theorem assumes nothing. It is in the library [`CriticalCase`](../../CriticalCase/), which also proves
the critical case of the companion paper on conformal dimension
([guide](../conformal-dimension-exponential-metrics/#critical-case-γ--γ_c--2d)); the two share the critical chaos and
the probability tools. The library reuses `MinkowskiContent` and `ConformalDimension` unchanged and proves what changes
at criticality.

### The theorem

The statement is frozen in [`CriticalCase/Frozen/MK/Theorem11Crit.lean`](../../CriticalCase/Frozen/MK/Theorem11Crit.lean#L54-L73).
It is proved by `by exact` its provider in [`Frozen/Provider/MK/`](../../CriticalCase/Frozen/Provider/MK/), which applies
the assembly `CriticalCase.MK.Assembly.theorem11_crit_impl`
([`MK/Assembly/Theorem11CritPlug.lean`](../../CriticalCase/MK/Assembly/Theorem11CritPlug.lean)).

| Paper | What the Lean statement says | Lean |
| --- | --- | --- |
| Theorem 1.1 at γ = √(2d) (l. 28–44; white-noise form l. 50–63; Theorem 10.2 at δ = 0) | for every d ≥ 2, every ξ > 0 and every strong exponential metric D at (ξ, √(2d)): one constant c > 0, then for every white noise, almost surely the critical derivative measure M exists and ε^{γ/ξ} N_ε(A; D_{h̄+f}) → c e^{γ(F+f)}M(A) for every continuous f and every bounded Borel continuity set A, for closed and open balls | [`CriticalCase.MK.theorem11_crit`](../../CriticalCase/Frozen/MK/Theorem11Crit.lean#L54-L73) |

In plain words: fix d ≥ 2 and γ = √(2d), so that Q = d/γ + γ/2 = √(2d) = γ. Fix any ξ > 0 and any metric assignment
`D : DistRd d → ContMetric d` with `IsStrongExpMetric d ξ Q D`. Then there is **one constant c > 0, chosen after D and
before any probability space**, with the following property. For every white noise W on any space (Ω, P) (with
`Ω : Type`), let X_t = `ConformalDimension.Chaos.bandField P W t` be the coarse field through logarithmic scale t,
h̄ = `ConformalDimension.Chaos.hbar P W ω` the coupled normalized whole-space field and F =
`MinkowskiContent.Field.couplingF P W ω`, so that h̄ = X + F. Almost surely there is a locally finite measure M on ℝ^d
such that:

- **M is the critical derivative measure.** For every continuous, compactly supported φ,
  ∫ φ(x) (γt − X_t(x)) e^{γX_t(x) − dt} dx → ∫ φ dM as t → ∞ through real t. Vague limits are unique, so this pins M
  down; no separate definition with a fallback value is involved.
- **The Minkowski content is c·µ.** For every continuous f and every bounded Borel set A with µ(∂A) = 0, where
  µ = e^{γ(F+f)}·M, as ε ↓ 0 through all positive radii,

  ε^{γ/ξ} N_ε(A; D_{h̄+f}) → c µ(A),

  both for closed-ball counts N_ε = `coverNum` and for open-ball counts `openCoverNum`.

One almost-sure event serves all φ, f and A together, and f and A may depend on the sample.

```lean
theorem CriticalCase.MK.theorem11_crit :
    ∀ (d : ℕ) [NeZero d] (γ ξ : ℝ), 2 ≤ d → γ = Real.sqrt (2 * d) → 0 < ξ →
    ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D →
    ∃ c : ℝ, 0 < c ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
      ∀ᵐ ω ∂P, ∃ M : Measure (Rd d), IsLocallyFiniteMeasure M ∧
        (∀ φ : Rd d → ℝ, Continuous φ → HasCompactSupport φ →
          Tendsto (fun t : ℝ => ∫ x, φ x * ((γ * t - ConformalDimension.Chaos.bandField P W t x ω) *
              Real.exp (γ * ConformalDimension.Chaos.bandField P W t x ω - d * t)))
            atTop (𝓝 (∫ x, φ x ∂M))) ∧
        ∀ f : C(Rd d, ℝ), ∀ A : Set (Rd d), Bornology.IsBounded A → MeasurableSet A →
          M.withDensity (fun x => ENNReal.ofReal (Real.exp (γ * (Field.couplingF P W ω x + f x)))) (frontier A) = 0 →
          Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ (γ / ξ)) *
              (coverNum (D (addFun (ConformalDimension.Chaos.hbar P W ω) f)) ε A : ℝ≥0∞))
            (𝓝[>] 0) (𝓝 (ENNReal.ofReal c *
              M.withDensity (fun x => ENNReal.ofReal (Real.exp (γ * (Field.couplingF P W ω x + f x)))) A)) ∧
          Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ (γ / ξ)) *
              (openCoverNum (D (addFun (ConformalDimension.Chaos.hbar P W ω) f)) ε A : ℝ≥0∞))
            (𝓝[>] 0) (𝓝 (ENNReal.ofReal c *
              M.withDensity (fun x => ENNReal.ofReal (Real.exp (γ * (Field.couplingF P W ω x + f x)))) A))
```

(namespace `CriticalCase.MK`, with `open MinkowskiContent HigherDimLQGMetric` and
`open HigherDimLFPP (Rd WN IsWhiteNoise)`.) The vocabulary comes from the earlier releases and is not redefined:
`IsStrongExpMetric`, `ContMetric`, `DistRd` and `addFun` from [`HigherDimLQGMetric`](../higher-dimensional-lqg-metric/);
the white-noise fields `Chaos.bandField` and `Chaos.hbar` from `ConformalDimension`; `coverNum`, `openCoverNum` and
`Field.couplingF` from the subcritical part; white noise (`WN`, `IsWhiteNoise`) from `HigherDimLFPP`.

### Statement conventions

- **Every ξ > 0.** The theorem holds for every ξ > 0, with no relation between Q_d(ξ) and Q; this covers the critical
  value ξ_c (`HigherDimLQGContinuity.xiCrit`).
- **The white-noise form.** The paper states its measure convention for the white-noise field (l. 50–63) and couples
  the normalized whole-space field as h̄ = X + F only at l. 184–189 and 2245–2249. The theorem is stated in that form,
  with µ_{h̄+f} = e^{γ(F+f)} M^crit_X. A random additive constant is a perturbation f. The field-intrinsic form, a
  critical chaos of an arbitrary h, is not covered (below).
- **Open balls on every bounded Borel continuity set.** The paper states the open-ball limit on compact sets
  (l. 36–41). Closed- and open-ball counts sandwich each other, so the open-ball limit holds on every bounded Borel
  continuity set.
- **The vague limit is of signed measures.** The approximations (γt − X_t)e^{γX_t − dt} dx are signed; the statement
  asks for convergence of ∫ φ against them, for every φ ∈ C_c, to ∫ φ dM with M positive and locally finite.

**Not covered at criticality.** The field-intrinsic form, with the critical chaos of an arbitrary log-correlated field h
rather than of the white noise: that form would need a critical-chaos universality theorem, for which there is no
source. The existence of the critical metric (next section).

### Non-vacuity: the critical metric is assumed, not constructed

The theorem is proved **for every** metric `D` with `IsStrongExpMetric d ξ Q D` at the critical value Q = √(2d).
**No such metric is constructed in Lean.** Until one is, the hypothesis may have no instance, and then the theorem is
vacuous. It is conditional on an existence result for the continuous critical metric being supplied:

- **d ≥ 3:** reference [11] of the companion conformal-dimension paper, *Critical exponential metrics in higher
  dimensions: Euclidean topology and the subcritical limit* (AI-assisted research manuscript, 28 pages,
  [PDF](https://leobon12.github.io/papers/lqg-2026-10-26/critical-topology-and-subcritical-limit.pdf)), Theorem A. It
  gives finiteness at every point and the Euclidean topology at ξ = ξ_c.
- **d = 2:** J. Ding and E. Gwynne, *The critical Liouville quantum gravity metric induces the Euclidean topology*,
  arXiv:2108.12067.

What Lean does have does not close the gap:

- The [positive-Q release](../positive-q-metric/) (`PositiveQMetric.STMTREC.theorem12`) proves existence and uniqueness
  of the strong assignment for every Q > 0, so Q = √(2d) is included. But it covers only d ≥ 3, and its values are
  `LSCMetric`s: lower semicontinuous, `ℝ≥0∞`-valued metrics. They are not shown to be continuous, finite everywhere, or
  to induce the Euclidean topology.
- `PositiveQMetric` is stated in its own vocabulary (`Assembly.Rule`), which is not bridged to `ContMetric` and
  `IsStrongExpMetric`. No `PositiveQMetric` module is imported by `CriticalCase`.
- Nothing in Lean gives the critical metric for d = 2.

The proof does not use the existence of such a metric, and the paper (l. 26–27) asserts no construction. That is why the
existence result is out of scope rather than an unproved input. Apart from this hypothesis, the theorem assumes nothing:
the critical chaos and every other input at criticality are proved here ([PAPER-FLAWS](PAPER-FLAWS.md) §2). The same
disclosure applies to the critical case of the
[conformal-dimension guide](../conformal-dimension-exponential-metrics/#non-vacuity-the-critical-metric-is-assumed-not-constructed).

### What the formalization found (critical)

The theorem was not found false as printed. [PAPER-FLAWS.md](PAPER-FLAWS.md) lists every GAP (a step the text does not
justify), IMPRECISE item (a statement or step that needs a missing hypothesis or a precise reading) and SIMPLER item (a
shorter or weaker-input route the proof took) recorded at criticality, with the Lean repair: 2 GAPs, 15 IMPRECISE and 11
SIMPLER entries (an entry may group several related findings). The most substantial: the jointly continuous version of
the coarse fields is asserted without argument; shrinking internal domains are proved only for m-adic descendants of
[0, 1]^d but used for every cube; (7.6) is stated for unit cubes and used for other sides; (10.5) needs Borel tests; the
real-time limits of Lemma 10.1 need path continuity; stationarity must be stated at the white-noise level; and the
absolute convergence claimed in Theorem 12.1 holds only on the barrier event.

### The proof (critical)

- **The critical chaos** ([`Chaos/`](../../CriticalCase/Chaos/)), built once for both papers from §10 at δ = 0: the
  sharp barrier tail (6.4) and (10.4) ([`Barrier.lean`](../../CriticalCase/Chaos/Barrier.lean)), the critical harmonic
  martingale of Lemma 10.1 ([`Martingale.lean`](../../CriticalCase/Chaos/Martingale.lean)), the barrier-truncated limit
  measures ν^a ([`Killed.lean`](../../CriticalCase/Chaos/Killed.lean)), the critical derivative measure of Theorem 10.2
  as an almost-sure vague limit along real t ([`Limit.lean`](../../CriticalCase/Chaos/Limit.lean),
  [`Vague.lean`](../../CriticalCase/Chaos/Vague.lean)). The conformal-dimension proof uses the same chaos for its
  §§6–7, with further facts proved on top of it (among them (10.5) as measures for every compact set at once,
  [`Exact.lean`](../../CriticalCase/Chaos/Exact.lean)).
- **Probability tools** ([`Prob/ContMart.lean`](../../CriticalCase/Prob/ContMart.lean), in the shared `Prob/` folder):
  continuous-time submartingale convergence.
- **The paper at δ = 0** ([`MK/`](../../CriticalCase/MK/)): the boundary exponents at Q = γ (§4.4, (5.1):
  [`MK/Params/`](../../CriticalCase/MK/Params/)); the oscillation tilting of (6.2)
  ([`MK/Gauss/`](../../CriticalCase/MK/Gauss/)); the critical versions of §§6–9 (the tree and trimmed-tree bounds,
  Lemma 8.1, (7.6) for every side, Proposition 9.2, shrinking for every cube: [`MK/Crit/`](../../CriticalCase/MK/Crit/)),
  the killed Brownian motion and Lemma 11.1 at δ = 0 ([`MK/Killed/`](../../CriticalCase/MK/Killed/)), the occupation
  theorems of §§11–12 ([`MK/Occupation/`](../../CriticalCase/MK/Occupation/),
  [`MK/CoarseOcc/`](../../CriticalCase/MK/CoarseOcc/)), the cube assembly and positivity of §13
  ([`MK/Cube/`](../../CriticalCase/MK/Cube/), [`MK/Positivity/`](../../CriticalCase/MK/Positivity/)) and the final chain
  of §14 ([`MK/Final/Chain.lean`](../../CriticalCase/MK/Final/Chain.lean)).

| Paper | Lean |
|---|---|
| §1 (statement) | `CriticalCase/Frozen/MK/`, `Frozen/Provider/MK/` |
| §§2–4 (metric assumptions, the Gaussian field, local metric moments) | `MinkowskiContent` (reused) |
| §5 (boundary covering estimates) | `MinkowskiContent` (reused), `MK/Params/` |
| §§6–9 (tree bounds, trimmed trees, neighbouring counts, the local toll) | `MK/Gauss/`, `MK/Crit/` |
| §10 (the harmonic martingale and the critical measure) | `Chaos/`, `MK/Filtration/` |
| §§11–12 (sampled occupation, occupation with the coarse profile) | `MK/Killed/`, `MK/Occupation/`, `MK/CoarseOcc/` |
| §§13–14 (almost sure covering content, perturbations and continuity sets) | `MK/Cube/`, `MK/Positivity/`, `MK/Final/`, `MK/Assembly/` |

### How the critical statement was checked

- **Frozen statement.** The statement was audited against the paper by two independent statement audits (AUD-STMK-1
  and AUD-STMK-2), both passing with no excess hypothesis. The author approved the exact Lean code before any proof work
  began (12 December 2026); it was frozen, together with the conformal-dimension statement, with 65 pinned inputs (60
  library files, both papers, three tools), and a guard checked at every step that no frozen statement or pin changed
  by a single byte. A cosmetic defect remains: the docstring of the frozen file still says "State `DRAFT_SORRY`: the
  body is exactly `by sorry`". That text lies in the frozen bytes and could not change; the body is the `by exact` line.
- **Two-key seal.** Key 1: only the proof body changed (`by exact` the provider), the statement hash is unchanged,
  standard axioms. Key 2: an independent refute-first audit of the proof route and the seal's mechanics (AUD-SEAL-MK).
- **Kernel replay.** In the development workspace, `lake env leanchecker --fresh CriticalCase.Frozen.MK.Theorem11Crit`
  re-checked the theorem and its whole import closure, Mathlib included, in a fresh environment, on 13 December 2026: 35
  minutes, exit 0. The released files are byte-identical to the replayed ones.
- **Source dependency graph.** The proof structure of the paper at criticality was extracted from the frozen root (344
  nodes, 861 edges) and reviewed. Every node marked as a gap in the source was a proof obligation, never an assumption;
  each was proved or avoided.

`CriticalCase` has 150 Lean files (72,148 lines) and the root [`CriticalCase.lean`](../../CriticalCase.lean): exactly the
import closure of the two frozen critical theorems (this one and the conformal-dimension one); 63 of the files are in
the closure of this theorem. The development's unused routes are not included. Every other module of the closure
belongs to a library released earlier and is unchanged.

## The focused certificate

[`Check.lean`](Check.lean) covers both cases. It runs `assert_no_sorry` and `#print axioms` on `MinkowskiContent.theorem11`
and `CriticalCase.MK.theorem11_crit`, `assert_no_sorry` on the critical provider, prints the frozen covering numbers and
the subcritical measure, and walks every declaration of the included project modules (`MinkowskiContent`,
`CriticalCase` and the libraries they import), failing on any axiom other than `propext`, `Classical.choice` and
`Quot.sound`. No file of either library contains `sorry`, declares an `axiom`, or uses `native_decide`.
`scripts/verify.py` compiles it after the fresh build of all modules.

## Reproduce

```sh
lake exe cache get
lake build MinkowskiContent.AllTargets CriticalCase.Frozen.MK.Theorem11Crit
lake env lean results/minkowski-content/Check.lean
lake env leanchecker --fresh MinkowskiContent.AllTargets
lake env leanchecker --fresh CriticalCase.Frozen.MK.Theorem11Crit
```
