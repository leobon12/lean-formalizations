# The critical case γ = √(2d): conformal dimension and Minkowski content of exponential metrics

A Lean formalization of the **critical case γ = √(2d)** of the main results of two companion papers, developed under
Leonardo Bonanno's direction with AI assistance:

- **CD**: *Conformal dimension of subcritical and critical exponential metrics* (PDF of 23 November 2026, 32 pages;
  SHA-256 `3ac0f6d38941f89e74a2fea78105d6d17aac2be5712f2ef9634ed54fb171ead0`; AI-generated and unrefereed):
  **Theorem 1.2 at γ = γ_c = √(2d)**, every d ≥ 2.
  [Paper](https://leobon12.github.io/papers/conformal-dimension-exponential-metrics-d-ge-2.pdf)
- **MK**: *Almost sure Minkowski content for subcritical and critical exponential metrics in every dimension* (PDF of
  23 November 2026, 40 pages; SHA-256 `1b35f7559010596963b71777b3d35ebedf60adea35512030a90c0334c1aa6966`; AI-generated
  and unrefereed): **Theorem 1.1 at γ = √(2d)**, every d ≥ 2, with the critical derivative measure.
  [Paper](https://leobon12.github.io/papers/minkowski-content-all-dimensions.pdf)

The subcritical cases 0 < γ < √(2d) of both papers were released earlier, with no assumptions, as
[conformal dimension of subcritical exponential metrics](../conformal-dimension-exponential-metrics/)
(`ConformalDimension`) and [Minkowski content of subcritical exponential metrics](../minkowski-content/)
(`MinkowskiContent`). This release reuses those libraries unchanged and proves what changes at criticality.

Both theorems are proved, and each depends only on `propext`, `Classical.choice` and `Quot.sound`.

> **Non-vacuity disclosure: the critical metric is assumed, not constructed.** Both theorems are proved **for every**
> metric `D` with `IsStrongExpMetric d ξ Q D` at the critical value Q = √(2d). **No such metric is constructed in
> Lean.** Until one is, the hypothesis may have no instance, and then both theorems are vacuous. They are conditional on
> an existence result for the continuous critical metric: for d ≥ 3, Theorem A of CD's reference [11]; for d = 2,
> Ding–Gwynne, arXiv:2108.12067 (CD's reference [3]). Neither proof uses the existence of such a metric. The
> [positive-Q release](../positive-q-metric/) proves existence for d ≥ 3 and every Q > 0, but only of lower
> semicontinuous `ℝ≥0∞`-valued metrics, in a vocabulary not bridged to `IsStrongExpMetric`. Details below, under
> [Non-vacuity](#non-vacuity-the-critical-metric-is-assumed-not-constructed).

[MK Theorem 1.1 at γ = √(2d)](../../CriticalCase/Frozen/MK/Theorem11Crit.lean#L54-L73) ·
[CD Theorem 1.2 at γ = √(2d)](../../CriticalCase/Frozen/CD/Theorem12Crit.lean#L49-L56) ·
[Frozen statements](../../CriticalCase/Frozen/) · [Providers](../../CriticalCase/Frozen/Provider/) ·
[Paper flaws](PAPER-FLAWS.md) · [Focused certificate](Check.lean)

## The theorems

The statements are frozen, one declaration per file, in [`CriticalCase/Frozen/`](../../CriticalCase/Frozen/). Each is
proved by `by exact` its provider in [`Frozen/Provider/`](../../CriticalCase/Frozen/Provider/), which applies the
assembly (`CriticalCase.MK.Assembly.theorem11_crit_impl`,
[`MK/Assembly/Theorem11CritPlug.lean`](../../CriticalCase/MK/Assembly/Theorem11CritPlug.lean); and
`CriticalCase.CD.Assembly.theorem12_crit_impl`, [`CD/Assembly/FinalPlug.lean`](../../CriticalCase/CD/Assembly/FinalPlug.lean)).

| Paper | What the Lean statement says | Lean |
| --- | --- | --- |
| MK Theorem 1.1 at γ = √(2d) (l. 28–44; white-noise form l. 50–63; Theorem 10.2 at δ = 0) | for every d ≥ 2, every ξ > 0 and every strong exponential metric D at (ξ, √(2d)): one constant c > 0, then for every white noise, almost surely the critical derivative measure M exists and ε^{γ/ξ} N_ε(A; D_{h̄+f}) → c e^{γ(F+f)}M(A) for every continuous f and every bounded Borel continuity set A, for closed and open balls | [`CriticalCase.MK.theorem11_crit`](../../CriticalCase/Frozen/MK/Theorem11Crit.lean#L54-L73) |
| CD Theorem 1.2 at γ = γ_c = √(2d) (l. 125–135; convention (1.2), l. 58–72) | for every d ≥ 2, every ξ > 0 and every strong exponential metric D at (ξ, √(2d)), and every whole-space log-correlated field h on any probability space: almost surely Cdim(ℝ^d, D_h) = d; and for each fixed p > d, almost surely some metric δ_p makes the identity (ℝ^d, D_h) → (ℝ^d, δ_p) quasisymmetric and has H^p_{δ_p}(ℝ^d) = 0 | [`CriticalCase.CD.theorem12_crit`](../../CriticalCase/Frozen/CD/Theorem12Crit.lean#L49-L56) |

The vocabulary comes from the earlier releases and is not redefined: `IsStrongExpMetric`, `ContMetric`,
`IsWholeSpaceLGF`, `DistRd` and `addFun` from [`HigherDimLQGMetric`](../higher-dimensional-lqg-metric/) (`ContMetric d`
is the type of continuous metrics on ℝ^d that induce the Euclidean topology; `IsStrongExpMetric d ξ Q` adds
measurability, the length property, locality, Weyl scaling simultaneous in f and the fixed-similarity coordinate
change); `confDim`, `MetricOn` and `IsQuasisymmetric` from `ConformalDimension`, and its white-noise fields
`Chaos.bandField` and `Chaos.hbar`; `coverNum`, `openCoverNum` and `Field.couplingF` from `MinkowskiContent`; white
noise (`WN`, `IsWhiteNoise`) from `HigherDimLFPP`.

### MK Theorem 1.1 at γ = √(2d)

Fix d ≥ 2 and γ = √(2d), so that Q = d/γ + γ/2 = √(2d) = γ. Fix any ξ > 0 and any metric assignment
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
`open HigherDimLFPP (Rd WN IsWhiteNoise)`.)

### CD Theorem 1.2 at γ = γ_c = √(2d)

Fix d ≥ 2, **any ξ > 0** and any `D : DistRd d → ContMetric d` with `IsStrongExpMetric d ξ (√(2d)) D`. Let
`h : Ω → DistRd d` be any whole-space log-correlated Gaussian field (`IsWholeSpaceLGF h P`, modulo constants) on any
probability space (Ω, P) (with `Ω : Type`). Then:

- **(a)** almost surely `confDim (ℝ^d, D_h) = d`: no metric quasisymmetrically equivalent to D_h has Hausdorff
  dimension below d;
- **(b)** for each fixed p > d, almost surely there is a metric δ on ℝ^d such that the identity (ℝ^d, D_h) → (ℝ^d, δ) is
  quasisymmetric and the p-dimensional Hausdorff measure of (ℝ^d, δ) is 0.

There is no common exceptional event over p, no claim that the infimum is attained, and no claim of quasisymmetry to the
Euclidean metric, exactly as in CD (l. 133–135). The statement has the same form as the subcritical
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

(namespace `CriticalCase.CD`, with `open ConformalDimension HigherDimLQGMetric`.)

### Statement conventions

- **Every ξ > 0.** CD fixes ξ = ξ_c = sup{t > 0 : Q_d(t) > √(2d)} (l. 66–68) and adds a convention for a plateau of
  Q_d at √(2d) (l. 70–72). Both theorems hold for every ξ > 0, which covers ξ_c (`HigherDimLQGContinuity.xiCrit`, with
  `distExp_xiCrit` and `xiCrit_pos`) and every plateau value. CD uses ξ_c only to cite the existence of the critical
  metric, which these statements do not assert.
- **MK in its white-noise form.** MK states its measure convention for the white-noise field (l. 50–63) and couples the
  normalized whole-space field as h̄ = X + F only at l. 184–189 and 2245–2249. The theorem is stated in that form, with
  µ_{h̄+f} = e^{γ(F+f)} M^crit_X. A random additive constant is a perturbation f. The field-intrinsic form, a critical
  chaos of an arbitrary h, is not covered (below).
- **Open balls on every bounded Borel continuity set.** MK states the open-ball limit on compact sets (l. 36–41). Closed-
  and open-ball counts sandwich each other, so the open-ball limit holds on every bounded Borel continuity set.
- **The vague limit is of signed measures.** The approximations (γt − X_t)e^{γX_t − dt} dx are signed; the statement
  asks for convergence of ∫ φ against them, for every φ ∈ C_c, to ∫ φ dM with M positive and locally finite.

### Not covered

- CD Corollary 1.4 at γ = 2 (the planar critical case, which uses Ding–Gwynne [3] for the Euclidean topology). CD
  Corollary 1.3 is subcritical in the paper itself and was released with the subcritical case.
- MK in the field-intrinsic form, with the critical chaos of an arbitrary log-correlated field h rather than of the
  white noise: that form would need a critical-chaos universality theorem, for which there is no source.
- The existence of the critical metric (next section).

## Non-vacuity: the critical metric is assumed, not constructed

Both theorems are proved **for every** metric `D` with `IsStrongExpMetric d ξ Q D` at the critical value Q = √(2d).
**No such metric is constructed in Lean.** Until one is, the hypothesis may have no instance, and then both theorems are
vacuous. They are conditional on an existence result for the continuous critical metric being supplied:

- **d ≥ 3:** CD's reference [11], *Critical exponential metrics in higher dimensions: Euclidean topology and the
  subcritical limit* (AI-assisted research manuscript, 28 pages,
  [PDF](https://leobon12.github.io/papers/lqg-2026-10-26/critical-topology-and-subcritical-limit.pdf)), Theorem A. It
  gives finiteness at every point and the Euclidean topology at ξ = ξ_c (CD l. 104–106).
- **d = 2:** CD's reference [3], J. Ding and E. Gwynne, *The critical Liouville quantum gravity metric induces the
  Euclidean topology*, arXiv:2108.12067. CD cites [8, 4] for the construction and covariance.

What Lean does have does not close the gap:

- The [positive-Q release](../positive-q-metric/) (`PositiveQMetric.STMTREC.theorem12`) proves existence and uniqueness
  of the strong assignment for every Q > 0, so Q = √(2d) is included. But it covers only d ≥ 3, and its values are
  `LSCMetric`s: lower semicontinuous, `ℝ≥0∞`-valued metrics. They are not shown to be continuous, finite everywhere, or
  to induce the Euclidean topology.
- `PositiveQMetric` is stated in its own vocabulary (`Assembly.Rule`), which is not bridged to `ContMetric` and
  `IsStrongExpMetric`. No `PositiveQMetric` module is imported by this release.
- Nothing in Lean gives the critical metric for d = 2.

Neither proof uses the existence of such a metric: CD cites [11] and [3] only for existence, and MK (l. 26–27) asserts
no construction. That is why the existence result is out of scope rather than an unproved input. Apart from this
hypothesis, the theorems assume nothing: every other input that CD and MK cite at criticality (the critical chaos, the
crossing moments, the maximum tail, the Bessel and CIR facts) is proved here or bypassed (PAPER-FLAWS §3).

## What the formalization found

Neither main theorem was found false as printed. [PAPER-FLAWS.md](PAPER-FLAWS.md) lists every GAP (a step the text does
not justify), IMPRECISE item (a statement or step that needs a missing hypothesis or a precise reading) and SIMPLER item
(a shorter or weaker-input route the proofs took) recorded at criticality, with the Lean repair: in CD, 9 GAPs (two of
them minor), 29 IMPRECISE and 11 SIMPLER entries; in MK, 2 GAPs, 15 IMPRECISE and 11 SIMPLER entries (an entry may
group several related findings). The most substantial:

- **CD: from the covariant version back to D, and from the white-noise field to every field.** CD's Proposition 10.2
  works with a covariant version L "without changing D_h" and never returns from L to D; its proof of Theorem 1.2 is
  written for the white-noise field. Both transfers are proved here (`cd_thm_1_2_crit_version_transfer`;
  [`CD/Assembly/Transfer.lean`](../../CriticalCase/CD/Assembly/Transfer.lean)).
- **CD: root completion under the stationary law.** Moving the root completion from the barrier laws to the stationary
  law P_* needs P_*(sup of the inward path < ∞) = 1, which Lemma 7.1 does not give (its absolute continuity runs the
  other way). Proved (`ae_bddAbove_critPastLaw`, then `critLaw_null_of_barrierEnvLaw_null`).
- **CD: the critical rooting identity (7.5).** "Passage to the chaos limits" is not automatic when the first moment is
  infinite. Proved by Fatou applied to an event and its complement plus the mean identity, with no martingale or L² bound.
- **CD Lemma 7.1.** The boundary asymptotic that fixes the constant ξ/2 is not justified (avoided: only the finiteness
  of an unknown constant is used), and the identification of the time-reversed CIR path with (7.4) is a sketch (proved:
  `CriticalCase.CD.Radial.reversalIdentification`, with (7.4) as the definition of P_*).
- **CD, statement level.** (4.10) is false for v < 0 (its only consumer has v ≥ 0); Proposition 5.1 hides that K₀ is
  chosen last; Lemma 8.1 omits the smallness 64α^{1−ζ} < 1; the completed rooted metric is never said to be a length
  metric; (7.7)–(7.8) need a root-completion premise. The critical crossing moments that Proposition 1.1 cites follow
  from the strong axioms for every Q ≥ 0, and the Ding–Roy–Zeitouni maximum tail is replaceable by a one-point tilt.
- **MK.** The jointly continuous version of the coarse fields is asserted without argument; shrinking internal domains
  are proved only for m-adic descendants of [0, 1]^d but used for every cube; (7.6) is stated for unit cubes and used for
  other sides; (10.5) needs Borel tests; the real-time limits of Lemma 10.1 need path continuity; stationarity must be
  stated at the white-noise level; and the absolute convergence claimed in Theorem 12.1 holds only on the barrier event.

## The proof

The sealed anchors are `by exact` the providers in [`Frozen/Provider/`](../../CriticalCase/Frozen/Provider/), which are
the assemblies `CriticalCase.MK.Assembly.theorem11_crit_impl` and `CriticalCase.CD.Assembly.theorem12_crit_impl`.

- **The critical chaos, shared by both papers** ([`Chaos/`](../../CriticalCase/Chaos/)), built from MK §10 at δ = 0:
  the sharp barrier tail (6.4) and (10.4) ([`Barrier.lean`](../../CriticalCase/Chaos/Barrier.lean)), the critical
  harmonic martingale of Lemma 10.1 ([`Martingale.lean`](../../CriticalCase/Chaos/Martingale.lean)), the
  barrier-truncated limit measures ν^a ([`Killed.lean`](../../CriticalCase/Chaos/Killed.lean)), the critical derivative
  measure of Theorem 10.2 as an almost-sure vague limit along real t ([`Limit.lean`](../../CriticalCase/Chaos/Limit.lean),
  [`Vague.lean`](../../CriticalCase/Chaos/Vague.lean)), (10.5) as measures for every compact set at once
  ([`Exact.lean`](../../CriticalCase/Chaos/Exact.lean)), and the chaos facts that CD §§6–7 cite: the coarse
  decomposition (6.2), negative moments, logarithmic deficit growth on a grid (replacing the Ding–Roy–Zeitouni tail) and
  the rooting identity (7.5) ([`Decomp.lean`](../../CriticalCase/Chaos/Decomp.lean),
  [`NegMoment.lean`](../../CriticalCase/Chaos/NegMoment.lean), [`Grid.lean`](../../CriticalCase/Chaos/Grid.lean),
  [`Rooting.lean`](../../CriticalCase/Chaos/Rooting.lean), [`CDFacts.lean`](../../CriticalCase/Chaos/CDFacts.lean)).
- **Probability tools** ([`Prob/`](../../CriticalCase/Prob/)): continuous-time submartingale convergence, Gaussian walks
  below a barrier, time reversal of stationary chains, the inverse Palm formula and the Bessel and Laplace facts of
  Lemma 7.1.
- **MK at δ = 0** ([`MK/`](../../CriticalCase/MK/)): the boundary exponents at Q = γ (§4.4, (5.1):
  [`MK/Params/`](../../CriticalCase/MK/Params/)); the oscillation tilting of (6.2)
  ([`MK/Gauss/`](../../CriticalCase/MK/Gauss/)); the critical versions of §§6–9 (the tree and trimmed-tree bounds,
  Lemma 8.1, (7.6) for every side, Proposition 9.2, shrinking for every cube: [`MK/Crit/`](../../CriticalCase/MK/Crit/)),
  the killed Brownian motion and Lemma 11.1 at δ = 0 ([`MK/Killed/`](../../CriticalCase/MK/Killed/)), the occupation
  theorems of §§11–12 ([`MK/Occupation/`](../../CriticalCase/MK/Occupation/),
  [`MK/CoarseOcc/`](../../CriticalCase/MK/CoarseOcc/)), the cube assembly and positivity of §13
  ([`MK/Cube/`](../../CriticalCase/MK/Cube/), [`MK/Positivity/`](../../CriticalCase/MK/Positivity/)) and the final chain
  of §14 ([`MK/Final/Chain.lean`](../../CriticalCase/MK/Final/Chain.lean)).
- **CD at a = 0** ([`CD/`](../../CriticalCase/CD/)): Proposition 1.1 at criticality
  ([`CD/Relax/`](../../CriticalCase/CD/Relax/)); the critical radial law P_* defined by (7.4), its stationarity, the
  estimates of §4 at a = 0, Lemma 7.1, Proposition 5.1 and the root completion ([`CD/Radial/`](../../CriticalCase/CD/Radial/));
  deficits and ball masses at Q = γ_c, Lemma 6.1 and Proposition 6.2 ([`CD/Deficit/`](../../CriticalCase/CD/Deficit/),
  [`CD/BallMass/`](../../CriticalCase/CD/BallMass/)); the rooted field, the rooting identity and the identification
  (7.7)–(7.8) ([`CD/Rooting/`](../../CriticalCase/CD/Rooting/)); Proposition 7.2
  ([`CD/Main/`](../../CriticalCase/CD/Main/)); and the assembly of Theorem 1.2 with the transfers from L to D and from
  the white-noise field to every field ([`CD/Assembly/`](../../CriticalCase/CD/Assembly/)). The parts of CD that do not
  change at criticality (the filled balls of §2, the global quasisymmetric metric of §8, the dimension calculation of
  §9 and the step from Proposition 7.2 to Theorem 1.2) are imported from the subcritical `ConformalDimension` library.

## How the statements were checked

- **Axioms.** [`Check.lean`](Check.lean) runs `assert_no_sorry` and `#print axioms` on both theorems and
  `assert_no_sorry` on both providers. Each report lists only `propext`, `Classical.choice` and `Quot.sound`. It also
  walks every declaration of the included project modules and fails on any other axiom. No file of the released library
  contains `sorry`, declares an `axiom`, or uses `native_decide` or `maxHeartbeats 0`.
- **Frozen statements.** Each statement was audited against its paper by two independent statement audits (MK: AUD-STMK-1
  and AUD-STMK-2; CD: AUD-STCD-1 and AUD-STCD-2), all passing with no excess hypothesis. The author approved the exact
  Lean code before any proof work began (12 December 2026), and both were frozen with 65 pinned inputs (60 library
  files, both papers, three tools). A guard checked at every step that neither frozen statement nor any pin changed by a single byte.
  A cosmetic defect remains: the docstrings of the two frozen files still say "State `DRAFT_SORRY`: the body is exactly
  `by sorry`". That text lies in the frozen bytes and could not change; the bodies are the `by exact` lines.
- **Two-key seals.** Key 1: only the proof body changed (`by exact` the provider), the statement hash is unchanged,
  standard axioms. Key 2: an independent refute-first audit of the proof route and the seal's mechanics (AUD-SEAL-MK,
  AUD-SEAL-CD). Both theorems carry both keys.
- **Kernel replay.** In the development workspace, `lake env leanchecker --fresh` on each frozen module re-checked the
  theorem and its whole import closure, Mathlib included, in a fresh environment, on 13 December 2026: MK in 35 minutes,
  CD in 19 minutes, both exit 0. The released files are byte-identical to the replayed ones.
- **Source dependency graphs.** The proof structure of each paper at criticality was extracted from the frozen roots
  (MK: 344 nodes, 861 edges; CD: 283 nodes, 696 edges) and reviewed. Every node marked as a gap in the source was a proof
  obligation, never an assumption; each was proved or avoided.
- **Public certificate.** `scripts/verify.py` compiles [`Check.lean`](Check.lean) after the fresh build of all modules.

The released library has 150 Lean files (72,148 lines) and the root
[`CriticalCase.lean`](../../CriticalCase.lean): exactly the import closure of the two frozen theorems. The development's
unused routes are not included. Of the 2,666 modules in the closure, the other 2,516 belong to libraries released
earlier (`HigherDimLQGMetric`, `LQGMetric`, `LBMHigherDim`, `ParameterizedWalk`, `GMCTilings`, `ConformalDimension`,
`QuantumZipper`, `BouRabeeGwynne`, `MinkowskiContent`, `HigherDimLFPP`, `ReflectedWalk`, `LQGDimension`, `GaussianLQG`,
`HigherDimLQGContinuity`, `InteractingSLE`) and are unchanged.

## Paper sections and Lean folders

| Paper | Lean |
|---|---|
| CD §1, MK §1 (statements) | `Frozen/`, `Frozen/Provider/` |
| CD Proposition 1.1 (metric inputs at criticality) | `CD/Relax/` |
| CD §2 (filled balls and annular paths) | `ConformalDimension` (reused) |
| CD §§3–4 (the stationary radial parameter at a = 0, annular marks) | `CD/Radial/`, `Prob/` |
| CD §5 (products of geometric weights, Proposition 5.1, root completion) | `CD/Radial/Prop51.lean`, `CD/Radial/RootCompletion.lean`, `CD/Radial/EnvProper.lean` |
| CD §6 (uniform mass of metric balls at Q = γ_c) | `Chaos/`, `CD/Deficit/`, `CD/BallMass/` |
| CD §7 (critical rooting, Lemma 7.1, Proposition 7.2) | `CD/Radial/Lemma71.lean`, `CD/Radial/Stationary.lean`, `CD/Rooting/`, `CD/Main/` |
| CD §§8–9 (the global quasisymmetric metric, the dimension calculation) | `ConformalDimension` (reused), `CD/Assembly/` |
| CD §10 (simultaneous covariance) | `CD/Relax/Prop11.lean`, `CD/Assembly/Main.lean` |
| MK §§2–4 (metric assumptions, the Gaussian field, local metric moments) | `MinkowskiContent` (reused) |
| MK §5 (boundary covering estimates) | `MinkowskiContent` (reused), `MK/Params/` |
| MK §§6–9 (tree bounds, trimmed trees, neighbouring counts, the local toll) | `MK/Gauss/`, `MK/Crit/` |
| MK §10 (the harmonic martingale and the critical measure) | `Chaos/`, `MK/Filtration/` |
| MK §§11–12 (sampled occupation, occupation with the coarse profile) | `MK/Killed/`, `MK/Occupation/`, `MK/CoarseOcc/` |
| MK §§13–14 (almost sure covering content, perturbations and continuity sets) | `MK/Cube/`, `MK/Positivity/`, `MK/Final/`, `MK/Assembly/` |

## Reproduce

```sh
lake exe cache get
lake build CriticalCase
lake env lean results/critical-case/Check.lean
lake env leanchecker --fresh CriticalCase.Frozen.MK.Theorem11Crit
lake env leanchecker --fresh CriticalCase.Frozen.CD.Theorem12Crit
```
