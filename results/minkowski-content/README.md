# Almost sure Minkowski content of subcritical exponential metrics

> **Subcritical case only.** This release formalizes the paper in the subcritical case 0 < γ < √(2d). The critical case
> γ = √(2d) (Theorem 1.1 with the critical derivative measure) is formalized in the [critical-case release](../critical-case/),
> conditionally on the existence of the continuous critical metric, which is not constructed in Lean.

Lean formalization of **Theorem 1.1** of *Almost sure Minkowski content for subcritical and critical exponential metrics
in every dimension* (PDF of 23 November 2026, 40 pages; SHA-256
`1b35f7559010596963b71777b3d35ebedf60adea35512030a90c0334c1aa6966`; AI-generated and unrefereed), developed under
Leonardo Bonanno's direction with AI assistance. [Paper](https://leobon12.github.io/papers/minkowski-content-all-dimensions.pdf)

The formalization proves Theorem 1.1 for every dimension d ≥ 2 and every 0 < γ < √(2d) with **no assumptions**: the
theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. The local metric moments, the boundary covering
estimates, the killed one-dimensional Brownian motion, the chaos M_X, the sampled-occupation theorems, the identification
of M_X with the Gaussian multiplicative chaos of the field and every other step are proved here or imported from the
fully proved libraries of this repository, in particular the [conformal dimension](../conformal-dimension-exponential-metrics/)
and [Liouville Brownian motion](../liouville-brownian-motion/) releases.

[Theorem 1.1](../../MinkowskiContent/Frozen/Theorem11.lean#L43-L54) · [Frozen statements](../../MinkowskiContent/Frozen/) ·
[Provider](../../MinkowskiContent/Assembly/Theorem11.lean) · [Final chain](../../MinkowskiContent/Final/Chain.lean) ·
[Focused certificate](Check.lean)

## The theorem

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

**Not covered.** The critical case γ = √(2d), with its derivative measure (in the [critical-case release](../critical-case/)).

**Stronger than printed.** The open-ball limit holds for every bounded Borel continuity set; the paper states it on
compact sets. Every ξ > 0 is allowed, with no relation between Q_d(ξ) and Q.

## What the formalization found

No statement of the paper on the subcritical route was found false. One step is missing: in §14, "the measure covariance
gives µ_h = c_K e^{γF} M_X" is, for a chaos defined from the field itself, a Gaussian multiplicative chaos identification
theorem rather than a convention; it is proved here for the canonical chaos, together with the transfer from the
white-noise space to a field on any probability space. Several parts of the argument that the paper writes to cover the
critical case are not needed when Q > √(2d) and are replaced by shorter subcritical arguments: the barrier-truncated and
trimmed trees of §§6.2–7, the exponential barrier tail (6.4), Lemma 8.1 with the pair sums of §9, the Itô calculus of
Lemma 10.1, and the restriction p < 3/2 in Theorem 11.2.

## The proof

`theorem11_impl` applies `Final.theorem11_of_three` ([`MinkowskiContent/Final/Chain.lean`](../../MinkowskiContent/Final/Chain.lean))
to three proved inputs: the occupation limit of §12 (`CoarseOcc.bOccStatement_holds`), the toll estimates (12.1)–(12.2)
for the unit-cube characteristic of §13 (`Prop92.hToll`), and the positivity of the constant for one radius density
(`Positivity.hPos`). The cube assembly of §13 gives the limit for finite unions of dyadic boxes on the white-noise space;
the transfer (`Transfer.theorem11_of_inputs`), the identification of the chaos and the deterministic endgame of §14 give
the frozen statement.

## How the statement was checked

- **Frozen statement.** The three frozen anchors (`coverNum`, `openCoverNum`, `theorem11`) were audited independently
  against the paper, with no change to any Lean statement.
- **Two-key seal.** Key 1: only the proof body changed, the statement hash is unchanged, standard axioms. Key 2: three
  independent audits of the proof route, with no required changes.
- **Kernel replay.** In the development workspace, `lake env leanchecker --fresh MinkowskiContent.AllTargets` re-checked
  the library, the theorem and its import closure, Mathlib included, in a fresh environment: exit 0 on 8 December 2026
  (31 minutes), on the Lean sources exported here.
- **Public certificate.** [`Check.lean`](Check.lean) checks that the theorem contains no `sorry`, prints its axioms and
  audits every declaration of the included project modules. `scripts/verify.py` compiles it after the fresh build of all
  modules.

The library has 156 Lean files (about 42,000 lines).

## Reproduce

```sh
lake exe cache get
lake build MinkowskiContent.AllTargets
lake env lean results/minkowski-content/Check.lean
lake env leanchecker --fresh MinkowskiContent.AllTargets
```
