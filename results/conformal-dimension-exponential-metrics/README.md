# Conformal dimension of subcritical exponential metrics

> **Subcritical case only.** This release formalizes the paper in the subcritical case 0 < γ < √(2d). The critical case
> γ = √(2d) (Theorem 1.2) is formalized in the [critical-case release](../critical-case/), conditionally on the existence
> of the continuous critical metric, which is not constructed in Lean.

Lean formalization of **Theorem 1.2, Corollary 1.3 and the planar part of Corollary 1.4** of *Conformal dimension of subcritical and critical
exponential metrics* (PDF of 23 November 2026, 32 pages; SHA-256
`3ac0f6d38941f89e74a2fea78105d6d17aac2be5712f2ef9634ed54fb171ead0`; AI-generated and unrefereed), developed under
Leonardo Bonanno's direction with AI assistance. [Paper](https://leobon12.github.io/papers/conformal-dimension-exponential-metrics-d-ge-2.pdf)

The formalization proves, for every dimension d ≥ 2 and every 0 < γ < √(2d), that the exponential metric of the
whole-space log-correlated Gaussian field has conformal dimension d almost surely, with **no assumptions**: the theorems
depend only on `propext`, `Classical.choice` and `Quot.sound`. The metric inputs that the paper collects in its
Proposition 1.1, the Gaussian multiplicative chaos facts, the rooting identities, Brouwer's fixed point theorem in every
dimension and every other step are proved here or imported from the fully proved libraries of this repository.

[Theorem 1.2](../../ConformalDimension/Frozen/Theorem12.lean#L42-L49) · [Frozen statements](../../ConformalDimension/Frozen/) ·
[Providers](../../ConformalDimension/Assembly/) · [Final chain](../../ConformalDimension/Main/Final.lean) ·
[Focused certificate](Check.lean)

## The results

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

**Not covered.** The critical case γ = √(2d) (Theorem 1.2 there is in the [critical-case release](../critical-case/)). The sentence of Corollary 1.4 about the γ-LQG sphere: its proof in the
paper is a sketch based on the three-insertion representation of the sphere, whose objects are not available in Lean.

**Stronger than printed.** Theorem 1.2 holds for every strong metric at (ξ, d/γ + γ/2) and every ξ > 0; the relation
Q_d(ξ) = Q is never used. The paper's metric is covered by the two non-vacuity theorems.

## What the formalization found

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

## How the statements were checked

- **Frozen statements.** The 14 frozen anchors (8 definitions, 6 theorems) were audited independently against the
  paper, with no required changes. Each theorem anchor's body is `by exact` its provider.
- **Two-key seals.** Each theorem was sealed when its proof landed (only the body changed, statement hash unchanged,
  standard axioms), and its proof route was then audited independently.
- **Kernel replay.** In the development workspace, `lake env leanchecker --fresh ConformalDimension.AllTargets`
  re-checked the whole library, the six theorems and their import closure, Mathlib included, in a fresh environment:
  exit 0 on 8 December 2026 (24 minutes), on the Lean sources exported here.
- **Public certificate.** [`Check.lean`](Check.lean) checks that the six theorems contain no `sorry`, prints their
  axioms, and audits every declaration of the included project modules. `scripts/verify.py` compiles it after the
  fresh build of all modules.

The library has 210 Lean files (about 49,000 lines). The four files in `ConformalDimension/Inputs/Dim2/` are verbatim
copies of HigherDimLQGMetric declarations with the hypothesis `3 ≤ d` relaxed to `2 ≤ d`.

## Reproduce

```sh
lake exe cache get
lake build ConformalDimension.AllTargets
lake env lean results/conformal-dimension-exponential-metrics/Check.lean
lake env leanchecker --fresh ConformalDimension.AllTargets
```
