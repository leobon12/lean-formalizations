# The small-disorder constant of whole-space LFPP in every dimension d ≥ 2

A Lean formalization of **Theorem 1.1** of *The small-disorder constant for exponential metrics of the whole-space
log-correlated field* (PDF of 21 October 2026, 22 pages; SHA-256
`910c4a7f590f6d5d96d873d7b9607c4f9f7fecda8bd99f6b47c4ba6d4f2d817f`; AI-generated and unrefereed), developed under
Leonardo Bonanno's direction with AI assistance.
[Paper](https://leobon12.github.io/papers/lfpp-small-disorder-constant.pdf)

The formalization proves Theorem 1.1 **in full**, for every dimension d ≥ 2, with **no assumptions**: the theorem depends
only on `propext`, `Classical.choice` and `Quot.sound`. Nothing the paper takes as input is assumed. That includes Theorem
1.1 of the accompanying manuscript on the small-parameter limit of higher-dimensional LFPP (already formalized in this
repository as `HigherDimLFPP.theorem11`, see the [guide](../higher-dim-lfpp/)), the inequality the paper takes from its
second accompanying manuscript, both halves of the Parisi-type bounds it takes from Ben Arous–Kivimae, and the numerical
certificates the paper says a script performs. The main imports are the
[higher-dimensional LFPP](../higher-dim-lfpp/) and [higher-dimensional exponential metrics](../higher-dimensional-lqg-metric/)
releases (`HigherDimLFPP`, `HigherDimLQGMetric`: the field, the LFPP distance, the exponent and its limit) and the Gaussian
tools of `LQGMetric` and `LQGDimension`.

[Theorem 1.1](../../LFPPSmallDisorder/Frozen/Theorem11.lean#L46-L69) ·
[Provider](../../LFPPSmallDisorder/Frozen/Provider/Theorem11.lean) ·
[Assembly](../../LFPPSmallDisorder/Assembly/Theorem11.lean#L154) ·
[Paper flaws](PAPER-FLAWS.md) · [Focused certificate](Check.lean)

## The theorem

**Theorem 1.1** (`LFPPSmallDisorder.theorem11`). There is one function `k : ℕ → ℝ` with three properties.

1. **k is the small-disorder coefficient (1.7).** Fix d ≥ 2 and a mollifier φ ∈ C_c^∞(ℝ^d) that is nonnegative, radial and of
   unit mass. Let h be the whole-space log-correlated field (1.1), normalized to have zero average over the unit sphere, and
   put h*_ε = h ∗ φ_ε (1.2). Let D be the LFPP distance (1.3) from 0 to e₁ inside the cube (−2, 2)^d: the infimum of
   ∫₀¹ e^{ξ h*_ε(P(t))} |P′(t)| dt over piecewise C¹ paths P in the cube. Let 𝔞_ε be the lower median of D (1.4). Then there
   is ξ₀ > 0 such that for every ξ ∈ (0, ξ₀) the limit λ(ξ) = lim_{ε↓0} log 𝔞_ε / log ε exists (1.5), and
   λ(ξ)/ξ^{4/3} → k(d) as ξ ↓ 0.
2. **The bounds (1.8).** For every d ≥ 2, 0.19967021 (d − 1)^{2/3} < k(d) ≤ C∞ (d − 1)^{2/3}, where
   C∞ = 3π^{2/3}/2^{7/3} ≈ 1.27688.
3. **The limit (1.9).** k(d)/(d − 1)^{2/3} → C∞ as d → ∞.

In Lean the field's law is `HigherDimLQGMetric.normLGFLaw d`, h*_ε(x) is written inline as
`(ε ^ d)⁻¹ * h (testAffinePull (-ε) x φ)` (that is, ⟨h, φ_ε(x − ·)⟩), the distance is `HigherDimLFPP.lfppDistance d ξ`, and
the lower median is `sInf {m | 2⁻¹ ≤ normLGFLaw d {h | D h ≤ m}}`. All of this vocabulary is frozen and sealed in the
host libraries; no definition made by this project occurs in the statement.

**Conventions** (approved by the author with the exact Lean statement, before any proof work):
- **one `k` for every admissible mollifier**: the paper fixes φ and writes k_d; its own text entails the stronger
  form, which implies the per-mollifier one;
- "for all sufficiently small ξ" is the existential ξ₀;
- the lower median is taken under the canonical normalized law (zero average over the unit sphere);
- the limit (1.9) is along ℕ, and (1.7), (1.8) and (1.9) share the one witness k.

### What the Lean statement does not include

- Only Theorem 1.1 is formalized. Not formalized: the γ-parametrization of §1.3 and its consequences (1.10)–(1.13), the
  effective evaluation of finite bounds in Proposition 4.2, the problem left open in dimension two (§6), and the intrinsic
  metric itself (the theorem is about the paper's own distance of the mollified field).
- (1.5) is proved for every ξ > 0, not only for small ξ; the frozen statement keeps the paper's ∃ ξ₀.
- The frozen header still says "State `DRAFT_SORRY`: the body is exactly `by sorry`". That text is part of the hashed frozen
  statement and was written at the freeze; the body is now the provider.

**Checks that the statement means what it says**, proved in Lean against the sealed theorem:
- the constants are exactly the paper's (0.19967021 = 19967021/10⁸; C∞³ = 27π²/128, and 1.2768 < C∞ < 1.2770);
- admissible mollifiers exist in every dimension, and the field law is a probability measure (no junk branch);
- every k satisfying (1.7) equals `HigherDimLFPP.kappa d` for all d ≥ 2, so the existential cannot be met by a free choice;
- the log-median is not eventually 0 (the junk value), and the exponent is positive for small ξ.

## Results proved on the way

Each is a closed theorem with only the three standard axioms (namespace `LFPPSmallDisorder`):
- **k₂ > 0.19967021**: [`P_LE_kappa_two_lower`](../../LFPPSmallDisorder/Lower/KappaTwo.lean#L103), from the atom bound
  (3.8), an exact cell certificate for (3.7) (`P_LC_cGeo_cert : 376737543/637534208 ≤ cGeoPhi`, an integer sum over
  4,096 cells evaluated by `decide +kernel`) and a quadrature certificate `LD.P_LD_J2_cert : 0.78966 ≤ J2 (3/20)`. With the
  dimension comparison of the host library this gives the lower bound in (1.8) in every dimension.
- **Theorem HESS** (a stronger form of (5.10)): [`P_H8_thmHESS`](../../LFPPSmallDisorder/Plug/Hessian.lean#L42).
- **Proposition 5.1**: [`P_P5e_prop51`](../../LFPPSmallDisorder/Plug/Hessian.lean#L50).
- **The lower half of (1.9)**: [`P_P5d_liminf_kappa_ge`](../../LFPPSmallDisorder/Plug/Hessian.lean#L56): for every θ > 0,
  eventually C∞ − θ ≤ κ_d/(d − 1)^{2/3}.
- **The upper bound with the factor m^{2/3}** ((2.20) and §2.6):
  [`P_U11_meanMaxAction_heat_le`](../../LFPPSmallDisorder/Plug/RouteU.lean#L63), from Proposition 2.1 for m transverse
  coordinates, [`P_U10_prop21`](../../LFPPSmallDisorder/Plug/RouteU.lean#L53).

## What the formalization found

No statement of the paper was found false as printed. The [list of flaws](PAPER-FLAWS.md) has about 45 entries (GAP,
IMPRECISE, SIMPLER), each with how it was settled: proved, avoided, or not used. The main ones:
- the step from the accompanying manuscript's exponent (in probability, for a band field) to the lower median of the
  mollified field is not written; it is proved here;
- the integer sum over the cells, the rationals and the enclosures of §3 are the output of a script that is not supplied;
  they are replaced by our own exact certificates, checked by the Lean kernel;
- the paper's (5.10) relies on the hard half of the Ben Arous–Kivimae Parisi formula; the formalization proves a stronger
  (5.10) by a Hessian ascent with no Parisi formula;
- the inequality taken from the second accompanying manuscript is replaced by a direct route (route S1), and the upper half of
  the Parisi-type bound by finite Gibbs-sum estimates (route U), so neither manuscript is needed.

## The proof

- **The bridge.** The normalized field is coupled with white noise; the mollified and band fields are compared uniformly on the
  box; convergence in probability becomes convergence of lower medians. With the accompanying manuscript's theorem
  (`HigherDimLFPP.theorem11`), the witness is k = `HigherDimLFPP.kappa`.
- **Lower half of (1.8).** Block paths give separated finite families; Proposition 3.1 for d = 2 is proved by averaging over
  sign flips (replacing the paper's measurable selector); the atom family, the cell certificate and the quadrature certificate
  give k₂ > 0.19967021.
- **Upper half of (1.8).** Route S1 reduces the bound to a logarithmic bound on a smooth action. Route U proves that bound on
  finite Gibbs sums: the cycle resolvent, Guerra's replica-symmetry-breaking bound at finite index, a cube–Jensen cavity bound,
  a per-shell bound, an exact identity showing the Parisi functional dominates the Guerra bound pointwise (a sum of Bregman
  divergences), the zero mode and Proposition 2.1, and the evaluation for the LFPP covariance with the factor m^{2/3}.
- **(1.9).** The Hessian route: truncation to a polynomial field, the law of the restricted Hessian, an edge count for the
  compressed random matrices (by Stein's identity and an approximate Dyson equation), site balance, the pathwise ascent on a
  product of spheres, Theorem HESS, Proposition 5.1, and the transfer to the asymptotic constant.

The assembly is [`theorem11_main_of`](../../LFPPSmallDisorder/Assembly/Theorem11.lean#L154), applied in the
[provider](../../LFPPSmallDisorder/Frozen/Provider/Theorem11.lean) to the upper bound `P_U11_meanMaxAction_heat_le` and the
lower half of (1.9) `P_P5d_liminf_kappa_ge`.

## How the statement was checked

- **Axioms.** [`Check.lean`](Check.lean) runs `assert_no_sorry` and `#print axioms` on `LFPPSmallDisorder.theorem11` and the
  results above, and `assert_no_sorry` on the provider. Each report lists only `propext`, `Classical.choice` and
  `Quot.sound`. It also walks every declaration of the included project modules and fails on any other axiom. No file of the
  released library contains `sorry`, declares an `axiom`, or uses `native_decide` or `maxHeartbeats`; the two numerical
  certificates use `decide +kernel` (checked by the kernel).
- **Frozen statement.** The frozen anchor was checked against the paper by two statement audits. The author approved the exact
  Lean code on 12 December 2026, before any proof work began. A guard checked at every step that the anchor and none of the
  25 pinned vocabulary files changed by a single byte. The anchor's body is `by exact` its provider.
- **Two-key seal.** Key 1: only the proof body changed, the statement hash is unchanged, standard axioms. Key 2: a fresh,
  refute-first audit that recomputed the statement hash, checked that the anchor is exactly the provider applied to closed
  theorems, scanned the full constant closure (77,991 constants) and rebuilt the anchor. Sealed on 13 December 2026.
- **Kernel replay.** In the development workspace, `lake env leanchecker --fresh LFPPSmallDisorder.Frozen.Theorem11`
  re-checked the sealed theorem and its import closure, Mathlib included, in a fresh environment: exit 0 on 13 December 2026.
- **Source dependency graph.** Before the proof work, the paper's argument was extracted into a reviewed dependency graph from
  the theorem; its amendments during the proof (the re-planned Hessian route and route U) were reviewed in three rounds. Its
  20 steps that the paper does not justify were proof obligations, never assumptions.
- **Public certificate.** `scripts/verify.py` compiles [`Check.lean`](Check.lean) after the fresh build of all modules.

The released library has 77 Lean files (about 32,840 lines): exactly the import closure of the frozen theorem module,
imported by the root [`LFPPSmallDisorder.lean`](../../LFPPSmallDisorder.lean). Every file is byte-identical to the
development commit on which the theorem was sealed and kernel-replayed.

## Paper sections and Lean folders

| Paper | Lean (`LFPPSmallDisorder/`) |
|---|---|
| §1 (statement, (1.1)–(1.9)) | `Frozen/`, `Defs/`, `Bridge/` (the median bridge), `Assembly/` |
| §2 (the upper bound: Proposition 2.1, (2.4)–(2.20)) | `Cycle/`, `Guerra/`, `Parisi/`, `RouteU/`, `Upper/`, `Profile/`, `S1/` (route S1) |
| §3 (the lower bound in d = 2: (3.2)–(3.14)) | `Lower/` (block paths, Proposition 3.1, cell and quadrature certificates, k₂) |
| §4 (Proposition 4.1) | `Asym/Prop41` |
| §5 (the asymptotic constant: (5.3)–(5.27), Theorem HESS) | `Hess/` (including `Hess/RMT/`), `Asym/`, `Entropy/`, `Plug/Hessian` |

`Plug/` holds the orchestrator's plug-in modules, which apply each conditional (early-start) result to its landed inputs.

## Reproduce

```sh
lake exe cache get
lake build LFPPSmallDisorder
lake env lean results/lfpp-small-disorder/Check.lean
lake env leanchecker --fresh LFPPSmallDisorder.Frozen.Theorem11
```
