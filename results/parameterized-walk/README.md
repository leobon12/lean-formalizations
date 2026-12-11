# Parameterized random walk on orthogonal tilings

Lean formalization of Leonardo Bonanno's paper *Parameterized Random Walk Reflected off of Infinity on Orthogonal Tilings
Converges to Time-Changed Brownian Motion*. [Paper source](https://github.com/leobon12/Parameterized-Walk)

- **Every numbered entry of the revised paper** of 7 December 2026 (64 pages; SHA-256
  `b7eb9ba3c2432d874055975e6871ee3b1b659f08b2091da8eb1c2d78607e26d3`) has a Lean declaration: 108 entries (definitions,
  notations, lemmas, propositions, theorems, corollaries and remarks; numbered equations are not entries).
- **107 entries are complete**: every printed claim of the 79 theorems, propositions, lemmas and corollaries and of 12
  of the 13 remarks is stated and proved, and the 16 definitions and notations are defined with their printed content.
- **One printed claim is not proved: claim (i) of Remark 6.3**, "it is possible that X^n_{T^n} = ∞ with positive
  probability" (p. 39), for which the paper gives no proof. It is stated as the proposition
  `ParameterizedWalk.Paper.remark_6_3_claim_i_target` and proved equivalent to a deterministic statement about energy
  minimisers (`remark_6_3_claim_i_target_iff_deterministic`); no example is known, and tilings of bounded geometry near
  the singular set give probability 0. The entry `remark_6_3` proves the remark's other claims (ii)–(iv). Proposition 6.2
  does not depend on claim (i).
- **The five main theorems of the draft of 9 November 2026** (62 pages; SHA-256
  `e44d7e44b6693b7d26f03b7f691b8735d98d450b58a80224e2fcf67c65b0958a`), Theorems 1.8, 1.9, 1.10, 1.13 and 1.14, are sealed
  frozen theorems; the revised paper renumbers Theorem 1.10 as 1.11.

Everything depends only on `propext`, `Classical.choice` and `Quot.sound`. The results that the paper cites are proved,
never assumed: directly, or through the formalizations of the cited papers in this repository (`ReflectedWalk` for
Gwynne–Sung, `BouRabeeGwynne` for Bou-Rabee–Gwynne, `LBMHigherDim` for Bertacco–Gwynne).

[Entries](../../ParameterizedWalk/Paper/) · [Entries on Gaussian multiplicative chaos](../../ParameterizedWalkGMC/) ·
[Sealed theorems of the draft](../../ParameterizedWalk/Frozen/) · [Focused certificate](Check.lean)

## Where the entries live

The declaration of an entry is `ParameterizedWalk.Paper.<kind>_<section>_<number>`, for example `theorem_1_8`,
`definition_1_3` or `remark_8_2`. It states the whole printed entry in the printed setting. Its doc comment gives the
label, the PDF page, the printed statement and the relation of the Lean statement to it: literal, encoding (the same
content in another form, explained), or correction. Companion declarations carry the entry's name with a suffix
(`definition_1_3_iff_isAdmissible`, `theorem_1_13_uniform`, …).

| Module | Entries |
| --- | --- |
| [`Paper/S1.lean`](../../ParameterizedWalk/Paper/S1.lean) | Definitions 1.1, 1.6, 1.7, Remarks 1.2, 1.10, Theorems 1.13, 1.14 |
| [`Paper/S1Admissible.lean`](../../ParameterizedWalk/Paper/S1Admissible.lean) | Definition 1.3 |
| [`Paper/S1Printed.lean`](../../ParameterizedWalk/Paper/S1Printed.lean) | Remark 1.4, Theorem 1.8, Theorem 7.1, Remark 7.5, Corollary 9.13 |
| [`Paper/S1Walk.lean`](../../ParameterizedWalk/Paper/S1Walk.lean), [`S1Coupling.lean`](../../ParameterizedWalk/Paper/S1Coupling.lean) | Theorem 1.9, Remark 1.12; Theorem 1.11 |
| [`Paper/S2.lean`](../../ParameterizedWalk/Paper/S2.lean) | all 21 entries of §2 |
| [`Paper/S3.lean`](../../ParameterizedWalk/Paper/S3.lean), [`S3Ends.lean`](../../ParameterizedWalk/Paper/S3Ends.lean) | §3 (15 entries) |
| [`Paper/S4.lean`](../../ParameterizedWalk/Paper/S4.lean), [`S5.lean`](../../ParameterizedWalk/Paper/S5.lean) | §4 (3 entries), §5 (7 entries) |
| [`Paper/S6.lean`](../../ParameterizedWalk/Paper/S6.lean), [`S6Remark63.lean`](../../ParameterizedWalk/Paper/S6Remark63.lean) | §6 except Remark 6.3; Remark 6.3 |
| [`Paper/S7.lean`](../../ParameterizedWalk/Paper/S7.lean) | Lemmas 7.2–7.4 |
| [`Paper/S8Whitney.lean`](../../ParameterizedWalk/Paper/S8Whitney.lean) | §8.1: Propositions 8.1, 8.6, Remark 8.2, Lemmas 8.3–8.5, 8.7, 8.8 |
| [`Paper/S9Potential.lean`](../../ParameterizedWalk/Paper/S9Potential.lean), [`S9FeynmanKac.lean`](../../ParameterizedWalk/Paper/S9FeynmanKac.lean), [`S9FeynmanKac2.lean`](../../ParameterizedWalk/Paper/S9FeynmanKac2.lean) | §9.1: Lemmas 9.1–9.6, 9.8–9.10, 9.14, Proposition 9.7, Corollaries 9.11, 9.12 |
| [`Paper/S9Prokhorov.lean`](../../ParameterizedWalk/Paper/S9Prokhorov.lean) | §9.2: Lemmas 9.15, 9.16, Notations 9.17, 9.18, Propositions 9.19–9.21 |
| [`ParameterizedWalkGMC/PaperS8GMC.lean`](../../ParameterizedWalkGMC/PaperS8GMC.lean), [`PaperRemark15.lean`](../../ParameterizedWalkGMC/PaperRemark15.lean) | Propositions 8.9, 8.10; Remark 1.5 |

The three entries about Gaussian multiplicative chaos (Remark 1.5, Propositions 8.9 and 8.10) are in the separate
library `ParameterizedWalkGMC`, because they use the [GMC-sampled tilings](../gmc-sampled-tilings-quenched-convergence/)
and [Liouville Brownian motion](../liouville-brownian-motion/) libraries, which themselves import `ParameterizedWalk`.

The hypotheses of the main entries are shown satisfiable, and the entries are applied to the witnesses, for example
`theorem_1_8_applies_printed`, `theorem_1_8_applies_density_printed` (µ = (1 + ‖x‖)λ_D), `theorem_1_9_applies`
(infinite tilings), `theorem_1_11_applies`, `theorem_7_1_applies_printed`, `corollary_9_13_applies` and
`proposition_8_10_nonvacuous`.

## The main theorems of the draft

| Draft of 9 November 2026 | Sealed theorem (`ParameterizedWalk.…`) | Statement |
| --- | --- | --- |
| Theorem 1.8, walk, finite tilings | `walkConvergence_finiteTilings` | `Theorem18Statement` |
| Theorem 1.9, walk, infinite tilings | `walkConvergence_infiniteTilings` | `Theorem19Statement` |
| Theorem 1.10 (1.11 in the revision), coupling for a general singular set | `walkCoupling_shapeCondition` | `Theorem110Statement` |
| Theorem 1.13, L^∞ convergence, finite tilings | `linftyConvergence_finiteTilings` | `Theorem113Statement` |
| Theorem 1.14, L^∞ convergence, infinite tilings | `linftyConvergence_infiniteTilings` | `Theorem114Statement` |

The revised forms of the main theorems are derived from these: Theorems 1.11, 1.13 and 1.14 from the sealed theorems,
and Theorems 1.8 and 1.9 from the proof of Theorem 7.1. The sealed theorems for 1.8 and 1.9 use a weaker metric on paths
and stop the walk at a different time; the revised paper uses the uniform metric on continuous paths with a finite limit
at ∞, and `theorem_1_8` and `theorem_1_9` state that form.

## How the statements relate to the paper

Statements follow the printed text of the revised paper. Where the text is false or ill-posed, the smallest correct
version is formalized. The statements that needed a decision:

| Entry | Printed | In Lean | Effect |
| --- | --- | --- | --- |
| Remark 8.2 | Whitney decompositions exist for arbitrary open sets of ℝ^d | an open Ω ⊆ ℝ^d has one if and only if Ω ≠ ℝ^d | **Correction**; §8.1 uses only bounded Ω |
| Definition 1.3 | the decay condition and full quasi-support for Brownian 1-capacity | as printed, with capacity, quasi-open sets and quasi-support built in Lean; equivalent to the form used in the proofs (`definition_1_3_iff_isAdmissible`) | **Literal** |
| "the PCAF corresponding to µ" | the PCAF | every A with `IsRevuzPCAF D µ A` (unique up to indistinguishability, `remark_1_4`); its full support is derived | **Stronger** |
| Lemma 9.8 | any closed polytope P ⊆ U | convex polytopes (the paper's tiles) | **Reading**; non-convex polytopes are not covered |
| Proposition 3.10 | the walk on 𝒢, with 𝒢 not assumed connected | the hypothesis "𝒢 connected", and the same bound without it for the walk on the reference graph | **Correction** of an ill-posed statement |
| Theorems 1.13, 1.14 | u_C ∈ C^{1,1−δ}(D) | the local class C^{1,1−δ}_loc(D); the global forms are `theorem_1_13_uniform`, `theorem_1_14_uniform` | **Stronger** |

Further readings are recorded in the doc comments of the entries. "For all sufficiently large n, let u^n_D solve …",
"the walk" and "the PCAF" are read as existence for large n and the conclusion for every solution, walk family,
continuous version and PCAF. Probabilities of events that need not be measurable are outer measures.

## How the statements were checked

- **Statement audits.** Three independent audits against the revised PDF (§§1–2, §§3–6 and §§7–9) found no serious or
  blocking issue; their minor findings were fixed.
- **Sealed theorems of the draft.** Frozen statements approved after an independent statement audit, sealed with
  `by exact` their providers, standard axioms, and a kernel replay of each anchor module.
- **Kernel replay.** In the development workspace, `lake env leanchecker --fresh ParameterizedWalkGMC` re-checked every
  declaration of all 108 entries and everything they depend on, in a fresh environment: exit 0 on 8 December 2026
  (18 min 49 s). The root `ParameterizedWalkGMC` imports `ParameterizedWalk`, which imports every entry module.
- **Public certificate.** [`Check.lean`](Check.lean) checks that the five sealed theorems and all 108 entries contain no
  `sorry`, prints their axioms, and audits every declaration of the included project modules. `scripts/verify.py`
  compiles it after the fresh build of all modules.

The library `ParameterizedWalk` has 402 Lean files (about 100,000 lines) and `ParameterizedWalkGMC` 11 (about 2,500).
The full library also imports the remaining modules of the `BouRabeeGwynne` and `ReflectedWalk` libraries, which this
release adds.

## Reproduce

```sh
lake exe cache get
lake build ParameterizedWalk ParameterizedWalkGMC
lake env lean results/parameterized-walk/Check.lean
lake env leanchecker --fresh ParameterizedWalkGMC
```
