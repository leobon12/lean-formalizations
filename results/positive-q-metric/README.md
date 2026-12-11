# Existence and uniqueness of positive-Q log-correlated metrics in dimension d ≥ 3

A Lean formalization of **Theorem 1.2** of *Existence and uniqueness of positive-Q log-correlated metrics in dimension
d ≥ 3* (PDF of 16 November 2026, 113 pages; SHA-256
`a3d47bb3eec92bfcef7b6b65ce8a184b976bc648f963c10a8b7c9cb01485f6f8`; AI-generated and unrefereed), developed under
Leonardo Bonanno's direction with AI assistance.
[Paper](https://leobon12.github.io/papers/supercritical-metric-existence-uniqueness-positive-q.pdf)

The formalization proves Theorem 1.2 **in full** for every dimension d ≥ 3, every ξ > 0 and every fixed mollifier,
under the single hypothesis Q(ξ) > 0 of the paper and with **no other assumptions**: the theorem depends only on
`propext`, `Classical.choice` and `Quot.sound`. Nothing the paper cites is assumed. The Gaussian estimates of §2, the
measure theory of Appendix A, the topology of Appendix B (nonseparation by finite unions of embedded interval subsets in
d ≥ 3) and every other step are proved here, or imported from the fully proved libraries of this repository. The main
imports are the [higher-dimensional exponential metrics](../higher-dimensional-lqg-metric/) release
(`HigherDimLQGMetric`, `HigherDimLFPP`: the field, the LFPP approximations, the lower-semicontinuous metric vocabulary)
and the [LQG metric](../lqg-metric/) and [supercritical uniqueness](../supercritical-lqg-uniqueness/) releases (metric
geometry and median vocabulary).

[Theorem 1.2](../../PositiveQMetric/Frozen/Theorem12.lean#L21-L52) ·
[Upper exponent](../../PositiveQMetric/Frozen/UpperExponent.lean) ·
[Strong assignment (Definition 1.1)](../../PositiveQMetric/Frozen/IsStrongAssignment.lean) ·
[Frozen statements](../../PositiveQMetric/Frozen/) ·
[Provider](../../PositiveQMetric/StatementProvider/Theorem12.lean) ·
[Paper flaws](PAPER-FLAWS.md) · [Focused certificate](Check.lean)

## The theorem

Fix d ≥ 3, ξ > 0 and a mollifier ρ. Let h be the whole-space log-correlated Gaussian field of ℝ^d, normalized by its
average on the unit sphere, let D_h^ε be the LFPP metric of h ∗ ρ_ε with parameter ξ, and let a_ε be the lower median
of the internal distance between 0 and e₁ in B₂(0) ((2.8)). The upper point-distance exponent is

  Q(ξ) = ξ⁻¹ (1 + limsup_{ε→0} log a_ε / log(1/ε))  ((2.9)).

**Theorem 1.2.** Assume Q = Q(ξ) > 0. Then Q is a finite real number and

1. a_ε = ε^{1−ξQ+o(1)}, and a_{rε}/a_ε → r^{1−ξQ} for every r > 0 ((1.8));
2. there is a strong assignment D at (ξ, Q) (Definition 1.1: Borel, length metric, locality, Weyl scaling, set
   infimum, and coordinate change h ↦ h(r· + z) + Q log r), normalized by (1.6): 1 is the unique median of the internal
   distance D_h(0, e₁; B₂(0)), whose law is atomless and lives on (0, ∞);
3. a_ε⁻¹ D_h^ε → D_h in probability, jointly with h, in the lower-semicontinuous (epigraph) topology (1.1)–(1.2) and
   (1.7), and the normalized internal distance converges to D_h(0, e₁; B₂(0));
4. every strong assignment E at (ξ, Q) equals c·D for a deterministic c > 0, on one almost sure event simultaneously for
   every continuous Weyl perturbation h + f ((1.9)), and c = 1 if E is also normalized;
5. almost surely, D_h has a single nonempty complete finite-distance component in which every two points are joined
   by a D_h-geodesic, D_h-bounded sets are Euclidean-bounded, and for every connected open U and x, y ∈ U, the internal
   distance D_h(x, y; U) is finite almost surely.

The statement, copied from [`PositiveQMetric/Frozen/Theorem12.lean`](../../PositiveQMetric/Frozen/Theorem12.lean#L21-L52)
(inside `namespace PositiveQMetric.STMTREC`, with `open Set Filter Topology MeasureTheory` and `open scoped ENNReal`):

```lean
theorem theorem12 (p : Assembly.Parameters) (hQ : 0 < upperExponent p) :
    ∃ q : Scale, upperExponent p = (q.1 : EReal) ∧
      Tendsto (fun ε : Scale => Real.log (Assembly.a p ε) / Real.log ε.1)
        Assembly.smallScales (𝓝 (1 - p.ξ.1 * q.1)) ∧
      (∀ r : Scale, Tendsto
        (fun ε : Scale => Assembly.a p (Assembly.mulScale r ε) / Assembly.a p ε)
        Assembly.smallScales (𝓝 (r.1 ^ (1 - p.ξ.1 * q.1)))) ∧
      ∃ D : Assembly.Rule p,
        IsStrongAssignment p q D ∧
        Assembly.Normalized D ∧
        Assembly.JointConvergence p D ∧
        Assembly.ReferenceConvergence p D ∧
        (AEMeasurable (Assembly.reference D) (HigherDimLQGMetric.normLGFLaw p.d) ∧
          (∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d,
            0 < Assembly.reference D h ∧ Assembly.reference D h < ∞) ∧
          (∀ t : ℝ≥0∞, HigherDimLQGMetric.normLGFLaw p.d
            {h | Assembly.reference D h = t} = 0) ∧
          ∀ m : ℝ≥0∞, SupercriticalLQGUniqueness.IsMedian
            (HigherDimLQGMetric.normLGFLaw p.d) (Assembly.reference D) m ↔ m = 1) ∧
        (∀ E : Assembly.Rule p, IsStrongAssignment p q E →
          (∃ c : ℝ, 0 < c ∧ Assembly.WeylEquivalent E D c) ∧
          (Assembly.Normalized E → Assembly.WeylEquivalent E D 1)) ∧
        ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (h : Ω → Distribution p.d), HigherDimLQGMetric.IsNormalizedLGF h P →
          (∀ᵐ ω ∂P, Assembly.OneCompleteGeodesicComponent (D (h ω)) ∧
            Assembly.BoundedSetsEuclideanBounded (D (h ω))) ∧
          ∀ (U : TopologicalSpace.Opens (Space p.d)),
            IsConnected (U : Set (Space p.d)) →
            ∀ (x y : Space p.d), x ∈ U → y ∈ U →
              ∀ᵐ ω ∂P, Assembly.internal (D (h ω)) U x y < ∞ :=
```

The vocabulary is in [`Assembly/Vocab.lean`](../../PositiveQMetric/Assembly/Vocab.lean). Its meaning was pinned by
hash during the development, together with the field, metric and topology files it uses (59 pinned files in total), so
that no proof step could change what the statement says. `Assembly.Parameters` carries d ≥ 3, ξ > 0 and the mollifier;
`Assembly.a p ε` is the real lower median (2.8); `Assembly.Rule p` is a map from distributions to lower-semicontinuous
extended metrics on ℝ^d; `Assembly.reference D h` is the internal distance D_h(0, e₁; B₂(0)) of (1.6);
`Assembly.internal` is the internal distance of an open set, computed from path lengths. The companion frozen theorem
[`upperExponent_finite`](../../PositiveQMetric/Frozen/UpperExponentFinite.lean) (the upper exponent is one finite real
number, for every parameter, with no hypothesis) is also proved.

**Statement conventions** (all approved by two independent statement audits, AUD-S1 and AUD-S2):

- Q is defined as an `EReal`-valued upper limit, so no conversion of a possibly infinite exponent is hidden; its
  finiteness is a conclusion.
- (1.6) is stated with medians: 1 is *the unique* median of the reference variable, whose law is atomless and lives on
  (0, ∞). "Normalized uniquely" therefore means up to almost sure equality on admissible inputs, not as Borel rules on
  every distribution.
- (1.7) is convergence in probability in the metrizable epigraph topology, stated by the almost-sure-subsequence
  criterion; "jointly with h" holds automatically because the field coordinate is the same h at every ε.
- (1.9) is one almost sure event for all continuous perturbations f at once; in Definition 1.1 the continuous
  perturbation may be random and depend on the field.
- Weighted lengths w·D in Definition 1.1(iii) are defined for D-continuous curves by lower sums, which is well defined
  without assuming that w∘P is continuous (see the paper-flaws list, Definition 1.1).

**Not covered.** Nothing in Theorem 1.2 is omitted.

## What the formalization found

No statement of the paper was found false. Every refutation proved in Lean during the project hit a formal
restatement (usually one that quantified over every point, pair, level or radius where the paper quantifies over the
objects its proof selects), not the paper. [PAPER-FLAWS.md](PAPER-FLAWS.md) lists every GAP (a step the paper's text
does not justify; 12 items) and every IMPRECISE item (a statement or step that needs a missing hypothesis, a stated
order of choices or a precise reading; 145 items) that the workers recorded, with the paper's line numbers and the name
of the Lean repair. The most substantial items are:

- **Lemma 13.14's all-point step** (span envelopes "at every point" from a union bound over finest-grid chains): the
  comparison of the chain centre's unit with the units at the other points of a cell is not argued, and for d ≥ 4 the
  paper's decoupling tool (Lemma 2.3) does not give it. Repaired in every dimension by Gaussian concentration
  (Borell–TIS with cross-scale covariance decay).
- **The per-label occupation bound** used by Definition 13.20 and Lemma 13.28 is never stated at the label's scale with
  a deterministic constant; Lemma 13.13 is almost sure with a random constant. Proved here at one label scale.
- **Lemma 13.28's construction**: the count of contact representatives (Lemma 13.23), the general restoration route
  (Proposition 13.19's construction, under the buffer convention the walls need), the annular template, and the
  uniformity of the construction across levels and centres each needed an argument the text does not give.
- **Units**: Theorem 11.1 is proved in stationary units and used from §12 on with the pinned median a_ε; the bounded
  comparison is never stated. Proved here.

## The proof

The proof follows the paper's order. The sealed provider
[`StatementProvider.theorem12`](../../PositiveQMetric/StatementProvider/Theorem12.lean) proves the frozen statement
verbatim as

```lean
PositiveQMetric.sv01_21_frozen_theorem12_open18 p hQ
  ⟨PositiveQMetric.o1persCoreClk_holds p,
    PositiveQMetric.o1witMenu_holds_trial p (PositiveQMetric.o1witTrialB_holds p)⟩
```

and the frozen anchor's body is `by exact` this provider. The proof has four layers.

**1. The conditional assembly.** [`theorem12_of_interfaces`](../../PositiveQMetric/Assembly/Theorem12OfInterfaces.lean)
derives the frozen conclusion (as `Theorem12Statement`) from sixteen interface statements, I01–I16
([`Assembly/Interfaces.lean`](../../PositiveQMetric/Assembly/Interfaces.lean)), each the Lean form of a block of the
paper: I01 the exponent's elementary facts ((2.8)–(2.9)); I02 Proposition 6.2 with Lemma 2.6; I03 Proposition 4.4;
I04 Lemma 4.5; I05 Theorem 10.3; I06 Theorem 11.1; I07 Propositions 8.2 and 11.2; I08 §§12.1–12.2 (Proposition 12.3);
I09 Proposition 13.10; I10 Propositions 12.11, 12.16, 12.18 and the Borel extension in Theorem 13.35; I11 Proposition 13.31 (canonical part); I12 Proposition 13.33;
I13 Lemma 13.34; I14 Theorem 13.35; I15 Theorem 13.46; I16 Lemma 12.2, Proposition 12.7 and Corollary 12.12. The
producers of the interfaces are in [`Interfaces/`](../../PositiveQMetric/Interfaces/).

**2. The recounts.** As interfaces were proved, the remaining hypotheses were collected into a single structure,
recounted after each step (`S01/OpenInputs*.lean`). From recount 8 on, every interface was proved except four
analytic *fields*:

| Field | Paper | Lean | Status |
|---|---|---|---|
| 1. `convBernstein` | (9.8) for the convolution objective | `S10yConvBernsteinInputs` | dropped: not needed, since `s09_uniformEstimates_holds` proves `UniformEstimates p` directly (§§9–11) |
| 2. `prelimitCoreMoments` | (13.1), prelimit half, in clipped annuli (§8, §12) | `T131MPrelimitCoreMoments` | proved from Q > 0: `s01_prelimitCoreMomentsQ_of_Q_margin0` |
| 3. `transferCount` | the transfer count of Theorem 13.46 (§§13.9–13.12) | `Asm6TransferCountField` | proved from Q > 0: `s20mod_field3_holds` |
| 4. `pairPredecessors` | the predecessors of Proposition 13.31 (§13.7, two-sided rigidity) | `ASM5PairPredecessorField` | proved from Q > 0 through the C7 design below: `o16c7e_field_clk` |

The last recount, recount 18 ([`S01/OpenInputs18.lean`](../../PositiveQMetric/S01/OpenInputs18.lean)), has two
inputs, both proved with no hypothesis. `sv01_21_frozen_theorem12_open18` gives the frozen conclusion verbatim from
`0 < upperExponent p` and `Theorem12OpenInputs18 p`. Field 4 follows from Lemma 13.28's certificate input at box
records whose clock ceiling is at most H (`o16c7e_field_clk`, [`S18/C7Clk.lean`](../../PositiveQMetric/S18/C7Clk.lean);
this is Lemma 13.21's setting, and the proof only needs H large), and that input follows from the two inputs of the
recount (`o1final_holds_clk_D`, [`S18/O1FinalClkDens.lean`](../../PositiveQMetric/S18/O1FinalClkDens.lean)):

- the construction's insertion room at such records, `O1PersCoreInputClk`, proved by `o1persCoreClk_holds`
  ([`S18/O1CoreIClk.lean`](../../PositiveQMetric/S18/O1CoreIClk.lean));
- Lemma 13.30's witnesses in unit finite-menu form for every shift, proved by `o1witMenu_holds_trial`
  ([`S18/O1WitMenuAmp.lean`](../../PositiveQMetric/S18/O1WitMenuAmp.lean)) from Lemma 13.30 at a single trial,
  `o1witTrialB_holds` ([`S18/O1WitTrialB.lean`](../../PositiveQMetric/S18/O1WitTrialB.lean)).

**3. Field 4: the C7 design.** Proposition 13.31 compares two canonical rules: if their optimal constants differed,
finitely many signed profiles (Lemma 13.28) inserted at well-separated labels along a geodesic would give, with
probability bounded below, more discount than the Gaussian change of measure (Cameron–Martin) allows. The Lean form
(`T18F4ObligationsC7b`, [`S18/C7Rev3.lean`](../../PositiveQMetric/S18/C7Rev3.lean), with revision 4 in
[`S18/C7Rev4.lean`](../../PositiveQMetric/S18/C7Rev4.lean)) reaches `ASM5PairPredecessorField` through
`s18_asm5PairPredecessorField_of_obligationsC7b`. Its design, after four revisions each checked by two independent
audits, follows one rule taken from the paper: every quantifier ranges over the objects the proof selects — the actual
contacts of the selected geodesic, the designated pair of collector contacts (Proposition 13.19(1)), a density of
levels, a chain centred at a fixed finest-grid point — never over every point, pair or level, because singular points
are dense when Q < √(2d). The main pieces: the arm environment of Definition 13.20, carried per label inside the
working predicate; the per-label occupation bound (Lemma 13.13 at the label's scale); Lemma 13.14's span envelope read
through one finest-grid centre per label ("per-centre route"); the heavy bin and colouring of (13.26); the escape shell
that keeps discounted outputs from moving between label windows; and the ledger and the Gaussian count of the proof of
Proposition 13.31.

**4. Lemma 13.28: the construction and its uniformity.** Lemma 13.28 provides, for a relatively compact family of
canonical pairs, one finite family of signed profiles satisfying Proposition 13.19's contract with uniform constants.
In Lean it is split as the paper's proof is:

- *the construction at one realization*, in three pieces: (i) the frame, with Lemma 13.30's witnesses; (ii) the ports,
  i.e. the contact representatives of Lemma 13.23 with their deterministic count; (iii) the certificate of Proposition
  13.19 on the frame enriched with its tree structure (`o1asm3T_holds`, from the configuration-form core `o1asm3T_core`
  and `s16_exists_signed_frameT`);
- *the uniformity across levels and centres*, by the paper's compactness route (Proposition 13.11, text 3335–3341):
  placement of a certificate by an affine map (`o1cfg_placementInput`), the configuration-form construction for any
  comparable pair with a prescribed success set, closure of the diagonal limits (`o1lim_closure`), a coupling that keeps
  the success bits of the annuli (`o1cfg_coupling`, with the null-measurability `o1annmeas_holds`), and persistence of
  the certificate in the limit, which needs finite rational anchors, strict room in the insertion routes and the
  original pair's comparison constants (`o1persCoreClk_holds`);
- *Lemma 13.30's witnesses*, amplified over rational trial placements, with the finite menu fixed for each shift (the
  paper fixes the shift first, 4142–4143): `o1witMenu_holds_trial` from `o1witTrialB_holds`.

## How the statement was checked

- **Axioms.** [`Check.lean`](Check.lean) runs `assert_no_sorry` and `#print axioms` on
  `PositiveQMetric.STMTREC.theorem12` and `PositiveQMetric.STMTREC.upperExponent_finite`. Each report lists only
  `propext`, `Classical.choice` and `Quot.sound`. It also walks every declaration of the included project modules and
  fails on any other axiom. No file of the released library contains `sorry`, declares an `axiom`, or uses
  `native_decide` or `maxHeartbeats 0`.
- **Frozen statements.** The four frozen anchors (two definitions, two theorems) were audited independently against
  the paper by two statement audits and frozen on 10 December 2026. A guard checked, at every step, that no anchor and no
  pinned vocabulary file changed by a single byte. Each theorem anchor's body is `by exact` its provider in
  [`StatementProvider/`](../../PositiveQMetric/StatementProvider/), which restates it verbatim.
- **Two-key seals.** Key 1: only the proof body changed, the statement hash is unchanged, standard axioms. Key 2: an
  independent audit of the proof route and of the seal's mechanics. `upperExponent_finite` was sealed on 10 December
  2026 and `theorem12` on 11 December 2026, both with two keys.
- **Kernel replay.** In the development workspace, `lake env leanchecker --fresh
  PositiveQMetric.Frozen.UpperExponentFinite` re-checked the first sealed theorem and its import closure, Mathlib
  included, in a fresh environment: exit 0 on 10 December 2026 (26 minutes). For Theorem 1.2,
  `lake env leanchecker --fresh PositiveQMetric.Frozen.Theorem12`: exit 0 on 11 December 2026 (34 minutes).
- **Public certificate.** `scripts/verify.py` compiles [`Check.lean`](Check.lean) after the fresh build of all modules.

The released library has 2,095 Lean files (about 570,000 lines): exactly the import closure of the four frozen modules,
imported by the root [`PositiveQMetric.lean`](../../PositiveQMetric.lean). The development's superseded routes, which
the final theorem does not use, are not included.

## Paper sections and Lean folders

The `S01`–`S21` folders follow the 21 survey units of the paper (`SV-01`–`SV-21`), not the section numbers. Line
numbers are those of the text extraction of the pinned PDF.

| Paper | Text lines | Lean |
|---|---|---|
| §1 (statement, conventions), (2.7)–(2.9) | 88–388 | `Frozen/`, `Assembly/`, `Metric/`, `Field/`, `S01/` (also the recounts `S01/OpenInputs*.lean`) |
| §§2.1–2.4 (Gaussian estimates, Lemmas 2.1–2.9) | 389–661 | `Prelim/` (E-21–E-24), `Field/`, `Lit/` (Gaussian concentration, Cameron–Martin counting) |
| §3 (multiscale point connection) | 662–853 | `S03/` |
| §4 (crossing exponent, point moments) | 854–1180 | `S04/` |
| §5 (lower crossing bounds, averaged barriers) | 1181–1351 | `S05/` |
| §6 (marked-network functional) | 1352–1497 | `S06/` |
| §7 (envelopes and records) | 1498–1646 | `S07/` |
| §8 (common core for crossing arms; faces of cubes) | 1647–1756 | `S08/` |
| §9 (concentration of the functional) | 1757–1969 | `S09/` |
| §§10–11 (point-to-crossing comparison; Theorem 11.1, Proposition 11.2) | 1970–2153 | `S10/`, `S11/` (§11's output also in `Interfaces/I06*`) |
| §§12.1–12.4 (simultaneous annuli, construction, compact paths, connectors) | 2154–2408 | `S11/` |
| §§12.5–12.8 (intrinsic metrics, ports, continuous weights, conditional products) | 2409–2730 | `S12/` |
| §13 introduction, §13.1 | 2731–2856 | `S13/` |
| §13.2 (prefix comparison, Corollary 13.9) | 2857–3240 | `S14/` |
| §§13.3–13.4 (Propositions 13.10–13.11, Lemmas 13.12–13.14) | 3241–3480 | `S15/` |
| §§13.5–13.6 (protected star, Proposition 13.19) | 3481–3686 | `S16/` |
| §13.7 to Lemma 13.26 (arms, certificates, working events) | 3687–4053 | `S17/` |
| §13.7, Lemma 13.27 to Proposition 13.31 (Lemma 13.28, two-sided rigidity) | 4055–4512 | `S18/` (field 4, the C7 design, Lemma 13.28's construction) |
| §§13.8–13.9 (exact covariance, Theorem 13.35, thin-shell restoration) | 4514–4697 | `S19/` |
| §§13.10–13.11 (protected trees, germ gates, Proposition 13.42) | 4698–4957 | `S20/` |
| §13.12 (Theorem 13.46 and the final count) | 4958–5157 | `S21/` |
| Appendix A (compactness, conditional laws, measurable choices) | 5158–5506 | `Appendix/A12*`–`A9*` |
| Appendix B (nonseparation by embedded interval subsets, Theorem B.8) | 5507–5927 | `Appendix/B*` |

Cross-cutting folders: `Interfaces/` (the sixteen interface producers), `Bridges/` (transfers between the white-noise
model, the pinned field and the coupled limits), `A112/` (adapters that restate landed results in the forms Theorem
11.1 and §12 consume), `Geometry/` (an example showing that the paper's metric hypotheses alone do not give a single
finite-distance component, so §12's geometry is needed), `StatementProvider/` (the sealed providers).

## Reproduce

```sh
lake exe cache get
lake build PositiveQMetric
lake env lean results/positive-q-metric/Check.lean
lake env leanchecker --fresh PositiveQMetric.Frozen.Theorem12
```
