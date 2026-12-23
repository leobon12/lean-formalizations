# Existence and uniqueness of LQG metrics at nonpositive charge, in dimension d ≥ 3

A Lean formalization of **Theorems A and B** of *Existence and uniqueness of LQG metrics at nonpositive charge* (PDF of
23 December 2026, 128 pages; SHA-256 `54186f83b15f5b478911ae2f0ce29e89c2629bbdd2c3981e3fadbf556f2e6b7a`;
AI-generated and unrefereed), developed under Leonardo Bonanno's direction with AI assistance.
[Paper](https://leobon12.github.io/papers/metric-existence-uniqueness-nonpositive-charge.pdf)

Both theorems are proved **in full**, for every dimension d ≥ 3, every ξ > 0, every smooth white-noise kernel, and every
pinning by a smooth compactly supported probability density or by the unit sphere, with **no other assumptions**: they depend
only on `propext`, `Classical.choice` and `Quot.sound`. Nothing which the paper cites is assumed. Together with the
[positive-Q release](../positive-q-metric/) this covers every sign of the charge in dimension d ≥ 3.

[Theorem A](../../NonposCharge/Proofs/S15ThA.lean#L302-L351) ·
[Theorem B](../../NonposCharge/Proofs/S16ThB.lean#L85-L105) ·
[Theorem 1.10](../../NonposCharge/Proofs/S16Mai.lean#L74-L87) (the version for the sharp cutoffs, from which Theorem A is derived) ·
[Strong assignment (Definition 1.1)](../../NonposCharge/Defs/Axioms.lean#L102) ·
[Numbered results](RESULTS.md) · [Focused certificate](Check.lean)

## The theorems

Fix d ≥ 3 and ξ > 0. Let h be the whole-space Gaussian field of ℝ^d with covariance log 1/|x − y|, pinned by (h, ϱ) = 0 for a
smooth compactly supported probability density ϱ, or by its average on the unit sphere. Let h_ε be its sharp white-noise cutoff
at scale ε and D_h^ε the path metric with length element e^(ξ h_ε)|dz|. For 0 < ρ < 1/(100√d) let T(D) be the D-distance
between the cube of radius ρ and the boundary of the cube of radius 2ρ, a_ε the lower median of T(D_h^ε), and

  q = ξ⁻¹ (1 + limsup_(ε→0) log a_ε / log(1/ε))  ((1.2)),

the *set-to-set charge*. A *strong assignment* with parameters (ξ, q) (Definition 1.1) is a Borel map from distributions to
lower semicontinuous metrics with values in [0, ∞] which is a length metric (A1), is local (A2), satisfies Weyl scaling
simultaneously for all continuous f (A3) and similarity covariance with charge q (A4), and gives disjoint balls finite
distance (A5s), for every admissible input h + (random continuous function).

**Theorem A.**
1. The limsup is a limit. It does not depend on the kernel, and it is the same for the distance between any two fixed disjoint
   compact sets with nonempty interiors.
2. If q ≤ 0, there is a strong assignment D with Med T(D_h) = 1. It is unique up to almost sure equality on admissible inputs,
   and the same for all kernels.
3. Every other strong assignment with these parameters is a deterministic multiple of D, on one almost sure event for all pairs
   of points and all continuous perturbations f.
4. a_ε⁻¹ D_h^ε → D_h in probability in the epigraph topology, on the given probability space. The crossings of all cubical
   annuli about zero and the distances between disjoint closed balls or cubes converge too, with the same denominator. The
   limiting crossings are positive and finite, have no atoms, and have unique quantiles.
5. a_ε = ε^(1−ξq+o(1)), and a_(λε)/a_ε → λ^(1−ξq) for every λ > 0.

**Theorem B.** Let q ≤ 0 and let D be this assignment. A point is *singular* if it has infinite distance to every other point.
1. Almost surely, the nonsingular points form one separable, Euclidean-dense component. Each fixed point lies outside it.
2. For q = 0 the component is complete, any two of its points are joined by a geodesic, and bounded sets are Euclidean-bounded.
3. For q < 0 there is a curve of finite length which escapes to Euclidean infinity, and the component is incomplete.
4. Any two fixed disjoint nondegenerate continua in any connected open set have finite internal distance almost surely, **if and
   only if** q > −√2. For q ≤ −√2 the distance between any two disjoint segments is infinite almost surely.
5. For q < 0 every deterministic set of σ-finite (q²/2)-dimensional Hausdorff measure consists almost surely of singular points.

The Lean statements (in `namespace NonposCharge.Proofs`, with `variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type u}
[MeasurableSpace Ω] {P : Measure Ω}`):

```lean
theorem TheoremA (hd : 3 ≤ d) (S : Setup K P) (pin : Pinning d) {ρ ξ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / (100 * √d)) (hξ : 0 < ξ) :
    -- the limsup in (1.2) is a limit
    Tendsto (fun ε : ℝ => Real.log (S.aeps pin ρ ξ ε) / Real.log (1 / ε)) (𝓝[>] 0) (𝓝 (ξ * S.charge pin ρ ξ - 1)) ∧
    -- unchanged by the choice of `K`
    (∀ (K' : NoiseKernel d) {Ω' : Type u} [MeasurableSpace Ω'] {P' : Measure Ω'} (S' : Setup K' P'),
      S'.charge pin ρ ξ = S.charge pin ρ ξ) ∧
    -- unchanged if the crossing is replaced by the distance between fixed disjoint solid targets
    (∀ A B : Set (Space d), IsSolid A → IsSolid B → Disjoint A B →
      Tendsto (fun ε : ℝ => Real.log (S.medDist pin ξ ε A B) / Real.log (1 / ε)) (𝓝[>] 0) (𝓝 (ξ * S.charge pin ρ ξ - 1))) ∧
    -- suppose `q ≤ 0`
    (S.charge pin ρ ξ ≤ 0 →
      -- there is a normalized strong assignment
      ∃ D : Distribution d → LSCMetric (Space d), S.IsNormalizedAssignment pin ρ ξ D ∧
        -- it is the same for all kernels and probability spaces
        (∀ (K' : NoiseKernel d) {Ω' : Type u} [MeasurableSpace Ω'] {P' : Measure Ω'} (S' : Setup K' P'),
          S'.IsNormalizedAssignment pin ρ ξ D) ∧
        -- unique up to almost sure equality on admissible inputs
        (∀ E : Distribution d → LSCMetric (Space d), S.IsNormalizedAssignment pin ρ ξ E →
          ∀ {Ω₁ : Type} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁] (η : Ω₁ → Distribution d),
            IsLGFPlusCont η P₁ → ∀ᵐ ω ∂P₁, E (η ω) = D (η ω)) ∧
        -- every other strong assignment is a deterministic multiple, simultaneously for all `f`
        (∀ E : Distribution d → LSCMetric (Space d), IsStrongExpMetric ξ (S.charge pin ρ ξ) E →
          ∃ c : ℝ, 0 < c ∧ ∀ {Ω₁ : Type} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁] (η : Ω₁ → Distribution d),
            IsLGFPlusCont η P₁ → ∀ᵐ ω ∂P₁, ∀ (f : C(Space d, ℝ)) (x y : Space d),
              E (addFun (η ω) f) (x, y) = ENNReal.ofReal c * D (addFun (η ω) f) (x, y)) ∧
        -- `𝔞_ε^{-1} D_h^ε → D_h` in probability
        TendstoInProb P (fun ε : ℝ => S.scaledE pin ρ ξ ε) (𝓝[>] 0) (fun ω => (D (S.hp pin ω)).toEpigraph) ∧
        -- `𝔞_ε^{-1} T(D_h^ε) → T(D_h)` in probability
        TendstoInProb P (fun (ε : ℝ) ω => ENNReal.ofReal (S.aeps pin ρ ξ ε)⁻¹ * crossT (S.distE pin ξ ε ω) ρ (2 * ρ)) (𝓝[>] 0)
          (fun ω => crossT (D (S.hp pin ω)) ρ (2 * ρ)) ∧
        -- the same for every fixed concentric cubical annulus, with the same denominator
        (∀ a b : ℝ, 0 < a → a < b →
          TendstoInProb P (fun (ε : ℝ) ω => ENNReal.ofReal (S.aeps pin ρ ξ ε)⁻¹ * crossT (S.distE pin ξ ε ω) a b) (𝓝[>] 0)
            (fun ω => crossT (D (S.hp pin ω)) a b)) ∧
        -- the limiting crossing is positive and finite with atomless law and unique median (and other quantiles)
        (∀ a b : ℝ, 0 < a → a < b →
          Measurable (fun ω => crossT (D (S.hp pin ω)) a b) ∧
          (∀ᵐ ω ∂P, 0 < crossT (D (S.hp pin ω)) a b ∧ crossT (D (S.hp pin ω)) a b < ∞) ∧
          (∀ s : ℝ≥0∞, P {ω | crossT (D (S.hp pin ω)) a b = s} = 0) ∧
          ∀ τ : ℝ≥0∞, 0 < τ → τ < 1 → ∃! m : ℝ≥0∞, IsQuantileOf P (fun ω => crossT (D (S.hp pin ω)) a b) τ m) ∧
        -- fixed disjoint closed balls or cubes
        (∀ A B : Set (Space d), IsBallOrCube A → IsBallOrCube B → Disjoint A B →
          TendstoInProb P (fun (ε : ℝ) ω => ENNReal.ofReal (S.aeps pin ρ ξ ε)⁻¹ * setDist (S.distE pin ξ ε ω) A B) (𝓝[>] 0)
            (fun ω => setDist (D (S.hp pin ω)) A B)) ∧
        -- `𝔞_ε = ε^{1-ξq+o(1)}`
        (∃ o : ℝ → ℝ, Tendsto o (𝓝[>] 0) (𝓝 0) ∧
          ∀ ε ∈ Ioo (0 : ℝ) 1, S.aeps pin ρ ξ ε = ε ^ (1 - ξ * S.charge pin ρ ξ + o ε)) ∧
        -- `𝔞_{λε} / 𝔞_ε → λ^{1-ξq}`
        ∀ l : ℝ, 0 < l →
          Tendsto (fun ε : ℝ => S.aeps pin ρ ξ (l * ε) / S.aeps pin ρ ξ ε) (𝓝[>] 0) (𝓝 (l ^ (1 - ξ * S.charge pin ρ ξ))))
```

```lean
theorem TheoremB (hd : 3 ≤ d) (S : Setup K P) (pin : Pinning d) {ρ ξ : ℝ} (hρ : 0 < ρ) (_hρ' : ρ < 1 / (100 * √d)) (hξ : 0 < ξ)
    (hq : S.charge pin ρ ξ ≤ 0) {D : Distribution d → LSCMetric (Space d)} (hD : S.IsNormalizedAssignment pin ρ ξ D) :
    -- the nonsingular points form one separable, Euclidean-dense component
    (∀ᵐ ω ∂P, OneSeparableDenseComponent (D (S.hp pin ω)).toExtMetric) ∧
    -- each fixed deterministic point lies outside it
    (∀ x : Space d, ∀ᵐ ω ∂P, x ∉ nonsing (D (S.hp pin ω)).toExtMetric) ∧
    -- (i)
    (S.charge pin ρ ξ = 0 → ∀ᵐ ω ∂P, ComponentComplete (D (S.hp pin ω)).toExtMetric ∧
      FinitePairsGeodesic (D (S.hp pin ω)).toExtMetric ∧ BoundedSetsBounded (D (S.hp pin ω)).toExtMetric) ∧
    -- (ii)
    (S.charge pin ρ ξ < 0 → ∀ᵐ ω ∂P, HasEscapingCurve (D (S.hp pin ω)).toExtMetric ∧
      ¬ ComponentComplete (D (S.hp pin ω)).toExtMetric) ∧
    -- condition (1.5) holds precisely when `q > -√2`, for every admissible input
    (∀ {Ω₁ : Type u} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁] (η : Ω₁ → Distribution d), IsLGFPlusCont η P₁ →
      (ContinuaFinite P₁ (fun ω => (D (η ω)).toExtMetric) ↔ -√2 < S.charge pin ρ ξ)) ∧
    -- and for `q ≤ -√2` it fails almost surely for all disjoint segments
    (S.charge pin ρ ξ ≤ -√2 → ∀ (U : Set (Space d)) (x y x' y' : Space d), Disjoint (segment ℝ x y) (segment ℝ x' y') →
      ∀ᵐ ω ∂P, distIn (D (S.hp pin ω)).toExtMetric U (segment ℝ x y) (segment ℝ x' y') = ∞) ∧
    -- polarity
    (S.charge pin ρ ξ < 0 → ∀ E : Set (Space d), SigmaFiniteHausdorff (S.charge pin ρ ξ ^ 2 / 2) E →
      ∀ᵐ ω ∂P, ∀ x ∈ E, IsSingular (D (S.hp pin ω)).toExtMetric x)
```

### How to read them

| Paper | Lean | File |
|---|---|---|
| kernel K; white noise W, the fields H_t and X_0 of (2.1) | `NoiseKernel d`; `S : Setup K P` | [`Defs/Field.lean`](../../NonposCharge/Defs/Field.lean#L41) |
| pinning density ϱ, or the unit sphere | `pin : Pinning d` | [`Defs/ABField.lean`](../../NonposCharge/Defs/ABField.lean#L33) |
| h; h_ε | `S.hp pin`; `S.hcut pin ε` | [`Defs/ABField.lean`](../../NonposCharge/Defs/ABField.lean#L73) |
| D_h^ε; a_ε; q of (1.2) | `S.distE pin ξ ε`; `S.aeps pin ρ ξ ε`; `S.charge pin ρ ξ` | [`Defs/ABPath.lean`](../../NonposCharge/Defs/ABPath.lean#L37) |
| T(D) | `crossT D ρ (2 * ρ)` | [`Defs/ABPath.lean`](../../NonposCharge/Defs/ABPath.lean#L85) |
| admissible input | `IsLGFPlusCont η P` | [`HigherDimLQGMetric/Frozen/IsLGFPlusCont.lean`](../../HigherDimLQGMetric/Frozen/IsLGFPlusCont.lean) |
| strong assignment; normalized by Med T(D_h) = 1 | `IsStrongExpMetric ξ q D`; `S.IsNormalizedAssignment pin ρ ξ D` | [`Defs/Axioms.lean`](../../NonposCharge/Defs/Axioms.lean#L102), [`Defs/ABAssign.lean`](../../NonposCharge/Defs/ABAssign.lean#L38) |
| singular points, their complement, completeness, geodesics, (1.5) | `IsSingular`, `nonsing`, `ComponentComplete`, `FinitePairsGeodesic`, `ContinuaFinite` | [`Defs/ABMetric.lean`](../../NonposCharge/Defs/ABMetric.lean#L34) |

- `S : Setup K P` is a probability space with the white noise and the fields made from it. Such spaces exist for every kernel
  (`Setup.exists_probabilitySpace`), so the theorems are not empty in this respect. `[NeZero d]` follows from d ≥ 3.
- q is defined with the limsup, as in the paper, and that it is a limit is a conclusion.
- "Jointly with h": the limits are functions of h on the same probability space, so convergence in probability of the pair
  (h, a_ε⁻¹ D_h^ε) is the same statement.
- "Almost surely" is `∀ᵐ`: the exceptional outcomes lie in a measurable null set. No measurability of the event is claimed.
- The clauses of Theorem B on the pinned metric (completeness, bounded sets, escape) are stated for the pinned field only, as in
  the paper; they are false for some other admissible inputs. The clause on continua is stated for every admissible input.
- Definition 1.1 and the uniqueness clauses speak about probability spaces in `Type`; the field may live in any universe.

**What is not included.** The paper does not say for which ξ the charge is nonpositive, and neither does the formalization: q ≤ 0
is the hypothesis of Theorem B and of the second half of Theorem A, and no ξ with q ≤ 0 is exhibited in Lean. The first item of
Theorem A holds for every ξ > 0 and every sign of q. The remark after Theorem B that convolution with a mollifier gives the
same charge belongs to neither theorem and is not stated here as a theorem.

## The proof

The statements are those of the paper. The proof is **not** a line-by-line formalization of the paper's proof. It follows a written
proof with its own structure and numbering, to which the comments in the Lean files refer ("the text"); [RESULTS.md](RESULTS.md)
lists its 165 numbered items with their Lean names. The arguments of the paper's Sections 4.2, 10, 20 and 21 (independence of
the charge from the kernel, polar sets, crossings and medians, the case q = 0) are used in adapted form. The paper's Sections 3,
5–9, 11 and 13–19 are replaced by other arguments; their text is not checked by this formalization.

| Part | Lean files | Content |
|---|---|---|
| Inputs | `Proofs/S02*` | Cameron–Martin, covariances, scaling, independence and locality of the field; polygonal paths; two ergodic facts |
| Normalizer | `Proofs/S03*` | a_t = (E[T_t⁻¹])⁻¹ for the stationary field: upper and lower ratios, inverse tail of the crossing |
| Vertices sampled from Gaussian multiplicative chaos | `Proofs/S04*`–`S06*` | negative moments of the masses, tilting by two points, chains of good cubes, connections between crossing arms, moments of the distance between sampled points |
| Comparison of the normalizers | `Proofs/S07*`–`S08*` | marked graphs, occupation estimate, hypercontractivity; `normalizers_comparable`: a_t and the mean cost between sampled points are comparable |
| Subsequential limits | `Proofs/S09*`–`S10*` | locally regular extended metrics, certificates which survive limits, local limits, scale families |
| Rigidity | `Proofs/S11*` | `rigidity`: two limits coupled to the same noise are equal up to a constant. Perturbations by profiles near a mark, their uniform cost, and a count of near-extremal paths |
| Convergence | `Proofs/S12*` | all limits agree; convergence in probability; contact property; confinement |
| The metric as a function of h | `Proofs/S13*` | removal of the randomness beyond h; one Borel map for all admissible inputs; existence |
| Uniqueness from the axioms | `Proofs/S14*`, `S16Mai` | two strong assignments form a scale family, so rigidity applies |
| Theorem A | `Proofs/S15*` | charge, change of pinning and normalizer, fixed levels, no atoms, quantiles |
| Theorem B | `Proofs/S16*` | one component, barriers for q = 0, polar sets, continua for q > −√2, the escaping curve for q < 0 |

`Defs/` contains the definitions; `Checks/` contains small theorems which show that the definitions are not empty or trivial, and
some lemmas which the proofs use.

## How the statements were checked

- **Axioms.** [`Check.lean`](Check.lean) runs `assert_no_sorry` and `#print axioms` on Theorems A, B and 1.10. It also walks through every
  declaration of the project modules which they import and fails on any axiom other than the three standard ones. No file of the
  release contains `sorry`, declares an `axiom`, or uses `native_decide`.
- **Statements.** The Lean statements of Theorems A and B and all definitions below them were compared with the paper by two
  independent reviewers (AI agents), sentence by sentence for the wording, and by trying degenerate and extreme cases for the
  truth. They were then fixed by checksum before the proofs began, and the types of the proved theorems were compared with them.
- **Kernel.** In the development workspace, Lean's `leanchecker` replayed all 535 modules of this library in the kernel without an
  error on 23 December 2026. The 532 modules with declarations
  were also replayed after a compile of the exported text, again without an error (the remaining file, the library root,
  contains only imports).
- **Public certificate.** `scripts/verify.py` compiles [`Check.lean`](Check.lean) after the fresh build of all modules.

The library has 533 Lean files (about 87,000 lines): the import closure of the three theorems. It uses the released libraries of
this repository, mainly [`PositiveQMetric`](../positive-q-metric/) (field, percolation, measure theory, topology of
separation) and [`HigherDimLQGMetric`](../higher-dimensional-lqg-metric/) with `HigherDimLFPP`.

## Reproduce

```sh
lake exe cache get
lake build NonposCharge
lake env lean results/nonpositive-charge-metric/Check.lean
```
