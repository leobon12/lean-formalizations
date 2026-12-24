# Almost sure convergence of Liouville first passage percolation: all positive couplings, all signs of the charge and all d ≥ 2

A Lean formalization of *Almost sure convergence of Liouville first passage percolation: All positive couplings, all signs of the charge and all d ≥ 2*
(December 2026, 64 pages; SHA-256 `19bf7c38ca77b22278c8440a2d02627d8988049b50162db702d2342a0f133e0f`; AI-generated and unrefereed), developed under Leonardo
Bonanno's direction with AI assistance. [Paper](https://leobon12.github.io/papers/all-charge-almost-sure-lfpp.pdf)

The **Theorem** of page 1 and **Corollary 1.1** are proved **in full**, for every dimension d ≥ 2, every coupling ψ > 0 and every sign of the charge, with **no other assumptions**.
The proofs depend only on `propext`, `Classical.choice` and `Quot.sound`. Nothing which the paper cites is assumed: the construction theorems of its
Section 1.3 are proved here or in earlier releases of this repository. For the heat kernel and for the sharp cutoff the statements ask for versions of the
fields which are jointly continuous in the cutoff and the position. This is the convention of the paper on page 5, and such versions are proved to exist.

The Lean proof takes a different route from the paper in several places. In particular Sections 6 and 7 are not followed. The intermediate statements which
are replaced are not formalized, and nothing is asserted about them; [RESULTS.md](RESULTS.md) lists them.

[Theorem](../../AlmostSureLFPP/Proofs.lean#L37) ·
[The charge](../../AlmostSureLFPP/Proofs.lean#L50) ·
[Corollary 1.1, compact convolution](../../AlmostSureLFPP/Proofs.lean#L87) ·
[Corollary 1.1, heat kernel](../../AlmostSureLFPP/Proofs.lean#L95) ·
[Corollary 1.1, sharp cutoff](../../AlmostSureLFPP/Proofs.lean#L104) ·
[Numbered results](RESULTS.md) · [Focused certificate](Check.lean)

## The theorems

Let h be the whole-space log-correlated Gaussian field on ℝ^d with average zero on the unit sphere, ϱ a nonnegative radial probability density in C_c^∞(ℝ^d),
h_ε = h ∗ ϱ_ε, and D_h^ε(x, y) the infimum of ∫_P e^(ψh_ε(z)) \|dz\| over the paths P from x to y. Write C_a = [−a, a]^d, T(F) = F(C_a, ∂C_(2a)) for 0 < a < 1/(100√d),
a_ε = Med T(D_h^ε) with the lower median, and

  q = ψ⁻¹ (1 + limsup_(ε↓0) log a_ε / log(1/ε)),

the *charge*. It can be positive, zero or negative.

**Theorem.** Fix d ≥ 2, ψ > 0, ϱ and a.
1. The limsup defining q is a limit.
2. There is an LQG metric g ↦ D_g with coupling ψ and charge q such that Med T(D_h) = 1. Any two agree almost surely, at all pairs of points at once.
3. On the original probability space a_ε⁻¹ D_h^ε → D_h almost surely in the lsc topology as ε ↓ 0 through **all positive real** ε. That is, on one event of probability one, for every sequence
   ε_i → 0 and all x, y: (i) if (x_i, y_i) → (x, y), then D_h(x, y) ≤ liminf a_(ε_i)⁻¹ D_h^(ε_i)(x_i, y_i); (ii) for some (x_i, y_i) → (x, y) these numbers converge to D_h(x, y).
   The value +∞ is allowed.

The Lean statements are in the namespace `AlmostSureLFPP.Proofs`, with `variable {d : ℕ}`.

```lean
theorem lfpp_tendsto_ae (hd : 2 ≤ d) {ψ : ℝ} (hψ : 0 < ψ) (ϱ : Mollifier d) {a : ℝ} (ha : 0 < a) (ha' : a < 1 / (100 * √d)) :
    Tendsto (fun ε : Scale => Real.log (aEps ψ ϱ a ε) / Real.log (1 / ε.1)) Assembly.smallScales (𝓝 (ψ * lfppCharge ψ ϱ a - 1)) ∧
    (∃ D : Distribution d → LSCMetric (Space d), IsLQGMetric ψ (lfppCharge ψ ϱ a) D ∧ IsNormalized a D) ∧
    (∀ D D' : Distribution d → LSCMetric (Space d), IsLQGMetric ψ (lfppCharge ψ ϱ a) D → IsNormalized a D → IsLQGMetric ψ (lfppCharge ψ ϱ a) D' → IsNormalized a D' →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P → ∀ᵐ ω ∂P, ∀ x y : Space d, D (h ω) (x, y) = D' (h ω) (x, y)) ∧
    ∀ D : Distribution d → LSCMetric (Space d), IsLQGMetric ψ (lfppCharge ψ ϱ a) D → IsNormalized a D →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P →
        ∀ᵐ ω ∂P, LscConverges (fun ε p => ENNReal.ofReal (aEps ψ ϱ a ε)⁻¹ * lfppDist ψ (mollify ϱ ε (h ω)) p) (D (h ω))
```

**The charge** depends on d and ψ only. For d ≥ 3 it is the set-to-set charge of the libraries on [positive](../positive-q-metric/) and
[nonpositive](../nonpositive-charge-metric/) charge. For d = 2 it is the exponent Q(ψ) of Ding and Gwynne, and it is positive (page 3).

```lean
theorem lfppCharge_eq (hd : 2 ≤ d) {ψ : ℝ} (hψ : 0 < ψ) (ϱ ϱ' : Mollifier d) {a a' : ℝ} (ha : 0 < a) (ha₁ : a < 1 / (100 * √d)) (ha' : 0 < a') (ha₁' : a' < 1 / (100 * √d)) :
    lfppCharge ψ ϱ a = lfppCharge ψ ϱ' a'

theorem lfppCharge_eq_setCharge (hd : 3 ≤ d) {ψ : ℝ} (hψ : 0 < ψ) (ϱ : Mollifier d) {a : ℝ} (ha : 0 < a) (ha' : a < 1 / (100 * √d)) (K : NoiseKernel d) : lfppCharge ψ ϱ a = setCharge K ψ

theorem lfppCharge_plane {ψ : ℝ} (hψ : ψ ∈ Ioi (0 : ℝ)) (ϱ : Mollifier 2) {a : ℝ} (ha : 0 < a) (ha' : a < 1 / (100 * √(2 : ℕ))) :
    SupercriticalLQGUniqueness.IsLFPPExponent ⟨ψ, hψ⟩ (lfppCharge ψ ϱ a) ∧ 0 < lfppCharge ψ ϱ a
```

**Corollary 1.1.** The same holds for other normalizers and other cutoffs. The normalizers N are the crossing T of a shell; the point distance F(0, e₁ | B₂) if q > 0; and, for d = 2,
the left-to-right crossing of the unit square. For each of them m_ε = Med N(D_h^ε), and the limit is the LQG metric with Med N(D_h) = 1. It exists, and it is unique; two LQG metrics of
charge q differ by one deterministic factor.

```lean
theorem isLQGMetric_unique (hd : 2 ≤ d) {ψ : ℝ} (hψ : 0 < ψ) (ϱ : Mollifier d) {a : ℝ} (ha : 0 < a) (ha' : a < 1 / (100 * √d))
    {D D' : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ (lfppCharge ψ ϱ a) D) (hD' : IsLQGMetric ψ (lfppCharge ψ ϱ a) D') :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P →
      ∀ᵐ ω ∂P, ∀ x y : Space d, D' (h ω) (x, y) = ENNReal.ofReal c * D (h ω) (x, y)

theorem exists_normalizedBy (hd : 2 ≤ d) {ψ : ℝ} (hψ : 0 < ψ) (ϱ₀ : Mollifier d) {a₀ : ℝ} (ha₀ : 0 < a₀) (ha₀' : a₀ < 1 / (100 * √d)) {N : InternalDist d → ℝ≥0∞} (hN : IsNormalizer (lfppCharge ψ ϱ₀ a₀) N) :
    ∃ D : Distribution d → LSCMetric (Space d), IsLQGMetric ψ (lfppCharge ψ ϱ₀ a₀) D ∧ IsNormalizedBy N D

theorem normalizedBy_unique (hd : 2 ≤ d) {ψ : ℝ} (hψ : 0 < ψ) (ϱ₀ : Mollifier d) {a₀ : ℝ} (ha₀ : 0 < a₀) (ha₀' : a₀ < 1 / (100 * √d)) {N : InternalDist d → ℝ≥0∞} (hN : IsNormalizer (lfppCharge ψ ϱ₀ a₀) N)
    {D D' : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ (lfppCharge ψ ϱ₀ a₀) D) (hDN : IsNormalizedBy N D) (hD' : IsLQGMetric ψ (lfppCharge ψ ϱ₀ a₀) D') (hDN' : IsNormalizedBy N D')
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d) (hh : IsNormalizedLGF h P) : ∀ᵐ ω ∂P, ∀ x y : Space d, D (h ω) (x, y) = D' (h ω) (x, y)
```

For every fixed λ > 0 one has m_(λε)/m_ε → λ^(1−ψq). Almost surely, simultaneously for all bounded continuous f, the convergence also holds with h + f in place of h and the same
m_ε; the limit is e^(ψf)·D_h. This is proved for:

- the **compact convolution** h ∗ ϱ_ε, for d ≥ 2 and all these normalizers;

```lean
theorem convolution_converges (hd : 2 ≤ d) {ψ : ℝ} (hψ : 0 < ψ) (ϱ : Mollifier d) {a₀ : ℝ} (ha₀ : 0 < a₀) (ha₀' : a₀ < 1 / (100 * √d)) {N : InternalDist d → ℝ≥0∞} (hN : IsNormalizer (lfppCharge ψ ϱ a₀) N) :
    HasScalingRatio ψ (lfppCharge ψ ϱ a₀) (fun ε => medianNormalizer (normLGFLaw d) ψ N (mollify ϱ ε)) ∧
    ∀ D : Distribution d → LSCMetric (Space d), IsLQGMetric ψ (lfppCharge ψ ϱ a₀) D → IsNormalizedBy N D →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P →
        ConvergesAlmostSurely P ψ (fun ε => medianNormalizer (normLGFLaw d) ψ N (mollify ϱ ε)) (fun ε ω => mollify ϱ ε (h ω)) (fun ε ω f => mollify ϱ ε (addFun (h ω) f)) fun ω => D (h ω)
```

- the **heat kernel** h ∗ p_(ε²/2), for d = 2 and all these normalizers;

```lean
theorem heat_converges {ψ : ℝ} (hψ : 0 < ψ) (ϱ₀ : Mollifier 2) {a₀ : ℝ} (ha₀ : 0 < a₀) (ha₀' : a₀ < 1 / (100 * √(2 : ℕ))) {N : InternalDist 2 → ℝ≥0∞} (hN : IsNormalizer (lfppCharge ψ ϱ₀ a₀) N)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution 2) (hh : IsNormalizedLGF h P) (X : Scale → Ω → C(Space 2, ℝ)) (hX : IsHeatConvolution P h X) :
    HasScalingRatio ψ (lfppCharge ψ ϱ₀ a₀) (fun ε => medianNormalizer P ψ N fun ω => X ε ω) ∧
    ∀ D : Distribution 2 → LSCMetric (Space 2), IsLQGMetric ψ (lfppCharge ψ ϱ₀ a₀) D → IsNormalizedBy N D →
      ConvergesAlmostSurely P ψ (fun ε => medianNormalizer P ψ N fun ω => X ε ω) (fun ε ω => X ε ω) (fun ε ω f x => X ε ω x + heatConv ε f x) fun ω => D (h ω)
```

- the **sharp white-noise cutoff**, for d ≥ 3 and q ≤ 0, with the crossing of a shell. Here f is added to the cutoff field.

```lean
theorem sharp_converges [NeZero d] (hd : 3 ≤ d) {ψ : ℝ} (hψ : 0 < ψ) (ϱ₀ : Mollifier d) {a₀ : ℝ} (ha₀ : 0 < a₀) (ha₀' : a₀ < 1 / (100 * √d)) (hq : lfppCharge ψ ϱ₀ a₀ ≤ 0) {a : ℝ} (ha : 0 < a) (ha' : a < 1 / (100 * √d))
    {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setup K P) (hS : HasJointSharpField S) :
    HasScalingRatio ψ (lfppCharge ψ ϱ₀ a₀) (fun ε => medianNormalizer P ψ (shell a) fun ω => S.hcut .sphere ε.1 ω) ∧
    ∀ D : Distribution d → LSCMetric (Space d), IsLQGMetric ψ (lfppCharge ψ ϱ₀ a₀) D → IsNormalized a D →
      ConvergesAlmostSurely P ψ (fun ε => medianNormalizer P ψ (shell a) fun ω => S.hcut .sphere ε.1 ω) (fun ε ω => S.hcut .sphere ε.1 ω) (fun ε ω f x => S.hcut .sphere ε.1 ω x + f x) fun ω => D (S.hp .sphere ω)
```

The versions which the last two theorems ask for exist:

```lean
theorem exists_isHeatConvolution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution 2) (hh : IsNormalizedLGF h P) : ∃ X : Scale → Ω → C(Space 2, ℝ), IsHeatConvolution P h X

theorem exists_hasJointSharpField [NeZero d] (K : NoiseKernel d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) : ∃ S : Setup K P, S.W = W ∧ HasJointSharpField S
```

### How to read them

| Paper | Lean | File |
|---|---|---|
| h, with average zero on the unit sphere; its law | `IsNormalizedLGF h P`; `normLGFLaw d` | [`IsNormalizedLGF.lean`](../../HigherDimLQGMetric/Frozen/IsNormalizedLGF.lean#L26), [`NormLGFLaw.lean`](../../HigherDimLQGMetric/Frozen/NormLGFLaw.lean#L29) |
| ϱ; h ∗ ϱ_ε | `Mollifier d`; `mollify ϱ ε h` | [`Mollifier.lean`](../../PositiveQMetric/Field/Mollifier.lean#L28) |
| D^φ(x, y) for a field φ; D^φ(x, y \| U) | `lfppDist ψ φ (x, y)`; `weightedDistanceIn ψ φ U x y` | [`StatementField.lean`](../../AlmostSureLFPP/StatementField.lean#L43), [`LFPP.lean`](../../PositiveQMetric/Field/LFPP.lean#L29) |
| ε > 0; ε ↓ 0 through all positive reals | `ε : Scale`; `Assembly.smallScales` | [`WhiteNoise.lean`](../../PositiveQMetric/Field/WhiteNoise.lean#L39), [`Vocab.lean`](../../PositiveQMetric/Assembly/Vocab.lean#L51) |
| T(F) = F(C_a, ∂C_(2a)); the lower median | `crossT F a (2 * a)`; `lowerMed P X` | [`ABPath.lean`](../../NonposCharge/Defs/ABPath.lean#L85) |
| a_ε; q | `aEps ψ ϱ a ε`; `lfppCharge ψ ϱ a` | [`StatementField.lean`](../../AlmostSureLFPP/StatementField.lean#L49) |
| lower semicontinuous extended metrics | `LSCMetric (Space d)` | [`LowerSemicontinuous.lean`](../../PositiveQMetric/Metric/LowerSemicontinuous.lean#L21) |
| (i) and (ii): convergence in the lsc topology | `LscConverges F D` | [`StatementField.lean`](../../AlmostSureLFPP/StatementField.lean#L61) |
| LQG metric with coupling ψ and charge q (Section 1.2) | `IsLQGMetric ψ q D` | [`StatementMetric.lean`](../../AlmostSureLFPP/StatementMetric.lean#L66) |
| Med T(D_h) = 1; Med N(D_h) = 1 | `IsNormalized a D`; `IsNormalizedBy N D` | [`StatementMetric.lean`](../../AlmostSureLFPP/StatementMetric.lean#L75), [`StatementCutoffs.lean`](../../AlmostSureLFPP/StatementCutoffs.lean#L64) |
| the normalizers of Corollary 1.1; Med N(D^φ) | `IsNormalizer q N`; `medianNormalizer P ψ N φ` | [`StatementCutoffs.lean`](../../AlmostSureLFPP/StatementCutoffs.lean#L54) |
| e^(ψf)·D | `expWeight ψ f D` | [`StatementMetric.lean`](../../AlmostSureLFPP/StatementMetric.lean#L78) |
| convergence, and convergence for all h + f | `ConvergesAlmostSurely P ψ m φ φf D` | [`StatementCutoffs.lean`](../../AlmostSureLFPP/StatementCutoffs.lean#L87) |
| m_(λε)/m_ε → λ^(1−ψq) for every λ > 0 | `HasScalingRatio ψ q m` | [`StatementCutoffs.lean`](../../AlmostSureLFPP/StatementCutoffs.lean#L94) |
| h ∗ p_(ε²/2) | `IsHeatConvolution P h X` | [`StatementCutoffs.lean`](../../AlmostSureLFPP/StatementCutoffs.lean#L69) |
| white noise, its fields; the sharp cutoff field; h | `Setup K P`; `S.hcut .sphere ε`; `S.hp .sphere` | [`Field.lean`](../../NonposCharge/Defs/Field.lean#L41), [`ABField.lean`](../../NonposCharge/Defs/ABField.lean#L76) |

- **The event.** `∀ᵐ` is "almost surely". The parameters d, ψ, ϱ, a and the normalizer are fixed before the event, as in the paper. The sequences ε_i, the points and the functions f are
  quantified after it, so one event serves all of them.
- **Paths** are piecewise C¹. For continuous fields the infimum over polygonal paths is the same ([`lfppDist_eq_polygonal`](../../AlmostSureLFPP/StatementCheckField.lean#L122)).
- **a_ε is a real number.** The median lies in (0, ∞) ([`aEps_pos`](../../AlmostSureLFPP/StatementCheckField.lean#L276), [`ofReal_aEps`](../../AlmostSureLFPP/StatementCheckField.lean#L281)), so nothing is lost in the conversion. It is the median for
  every pinned field on every probability space ([`aEps_eq`](../../AlmostSureLFPP/StatementCheckField.lean#L300)). The same holds for the other normalizers ([`medianNormalizer_pos`](../../AlmostSureLFPP/StatementCheckField.lean#L260)).
- **The charge.** In Lean the limsup of an unbounded function is a default value. The first assertion of the theorem excludes this case: the quotient converges to the real number ψq − 1.
- **LQG metric.** For d ≥ 3 this is the strong assignment `IsStrongMetric` of the [covariance release](../all-charge-conformal-covariance/), which joins the axioms for positive and for nonpositive
  charge; for d = 2 it is the strong LQG metric of Ding and Gwynne from the [planar uniqueness release](../supercritical-lqg-uniqueness/), carried from ℂ to ℝ². Every assignment on ℝ² comes from
  exactly one on ℂ ([`ofPlane_surjective`](../../AlmostSureLFPP/StatementCheckMetric.lean#L90), [`ofPlane_bijective`](../../AlmostSureLFPP/StatementCheckMetric.lean#L72)).
- **The lsc topology.** `LscConverges` is the sequential form of page 1. For lower semicontinuous functions it is convergence in the epigraph topology
  ([`lscConverges_iff`](../../AlmostSureLFPP/StatementCheckTopology.lean#L34)), and the limit is unique ([`LscConverges.unique`](../../AlmostSureLFPP/StatementCheckTopology.lean#L50)).
- **Two names for one normalization.** For the crossing of a shell, `IsNormalizedBy` and `IsNormalized` mean the same ([`isNormalizedBy_shell_iff`](../../AlmostSureLFPP/StatementCheckMetric.lean#L193)).
- **Jointly continuous versions.** The paper takes versions of the fields which are continuous in cutoff and position (page 5). Without this the assertion for the heat kernel is false: one can change
  each version on a null set such that no ε ↓ 0 through all reals works ([`not_thm11v1`](../../SupercriticalLFPPAS/Implementation/JointHeatVersion.lean#L158)). For the compact convolution of a distribution nothing has to
  be assumed ([`continuous_mollify_joint`](../../AlmostSureLFPP/StatementCheckField.lean#L87)).
- **Probability spaces** are in `Type`, and otherwise arbitrary: "the original field probability space".

**What is not included.** The rates and the finite estimates which the paper proves on the way are formalized only in the form which the Lean proof uses. The next section says where the Lean proof
differs from the text.

## The proof

The plan of the paper is kept: two metrics on the same field are compared with a constant factor, a contraction argument brings the factor to 1 + u with an error probability which is bounded by a power of ε,
so the convergence is almost sure along ε = n^(−α), and an estimate of the field between two such values gives all real ε. The main differences:

- **Contact by induction, not from moment estimates.** The paper proves the finite estimates F1–F3 in Sections 6 and 7 before anything is known on convergence. Here the starting point is a cutoff which
  converges in probability to a known limit metric. In the limit, arms in many annuli have contact with each other; this passes to the cutoffs at large depths, and an induction over the depth gives it at
  all depths. This replaces both sections: no points are sampled from a chaos measure, and no variance estimate for the scalars is needed.
- **One theorem for the compact convolution and the sharp cutoff.** [`StAsc`](../../AlmostSureLFPP/SkelD3.lean#L25): if m_ε⁻¹ D_h^ε converges to D_h in probability, for some deterministic m_ε > 0, then it converges almost surely through all real ε ↓ 0, simultaneously
  for all h + f. For the heat kernel the almost sure convergence for one normalizer is in the [planar release](../almost-sure-supercritical-lfpp/); the other normalizers, the ratios and the functions f are added here.
- **Convergence in probability**, which it needs, was proved in earlier releases for the compact convolution with d ≥ 3 and q > 0 ([positive-Q release](../positive-q-metric/)) and for the sharp cutoff with d ≥ 3 and q ≤ 0
  ([nonpositive-charge release](../nonpositive-charge-metric/)). For the compact convolution in the two
  other regimes it is proved here ([`StC5p`](../../AlmostSureLFPP/SkelCOut.lean#L18)), as follows.
- **Between two families with a known limit.** The metrics of h ∗ ϱ_ε are compared from above and from below with those of other cutoffs: for d ≥ 3 the sharp cutoff smoothed at a much smaller scale, for d = 2 compactly
  supported kernels close to the heat kernel. These have the known limit, by a perturbation argument. The two fields differ by independent noise of short range, which changes the lengths only by a constant factor. So every subsequential limit of
  a_ε⁻¹ D_h^ε is comparable with D_h.
- **Identification.** For d ≥ 3 the rigidity of scale systems then shows that the limit is D_h, as in Section 8. For d = 2 the limit is a weak LQG metric and the uniqueness theorem of Ding and Gwynne applies,
  as in Section 9.
- **Medians instead of the scalar (2.3).** The paper uses an auxiliary normalization until Section 10; here the medians are used from the start.
- **All bounded functions f at once.** Countably many smooth f, for which the laws of h and h + f are equivalent, give the convergence in shells around infinitely many scales, and then a
  deterministic lemma gives all bounded continuous f.
- **The square crossing.** The upper bound needs a path in the open strip near the corners of the square. It comes from the surgery along closed curves of the planar library, not from the loops at the corners
  of Section 10.4.

| Part | Lean files in `AlmostSureLFPP` | Content |
|---|---|---|
| Statements | `Proofs`, `Statement*` | definitions; small theorems which test them (`StatementCheck*`) |
| The charge | `Exp*`, `Exq*`, `Chg*` | the limsup is a limit; the charge of the libraries |
| Normalizers | `Nzr*`, `Mdn*`, `MedCrit`, `Mun*`, `Shr*`, `Rtl*` | positivity, measurability, unique median, continuity in the radius, ratios (Section 10) |
| One field, many scales | `Slf*`, `Evf*`, `Evn*`, `Mnh*`, `Mnw*`, `Low*` | self-similarity, local events, many good scales around every point (Section 2) |
| Contact at all depths | `Bct*`, `Kap*`, `Stp*`, `Bdi*`, `Ner*` | the induction over the depth |
| Joining, moduli | `OrtCurve`, `Jon*`, `Sol*`, `Mix*`, `Rot*`, `Mso*` | junctions through annuli, lower bounds for long curves (Section 2) |
| Comparison | `Fst*`, `Cmp*`, `Imp*`, `Ctr*`, `Itr*`, `Con*` | constant factor, contraction, factor 1 + u (Section 3) |
| Limits | `Loc*`, `Lcz*`, `Lmt*`, `Nog*`, `Dir*`, `Lim*` | curves and weights in the limit, no gain below 1, changes of measure (Section 4) |
| Almost sure convergence | `Osc*`, `Shj*`, `Gri*`, `Shl*`, `Acv*`, `Fat0*`, `JshJoint` | grid of ε, paths which leave every ball (Section 5) |
| Compact convolution, the constant factor | `Spc*`, `Fat*`, `Cnc*`, `Atm*`, `Nea*`, `Pfa*`, `Pfb*`, `Cua*`, `Cub*`, `Unt*`, `Upc*`, `Lwc*` | replaces Sections 6 and 7 |
| Identification for d ≥ 3 | `Rwl*`, `Rws*`, `Cpt*`, `Avg*`, `Prt*`, `Lwo*` | scale systems and rigidity (Section 8) |
| Identification for d = 2 | `Bor*`, `Rul*`, `Tgt*` | weak LQG metrics (Section 9) |
| Point distance and square crossing | `Pdi*`, `Pdh*`, `Sqc*` | Sections 10.3 and 10.4 |
| Exact statements of all steps, and how they fit together | `Skel*`, `JoinRest`, `BorFull` | each step is a `def St… : Prop`, which a theorem proves |

[RESULTS.md](RESULTS.md) goes through the numbered results of the paper one by one.

## How the statements were checked

- **Axioms.** [`Check.lean`](Check.lean) runs `assert_no_sorry` and `#print axioms` on the theorems. It also walks through every declaration of
  the project modules which they import and fails on any axiom other than the three standard ones.
- **Statements.** The Lean statements and all definitions below them were compared with the paper by two independent reviewers (AI agents). The statements were then fixed by checksum before the theorems were
  proved, and the types of the theorems were compared with them by Lean.
- **Kernel.** The 390 modules of the development sources below the theorems were built from scratch in a separate copy, without an error, and Lean's `leanchecker`
  replayed all of them in the kernel, again without an error, on 24 December 2026. The files here have the same proofs. Five differ from those sources in code: the
  statements of the main theorems are written out, or an import is changed. These five, and the supporting file `StrongConfluence/PlaneCoord.lean`, were replayed in the exported form.
- **Public certificate.** `scripts/verify.py` compiles [`Check.lean`](Check.lean) after the fresh build of all modules.

The library has 390 Lean files (about 57,000 lines). It uses released libraries of this repository, mainly [`NonposCharge`](../nonpositive-charge-metric/), [`PositiveQMetric`](../positive-q-metric/),
[`AllChargeCovariance`](../all-charge-conformal-covariance/), [`SupercriticalLQGUniqueness`](../supercritical-lqg-uniqueness/), `SupercriticalLFPPAS` ([planar release](../almost-sure-supercritical-lfpp/)) and
[`HigherDimLQGMetric`](../higher-dimensional-lqg-metric/). Two earlier releases have the almost sure convergence in smaller ranges:
[the heat kernel in the plane](../almost-sure-supercritical-lfpp/) and [d ≥ 3 with q > √(2d)](../almost-sure-higher-dimensional-lfpp/).

## Reproduce

```sh
lake exe cache get
lake build AlmostSureLFPP
lake env lean results/almost-sure-lfpp/Check.lean
```
