# Critical percolation of thick points in every dimension at least three

A Lean formalization of *Critical percolation of thick points in every dimension at least three*
(24 December 2026, 42 pages; SHA-256 `bd71d56bb98faca55b02a9ef214d35af4d7b30bf6934c629917268cb644f387f`; AI-generated and unrefereed), developed under Leonardo
Bonanno's direction with AI assistance. [Paper](https://leobon12.github.io/papers/critical-thick-point-percolation.pdf)

**Theorems 1.1, 1.2, 10.1, 11.1 and 12.1, Corollaries 9.1 and 9.2, display (1.2) and the two formulas for the threshold α_c(d)** are proved **in full**, with **no other assumptions**.
The proofs depend only on `propext`, `Classical.choice` and `Quot.sound`. Nothing which the paper cites is assumed: what is needed from the literature is proved here or in earlier releases of this
repository. The paper gives no range of d for Theorem 10.1; it is proved here for d ≥ 3.

Two propositions which no main theorem needs are not formalized: Proposition 7.3 (a sharper uniform error) and Proposition 9.3 (a procedure which computes α_c(d)). The error rates (6.1), (6.12) and (6.13) are not
formalized either: the Lean proof takes a different route there, and in several other places. [RESULTS.md](RESULTS.md) goes through the paper statement by statement.

[Theorem 1.1](../../ThickPoints/Proofs.lean#L33) ·
[Display (1.2)](../../ThickPoints/Proofs.lean#L55) ·
[Theorem 1.2](../../ThickPoints/Proofs.lean#L123) ·
[First formula](../../ThickPoints/Proofs.lean#L87) ·
[Second formula](../../ThickPoints/Proofs.lean#L195) ·
[Corollary 9.1](../../ThickPoints/Proofs.lean#L217) ·
[Corollary 9.2](../../ThickPoints/Proofs.lean#L235) ·
[Theorem 10.1](../../ThickPoints/Proofs.lean#L200) ·
[Theorem 11.1](../../ThickPoints/Proofs.lean#L152) ·
[Theorem 12.1](../../ThickPoints/Proofs.lean#L138) ·
[Numbered results](RESULTS.md) · [Focused certificate](Check.lean)

## The theorems

Let h be the centered Gaussian field on ℝ^d, modulo constants, with covariance log(1/\|x − y\|). For a smooth compactly supported probability density ρ let ℓ(x) = liminf_(ε↓0) (h ∗ ρ_ε)(x)/log(1/ε), and

  T_α = {x ∈ ℝ^d : ℓ(x) ≥ α}  (1.1).

The Lean statements are in the namespace `ThickPoints.Proofs`, with `variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}`.

### Theorem 1.1: critical connectivity, d ≥ 3

There is a deterministic number 0 < α_c(d) ≤ √(2(d−1)) such that almost surely:

1. in every connected open U any two points x, y are joined by a path whose interior lies in T_(α_c(d));
2. for every α ≤ α_c(d) the set T_α is dense, path connected and locally path connected, and from each of its points there is a path to infinity in T_α;
3. for every α > α_c(d) the set T_α is totally disconnected, and it has covering dimension zero if it is nonempty.

```lean
theorem alphaC_bounds (hd : 3 ≤ d) : 0 < alphaC d ∧ alphaC d ≤ √(2 * ((d : ℝ) - 1))

theorem critical_connectivity [IsProbabilityMeasure P] (hd : 3 ≤ d) (h : Ω → Distribution d) (hh : IsLogField h P) (ρ : SmoothDensity d) : ∀ᵐ ω ∂P,
    (∀ U : Set (Space d), IsOpen U → IsConnected U → ∀ x ∈ U, ∀ y ∈ U,
      ∃ γ : Curve d, γ 0 = x ∧ γ 1 = y ∧ (∀ t, γ t ∈ U) ∧ ∀ t ∈ Ioo (0 : I) 1, γ t ∈ thick ρ (h ω) (alphaC d)) ∧
    (∀ α ≤ alphaC d,
      Dense (thick ρ (h ω) α) ∧ IsPathConnected (thick ρ (h ω) α) ∧ LocallyPathConnectedSpace (thick ρ (h ω) α) ∧
      ∀ x ∈ thick ρ (h ω) α, ∃ γ : C(ℝ≥0, Space d), γ 0 = x ∧ (∀ t, γ t ∈ thick ρ (h ω) α) ∧ Tendsto (fun t => ‖γ t‖) atTop atTop) ∧
    (∀ α > alphaC d,
      IsTotallyDisconnected (thick ρ (h ω) α) ∧ ((thick ρ (h ω) α).Nonempty → coveringDim (thick ρ (h ω) α) = 0))
```

So for each of four properties (a nonsingleton component, a nonconstant path, an unbounded component, a path to infinity) the levels at which T_α has it are exactly (−∞, α_c(d)].

```lean
theorem four_suprema [IsProbabilityMeasure P] (hd : 3 ≤ d) (h : Ω → Distribution d) (hh : IsLogField h P) (ρ : SmoothDensity d) : ∀ᵐ ω ∂P,
    {α | HasNonsingletonComponent (thick ρ (h ω) α)} = Iic (alphaC d) ∧
    {α | HasNonconstantPath (thick ρ (h ω) α)} = Iic (alphaC d) ∧
    {α | HasUnboundedComponent (thick ρ (h ω) α)} = Iic (alphaC d) ∧
    {α | HasPathToInfinity (thick ρ (h ω) α)} = Iic (alphaC d)
```

**Uniform height (1.2).** Almost surely, for all connected open U and all x ≠ y in U, the largest value of liminf_(ε↓0) min_(z∈γ) (h ∗ ρ_ε)(z)/log(1/ε) over the paths γ from x to y in U is min{α_c(d), ℓ(x), ℓ(y)}, and
a curve as in Theorem 1.1(i) attains it. Every continuous curve with distinct endpoints is a uniform limit of such curves with the same endpoints; every box is crossed inside T_(α_c(d)); and every superset of T_(α_c(d)) is path connected and
locally path connected.

```lean
theorem max_uniform_slope [IsProbabilityMeasure P] (hd : 3 ≤ d) (h : Ω → Distribution d) (hh : IsLogField h P) (ρ : SmoothDensity d) : ∀ᵐ ω ∂P,
    ∀ U : Set (Space d), IsOpen U → IsConnected U → ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
      (∀ γ : Curve d, γ 0 = x → γ 1 = y → (∀ t, γ t ∈ U) →
        curveSlope ρ (h ω) γ ≤ min (alphaC d : EReal) (min (slope ρ (h ω) x) (slope ρ (h ω) y))) ∧
      ∃ γ : Curve d, γ 0 = x ∧ γ 1 = y ∧ (∀ t, γ t ∈ U) ∧ (∀ t ∈ Ioo (0 : I) 1, γ t ∈ thick ρ (h ω) (alphaC d)) ∧
        curveSlope ρ (h ω) γ = min (alphaC d : EReal) (min (slope ρ (h ω) x) (slope ρ (h ω) y))

theorem approximation [IsProbabilityMeasure P] (hd : 3 ≤ d) (h : Ω → Distribution d) (hh : IsLogField h P) (ρ : SmoothDensity d) : ∀ᵐ ω ∂P,
    ∀ γ : Curve d, γ 0 ≠ γ 1 → ∀ δ > 0, ∃ γ' : Curve d, γ' 0 = γ 0 ∧ γ' 1 = γ 1 ∧ (∀ t, ‖γ' t - γ t‖ < δ) ∧
      (∀ t ∈ Ioo (0 : I) 1, γ' t ∈ thick ρ (h ω) (alphaC d)) ∧
      curveSlope ρ (h ω) γ' = min (alphaC d : EReal) (min (slope ρ (h ω) (γ 0)) (slope ρ (h ω) (γ 1)))

theorem box_crossings [IsProbabilityMeasure P] (hd : 3 ≤ d) (h : Ω → Distribution d) (hh : IsLogField h P) (ρ : SmoothDensity d) : ∀ᵐ ω ∂P,
    ∀ a b : Fin d → ℝ, (∀ j, a j < b j) → ∀ i : Fin d, ∃ γ : Curve d, γ 0 i = a i ∧ γ 1 i = b i ∧
      (∀ t j, γ t j ∈ Icc (a j) (b j)) ∧ ∀ t, γ t ∈ thick ρ (h ω) (alphaC d)

theorem supersets [IsProbabilityMeasure P] (hd : 3 ≤ d) (h : Ω → Distribution d) (hh : IsLogField h P) (ρ : SmoothDensity d) : ∀ᵐ ω ∂P,
    ∀ S : Set (Space d), thick ρ (h ω) (alphaC d) ⊆ S → LocallyPathConnectedSpace S ∧ IsPathConnected S
```

### Two formulas for the threshold

Let H_n be the field with the scales between 2^(−n) and 1, for the normalized ball kernel. Almost surely

  α_c(d) = lim_n (n log 2)^(−1) · sup{min_γ H_n : γ a path in Q₂ from Q₁ to ∂Q₂},  Q_s = [−s, s]^d.

This is proved for d ≥ 2 and for every kernel of Section 2 of the paper; no relation between the white noise and the field h is needed.

```lean
theorem first_formula (hd : 2 ≤ d) (W : WhiteNoiseIndex d → Ω → ℝ) (hW : IsWhiteNoise P W) (H : ℕ → Space d → Ω → ℝ) (hH : IsBandSequence P W (ballKernel d) H) : ∀ᵐ ω ∂P,
    Tendsto (fun n : ℕ => 1 / (n * Real.log 2) * annularHeight fun x => H n x ω) atTop (𝓝 (alphaC d))

theorem first_formula_kernel {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (hd : 2 ≤ d) (K : Space d → ℝ) (hK : IsBandKernel K) (W : WhiteNoiseIndex d → Ω → ℝ) (hW : IsWhiteNoise P W)
    (H : ℕ → Space d → Ω → ℝ) (hH : IsBandSequence P W K H) : ∀ᵐ ω ∂P,
    Tendsto (fun n : ℕ => 1 / (n * Real.log 2) * annularHeight fun x => H n x ω) atTop (𝓝 (alphaC d))
```

The second formula uses the distance exponent Q̃_d(ξ) of Theorem 10.1 below: α_c(d) = −lim_(ξ→∞) Q̃_d(ξ).

```lean
theorem second_formula (hd : 3 ≤ d) : Tendsto (fun ξ : ℝ => -lfppExponent d ξ) atTop (𝓝 (alphaC d))
```

### Theorem 1.2 and Theorem 12.1: geometry of the level sets

α_c(2) = 0 and α_c(2) < α_c(3) < α_c(4) < ⋯. Let d ≥ 3. Almost surely, for every 0 < α ≤ α_c(d) and every nonempty open U,

  dim_H(T_α ∩ U) = d − α²/2  (1.3),  1 ≤ dim_top(T_α ∩ U) ≤ d − max{j : 2 ≤ j < d, α_c(j) < α}  (1.4).

The covering dimension is one for α in (α_c(d−1), α_c(d)], in particular at the critical level. The union of all positive levels has covering dimension at most d − 2, so no positive level contains an embedded (d−1)-disk. Every nonempty
open set contains a simple closed curve in T_(α_c(d)).

```lean
theorem alphaC_two : alphaC 2 = 0

theorem alphaC_strictMono : StrictMonoOn alphaC (Ici 2)

theorem strict_comparison (hd : 3 ≤ d) : alphaC (d - 1) < alphaC d

theorem geometry_of_level_sets [IsProbabilityMeasure P] (hd : 3 ≤ d) (h : Ω → Distribution d) (hh : IsLogField h P) (ρ : SmoothDensity d) : ∀ᵐ ω ∂P,
    (∀ α, 0 < α → α ≤ alphaC d → ∀ U : Set (Space d), IsOpen U → U.Nonempty →
      dimH (thick ρ (h ω) α ∩ U) = ENNReal.ofReal (d - α ^ 2 / 2) ∧
      1 ≤ coveringDim ↥(thick ρ (h ω) α ∩ U) ∧ coveringDim ↥(thick ρ (h ω) α ∩ U) ≤ ((d - sectionDim d α : ℕ) : WithBot ℕ∞)) ∧
    (∀ α ∈ Ioc (alphaC (d - 1)) (alphaC d), ∀ U : Set (Space d), IsOpen U → U.Nonempty → coveringDim ↥(thick ρ (h ω) α ∩ U) = 1) ∧
    coveringDim ↥(⋃ α ∈ Ioi (0 : ℝ), thick ρ (h ω) α) ≤ ((d - 2 : ℕ) : WithBot ℕ∞) ∧
    ∀ U : Set (Space d), IsOpen U → U.Nonempty → ∃ γ : C(Circle, Space d), Function.Injective γ ∧ ∀ s, γ s ∈ thick ρ (h ω) (alphaC d) ∩ U

theorem critical_dimension_one [IsProbabilityMeasure P] (hd : 3 ≤ d) (h : Ω → Distribution d) (hh : IsLogField h P) (ρ : SmoothDensity d) : ∀ᵐ ω ∂P,
    ∀ U : Set (Space d), IsOpen U → U.Nonempty → coveringDim ↥(thick ρ (h ω) (alphaC d) ∩ U) = 1

theorem no_embedded_disk [IsProbabilityMeasure P] (hd : 3 ≤ d) (h : Ω → Distribution d) (hh : IsLogField h P) (ρ : SmoothDensity d) : ∀ᵐ ω ∂P,
    ∀ α > 0, ¬ ∃ f : C(Metric.closedBall (0 : Space (d - 1)) 1, Space d), Function.Injective f ∧ ∀ v, f v ∈ thick ρ (h ω) α
```

**The plane.** Almost surely T_α is totally disconnected for every α > 0 (page 21), and has a nonsingleton component for every α < 0. The second statement is not in the paper; it shows that α_c(2) = 0 is a true threshold and not
a convention for an empty set.

```lean
theorem planar_disconnection [IsProbabilityMeasure P] (h : Ω → Distribution 2) (hh : IsLogField h P) (ρ : SmoothDensity 2) : ∀ᵐ ω ∂P,
    ∀ α > 0, IsTotallyDisconnected (thick ρ (h ω) α) ∧ coveringDim (thick ρ (h ω) α) ≤ 0

theorem planar_negative_levels [IsProbabilityMeasure P] (h : Ω → Distribution 2) (hh : IsLogField h P) (ρ : SmoothDensity 2) : ∀ᵐ ω ∂P,
    ∀ α < 0, HasNonsingletonComponent (thick ρ (h ω) α)
```

### Corollaries 9.1 and 9.2: prescribed singularities, typical points of the chaos

Let ℓ(x) = liminf_j H_j(x)/t_j with t_j = j log 2, let C_j be the covariance of H_j, and let B_j(β; x, y, U) be the supremum of min_γ (H_j + β(C_j(·, x) + C_j(·, y))) over the paths γ from x to y in U. Let d ≥ 3. Almost surely, for all connected open U,
all x ≠ y in U and all β ≥ 0,

  liminf_j B_j(β; x, y, U)/t_j = min{α_c(d), ℓ(x) + β, ℓ(y) + β}  (9.1),

and one curve attains the right side for all β ≥ 0 at once. For fixed x ≠ y, almost surely B_j(β; x, y, U)/t_j → min{α_c(d), β} for all real β and all U (9.2).

```lean
theorem endpoint_strengths (hd : 3 ≤ d) (W : WhiteNoiseIndex d → Ω → ℝ) (hW : IsWhiteNoise P W) (H : ℕ → Space d → Ω → ℝ) (hH : IsBandSequence P W (ballKernel d) H) : ∀ᵐ ω ∂P,
    ∀ U : Set (Space d), IsOpen U → IsConnected U → ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
      (∀ β : ℝ, 0 ≤ β → liminf (fun j : ℕ => ((insertedHeight β x y U j (fun z => H j z ω) / bandTime j : ℝ) : EReal)) atTop =
        min (alphaC d : EReal) (min (bandSlope (fun j z => H j z ω) x + β) (bandSlope (fun j z => H j z ω) y + β))) ∧
      ∃ γ ∈ pathsBetween {x} {y} U, ∀ β : ℝ, 0 ≤ β → bandCurveSlope (fun j z => H j z ω + β * insertion j x y z) γ =
        min (alphaC d : EReal) (min (bandSlope (fun j z => H j z ω) x + β) (bandSlope (fun j z => H j z ω) y + β))

theorem endpoint_strengths_fixed (hd : 3 ≤ d) (W : WhiteNoiseIndex d → Ω → ℝ) (hW : IsWhiteNoise P W) (H : ℕ → Space d → Ω → ℝ) (hH : IsBandSequence P W (ballKernel d) H) {x y : Space d} (hxy : x ≠ y) : ∀ᵐ ω ∂P,
    ∀ β : ℝ, ∀ U : Set (Space d), IsOpen U → IsConnected U → x ∈ U → y ∈ U →
      Tendsto (fun j : ℕ => insertedHeight β x y U j (fun z => H j z ω) / bandTime j) atTop (𝓝 (min (alphaC d) β))
```

This ℓ is the one of page 2: every white noise carries a field h whose lower slopes are those of the H_n, at all points at once (Lemma 2.2).

```lean
theorem exists_field_of_bands (hd : 2 ≤ d) (W : WhiteNoiseIndex d → Ω → ℝ) (hW : IsWhiteNoise P W) (H : ℕ → Space d → Ω → ℝ) (hH : IsBandSequence P W (ballKernel d) H) :
    ∃ h : Ω → Distribution d, IsLogField h P ∧ ∀ ρ : SmoothDensity d, ∀ᵐ ω ∂P, ∀ x, slope ρ (h ω) x = bandSlope (fun n z => H n z ω) x
```

Let 0 < b < √(2d), and let M be the Gaussian multiplicative chaos of h with parameter b. Almost surely T_(min(α_c(d), b)) is dense, path connected and has full mass, and M-almost all points are joined to each other by paths of uniform lower slope at least
min(α_c(d), b).

```lean
theorem typical_chaos_points [IsProbabilityMeasure P] (hd : 3 ≤ d) {b : ℝ} (hb : 0 < b) (hb' : b < √(2 * d)) (h : Ω → Distribution d) (hh : IsLogField h P) (ρ : SmoothDensity d) (M : Ω → Measure (Space d)) (hM : IsChaos P b h M) : ∀ᵐ ω ∂P,
    (Dense (thick ρ (h ω) (min (alphaC d) b)) ∧ IsPathConnected (thick ρ (h ω) (min (alphaC d) b)) ∧ M ω (thick ρ (h ω) (min (alphaC d) b))ᶜ = 0) ∧
    ∃ S : Set (Space d), M ω Sᶜ = 0 ∧ ∀ x ∈ S, ∀ y ∈ S, ∃ γ : Curve d, γ 0 = x ∧ γ 1 = y ∧ ((min (alphaC d) b : ℝ) : EReal) ≤ curveSlope ρ (h ω) γ
```

### Theorem 10.1: first passage percolation, d ≥ 3

Let D_n be the first passage distance with weight e^(−ξH_n), ξ > 0. There is exactly one number Q̃_d(ξ) such that the median distances between disjoint compact sets with nonempty interiors are 2^((−1+ξQ̃_d(ξ))n + o(n)). The heights
A_n = −ξ^(−1) log(2^n D_n) satisfy A_n/t_n → −Q̃_d(ξ), almost surely and for the medians, for the crossing of Q₂ ∖ Q₁ and between any two such sets. Moreover 0 ≤ α_c(d) + Q̃_d(ξ) ≤ d/ξ (10.1).

```lean
theorem lfppExponent_spec (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) : IsLFPPExponent d ξ (lfppExponent d ξ) ∧ ∀ Q, IsLFPPExponent d ξ Q → Q = lfppExponent d ξ

theorem distance_exponents (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (W : WhiteNoiseIndex d → Ω → ℝ) (hW : IsWhiteNoise P W) (H : ℕ → Space d → Ω → ℝ) (hH : IsBandSequence P W (ballKernel d) H) :
    (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => passageHeight ξ n (fun z => H n z ω) (crossings d) / bandTime n) atTop (𝓝 (-lfppExponent d ξ))) ∧
    (∀ a : ℕ → ℝ, (∀ n, IsMedian P (fun ω => passageHeight ξ n (fun z => H n z ω) (crossings d)) (a n)) → Tendsto (fun n : ℕ => a n / bandTime n) atTop (𝓝 (-lfppExponent d ξ))) ∧
    ∀ A B : Set (Space d), IsCompact A → IsCompact B → Disjoint A B → (interior A).Nonempty → (interior B).Nonempty →
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => passageHeight ξ n (fun z => H n z ω) (pathsBetween A B univ) / bandTime n) atTop (𝓝 (-lfppExponent d ξ))) ∧
      ∀ a : ℕ → ℝ, (∀ n, IsMedian P (fun ω => passageHeight ξ n (fun z => H n z ω) (pathsBetween A B univ)) (a n)) → Tendsto (fun n : ℕ => a n / bandTime n) atTop (𝓝 (-lfppExponent d ξ))

theorem alphaC_add_lfppExponent (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) : 0 ≤ alphaC d + lfppExponent d ξ ∧ alphaC d + lfppExponent d ξ ≤ d / ξ
```

For fixed x ≠ y in a connected open U let D_n^β be the distance from x to y in U for the field H_n + β(C_n(·, x) + C_n(·, y)). Almost surely, for all real β at once, log D_n^β/t_n → −1 − ξ·min{−Q̃_d(ξ), β} (10.2). The point-to-point exponent is
max{Q̃_d(ξ), 0}.

```lean
theorem point_to_point (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (W : WhiteNoiseIndex d → Ω → ℝ) (hW : IsWhiteNoise P W) (H : ℕ → Space d → Ω → ℝ) (hH : IsBandSequence P W (ballKernel d) H)
    {U : Set (Space d)} (hU : IsOpen U) (hUc : IsConnected U) {x y : Space d} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) : ∀ᵐ ω ∂P,
    ∀ β : ℝ, Tendsto (fun n : ℕ => Real.log (passageDist ξ (fun z => H n z ω + β * insertion n x y z) (pathsBetween {x} {y} U)).toReal / bandTime n) atTop
      (𝓝 (-1 - ξ * min (-lfppExponent d ξ) β))

theorem point_to_point_exponent (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (W : WhiteNoiseIndex d → Ω → ℝ) (hW : IsWhiteNoise P W) (H : ℕ → Space d → Ω → ℝ) (hH : IsBandSequence P W (ballKernel d) H)
    {U : Set (Space d)} (hU : IsOpen U) (hUc : IsConnected U) {x y : Space d} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y)
    (m : ℕ → ℝ) (hm : ∀ n, IsMedian P (fun ω => (passageDist ξ (fun z => H n z ω) (pathsBetween {x} {y} U)).toReal) (m n)) :
    Tendsto (fun n : ℕ => Real.logb 2 (m n) / n) atTop (𝓝 (-1 + ξ * max (lfppExponent d ξ) 0))
```

Q̃_d(ξ) is the set-to-set charge of the metrics in the releases on [positive](../positive-q-metric/) and [nonpositive](../nonpositive-charge-metric/) charge. This is not in the paper; it says that both speak of the same number.

```lean
theorem lfppExponent_eq_setCharge (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (K : NoiseKernel d) : lfppExponent d ξ = AllChargeCovariance.setCharge K ξ
```

### Theorem 11.1: graphs in thick sets

There are absolute constants c₀, c₁ > 0 such that for all d and all 1 ≤ k ≤ c₀d, almost surely every nonempty open set contains the graph of a continuous function over a closed k-dimensional cube which lies in T_(c₁√d). So
dim_top(T_α ∩ U) ≥ ⌊c₀d⌋ for all 0 < α ≤ c₁√d. In particular α_c(d) has order √d.

```lean
theorem graphs_in_thick_sets : ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ c₀ < 1 ∧ 0 < c₁ ∧
    ∀ (d : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d) (_ : IsLogField h P) (ρ : SmoothDensity d),
      (∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ c₀ * d → ∀ᵐ ω ∂P, ∀ U : Set (Space d), IsOpen U → U.Nonempty →
        ∃ (a : Fin k → ℝ) (r : ℝ) (f : (Fin k → ℝ) → Fin (d - k) → ℝ), 0 < r ∧ ContinuousOn f (Icc a fun i => a i + r) ∧
          ∀ v ∈ Icc a fun i => a i + r, graphPoint v (f v) ∈ thick ρ (h ω) (c₁ * √d) ∩ U) ∧
      (1 ≤ c₀ * d → ∀ᵐ ω ∂P, ∀ U : Set (Space d), IsOpen U → U.Nonempty → ∀ α, 0 < α → α ≤ c₁ * √d →
        ((⌊c₀ * d⌋₊ : ℕ) : WithBot ℕ∞) ≤ coveringDim ↥(thick ρ (h ω) α ∩ U))

theorem alphaC_order : alphaC =Θ[atTop] fun d : ℕ => √d
```

### Every kernel of Section 2

Theorem 10.1 and Corollary 9.1 are proved also with any admissible kernel K of Section 2 in place of the ball kernel: [`distance_exponents_kernel`](../../ThickPoints/Proofs.lean#L252), [`point_to_point_kernel`](../../ThickPoints/Proofs.lean#L264),
[`endpoint_strengths_kernel`](../../ThickPoints/Proofs.lean#L274), [`endpoint_strengths_fixed_kernel`](../../ThickPoints/Proofs.lean#L284) and [`exists_field_of_bands_kernel`](../../ThickPoints/Proofs.lean#L291). The numbers α_c(d) and Q̃_d(ξ) do not
depend on the kernel.

### How to read them

| Paper | Lean | File |
|---|---|---|
| h, the field modulo constants (any representative) | `IsLogField h P` | [`StatementDefs.lean`](../../ThickPoints/StatementDefs.lean#L51) |
| ρ; (h ∗ ρ_ε)(x) | `SmoothDensity d`; `smoothed ρ ε h x` | [`StatementDefs.lean`](../../ThickPoints/StatementDefs.lean#L69) |
| ℓ(x), in [−∞, ∞]; T_α | `slope ρ h x`; `thick ρ h α` | [`StatementDefs.lean`](../../ThickPoints/StatementDefs.lean#L81) |
| a path P : [0, 1] → ℝ^d | `Curve d` | [`StatementDefs.lean`](../../ThickPoints/StatementDefs.lean#L85) |
| liminf_(ε↓0) min_(z∈P) (h ∗ ρ_ε)(z)/log(1/ε) | `curveSlope ρ h P` | [`StatementDefs.lean`](../../ThickPoints/StatementDefs.lean#L88) |
| the four properties of page 1 | `HasNonsingletonComponent`, `HasNonconstantPath`, `HasUnboundedComponent`, `HasPathToInfinity` | [`StatementDefs.lean`](../../ThickPoints/StatementDefs.lean#L94) |
| α_c(d) | `alphaC d` | [`StatementDefs.lean`](../../ThickPoints/StatementDefs.lean#L112) |
| covering dimension; Hausdorff dimension | `coveringDim X`, with value ⊥ for the empty space; `dimH` (Mathlib) | [`StatementDim.lean`](../../ThickPoints/StatementDim.lean#L40) |
| white noise; the kernels K of Section 2; the ball kernel | `IsWhiteNoise P W`; `IsBandKernel K`; `ballKernel d` | [`StatementDefs.lean`](../../ThickPoints/StatementDefs.lean#L117) |
| H_n, n ≥ 0, in continuous versions; C_(s,t) | `IsBandSequence P W K H`; `bandCov K s t` | [`StatementDefs.lean`](../../ThickPoints/StatementDefs.lean#L139) |
| Q_s; min_P f; the supremum over the paths from Q₁ to ∂Q₂ in Q₂ | `cube s`; `height f P`; `annularHeight f` | [`StatementDefs.lean`](../../ThickPoints/StatementDefs.lean#L163) |
| t_n = n log 2; m is a median of X | `bandTime n`; `IsMedian P X m` | [`StatementBDefs.lean`](../../ThickPoints/StatementBDefs.lean#L50) |
| max{j : 2 ≤ j < d, α_c(j) < α} | `sectionDim d α` | [`StatementBDefs.lean`](../../ThickPoints/StatementBDefs.lean#L41) |
| the point (v, w) of ℝ^k × ℝ^(d−k) | `graphPoint v w` | [`StatementBDefs.lean`](../../ThickPoints/StatementBDefs.lean#L44) |
| ∫_P e^(−ξf) \|dz\|; its infimum over a set Γ of paths; J_n = −ξ^(−1) log(2^n · infimum) | `passageLength ξ f P`; `passageDist ξ f Γ`; `passageHeight ξ n f Γ` | [`StatementBDefs.lean`](../../ThickPoints/StatementBDefs.lean#L72) |
| Q̃_d(ξ) | `lfppExponent d ξ`, with the property `IsLFPPExponent d ξ Q` | [`StatementBDefs.lean`](../../ThickPoints/StatementBDefs.lean#L76) |
| C_n(·, x) + C_n(·, y); B_j(β; x, y, U) | `insertion n x y`; `insertedHeight β x y U j f` | [`StatementBDefs.lean`](../../ThickPoints/StatementBDefs.lean#L91) |
| liminf_n H_n(x)/t_n; liminf_n min_P f_n/t_n | `bandSlope H x`; `bandCurveSlope f P` | [`StatementBDefs.lean`](../../ThickPoints/StatementBDefs.lean#L98) |
| the chaos of parameter b | `IsChaos P b h M` | [`StatementBDefs.lean`](../../ThickPoints/StatementBDefs.lean#L104) |

- **The event.** `∀ᵐ` is "almost surely". What stands before it is fixed first; the levels, open sets, points, curves and strengths behind it are quantified on one event, as in the paper.
- **The field.** h is any random distribution on any probability space whose pairings with test functions of integral zero have the stated covariance. The additive constant is arbitrary: adding one does not change the slopes
  ([`slope_addConst`](../../ThickPoints/StatementCheckField.lean#L113)). Such fields exist ([`exists_isLogField`](../../ThickPoints/StatementCheckField.lean#L38)). ρ need not be radial.
- **The threshold.** `alphaC d` is defined from d alone: the supremum of the levels at which the thick set has a nonsingleton component almost surely, under the law of the field, for every ρ. The supremum of a set of real numbers without an upper bound would be a default value in Lean;
  Theorem 1.1 and the statements on the plane exclude this case, and [`alphaC_eq`](../../ThickPoints/StatementCheckThreshold.lean#L104) says that `alphaC d` is the level a as soon as T_a almost surely has a nonsingleton component and all higher levels are
  totally disconnected.
- **Extended values.** Slopes are in [−∞, ∞], so no liminf has a default value. For continuous fields the minimum over a curve is attained ([`exists_curve_min`](../../ThickPoints/StatementCheckCont.lean#L76)).
- **The fields H_n** exist for every white noise ([`exists_bands`](../../ThickPoints/StatementBCheckNoise.lean#L45)), and the ball kernel is admissible ([`isBandKernel_ballKernel`](../../ThickPoints/StatementCheckBall.lean#L105)). The statements ask for continuous versions, as the paper does.
- **Lengths.** `passageLength` is the length of a continuous curve in the weighted metric, with value ∞ for curves of infinite length. The infimum is the distance of the LFPP libraries, which is taken over piecewise C¹ paths
  ([`passageDist_eq_weightedDistanceIn`](../../ThickPoints/StatementBCheckPath.lean#L70)). The distances in the theorems are positive and finite ([`passageDist_pos_lt_top`](../../ThickPoints/StatementBCheckPath.lean#L95)).
- **Medians.** A statement on medians is proved for every choice of medians.
- **Q̃_d(ξ)** is defined by its property, and the property determines it ([`IsLFPPExponent.unique`](../../ThickPoints/StatementBCheckNoise.lean#L70)).
- **Theorem 11.1.** The bound c₀ < 1 is added: then k < d. No lower bound on d is needed, since there is no such k if d < 1/c₀.
- **The chaos.** M is any version of the measure, for the given field. Such measures exist and charge every nonempty open set ([`exists_isChaos`](../../ThickPoints/StatementBCheckChaos.lean#L25)).

**What is not included.** Proposition 7.3, Proposition 9.3, and the rates (6.1), (6.12), (6.13) for the convergence in Sections 5 and 6. The remarks of the paper on open questions and on the literature are not statements of these theorems.

## The proof

The plan of the paper is kept: the annular heights of H_n have a deterministic slope a ≥ 0; a > 0 for d ≥ 3, by a surface which moves with the field; prescribed endpoints cost nothing at first order; a common rule for edges at all scales gives curves with
arbitrary endpoints; and so a = α_c(d). The main differences:

- **The slope comes from path lengths.** The paper obtains the slope from the medians of the crossing heights with a rate. Here the lengths for the weight e^(−ξH_n) have an exponent −q(ξ) at every ξ > 0, which the libraries on exponential metrics give, and
  a − d/ξ ≤ −q(ξ) ≤ a. So ξ → ∞ gives the slope ([`StS1`](../../ThickPoints/SkelX.lean#L16)), with (10.1) and the second formula. It also gives that the slope is the same for every kernel ([`StP15`](../../ThickPoints/SkelRT4.lean#L181)).
- **Routes at large ξ in place of Sections 5 and 6.** The paper joins prescribed endpoints by sampling from finite chaos measures and compares the medians by a recurrence. Here, for ξ large, the charge is negative, and the routes of the library on
  [nonpositive charge](../nonpositive-charge-metric/) give all connections with an error o(n) as ξ → ∞ ([`StE6b`](../../ThickPoints/SkelRT3.lean#L123)). That is enough for Section 7, so no rate is proved.
- **Lemma 7.1 is pointwise.** Each point of the new curve is compared with one near point of the old curve ([`StP4a`](../../ThickPoints/SkelRT4.lean#L100)); the comparison of the minima over the curves alone would not give (7.7) and (7.10).
- **The plane.** α_c(2) ≤ 0 comes from a theorem of the planar libraries, that the planar charge is positive for every ξ ([`StL8bPlane`](../../ThickPoints/SkelRT6.lean#L139)), not from the separation argument of Section 7.3. The nonsingleton components at negative levels are paths of finite length
  for the exponential metric of −h ([`StS6`](../../ThickPoints/SkelX.lean#L40)).
- **The lower bound in (1.3)** comes from the chaos of parameter α: it gives full mass to the points of slope α and has local dimension at least d − α²/2 ([`StD12`](../../ThickPoints/SkelRT5.lean#L82)).
- **Section 11 with a kernel of compact support.** The paper uses a Gaussian kernel. Here a smooth kernel on the unit ball has derivative bounds which are uniform in the dimension ([`StH1`](../../ThickPoints/SkelRT7.lean#L80)), and moments take the place of the supremum over ℝ^d.
- **Sections 12 to 14 with maps of the whole space.** The hypersurface is moved by diffeomorphisms of ℝ^d, and its metric is corrected by a corrugation in two scales. The part of the evaluation vector which is not odd is bounded by η^(3/2); the paper's expansion (12.13) has η². Any
  o(η) suffices ([`StM13w`](../../ThickPoints/QkDefs.lean#L26)).
- **Dimension theory is proved here**: Lebesgue's covering theorem, the sum and decomposition theorems for zero-dimensional sets, the bound by sections with rational coordinate planes, and arcs and simple closed curves from paths. Mathlib has no covering dimension.

| Part | Lean files in `ThickPoints` | Content |
|---|---|---|
| Statements | `Proofs`, `Statement*` | definitions; small theorems which test them (`StatementCheck*`, `StatementBCheck*`) |
| How the steps fit together | `Skel*`, `JnInputs`, `JnMain` | the exact statement of each step is a `def St… : Prop`; `JnInputs` has a theorem for each, and names its proof |
| Dimension theory | `Da*` – `Dg*` | covering and Hausdorff dimension, arcs, simple closed curves, small balls of the chaos |
| Section 2 | `Na*` – `Ng*`, `Va*`, `Me*`, `NiColour` | Gaussian estimates, the field and the H_n, traces on planes, change of ρ |
| Section 3 | `Nh*`, `Ni*`, `Nj*`, `OjSlope` | the slope of the annular heights, its bounds, dimension zero above it |
| Section 4 | `Ga*` – `Gf*`, `Ok*` – `On*` | the slope is positive for d ≥ 3 |
| Sections 5 and 6 | `Oa*` – `Od*`, `OfSmooth` | routes and chains at large ξ |
| Section 7 | `Pa*` – `Pj*`, `Oi*`, `Oj*`, `Nk*`, `Vb*` | critical curves, Theorem 1.1, the plane |
| Section 8 | `Oo*` – `Or*` | Theorem 1.2 |
| Section 9 | `Os*`, `Ot*`, `Ou*` | Corollaries 9.1 and 9.2 |
| Section 10 | `La*` – `Li*`, `Oe*` – `Oh*` | Theorem 10.1, path lengths |
| Section 11 | `Ha*` – `He*`, `Ma*` – `Md*`, `Mg*` | Theorem 11.1 |
| Sections 12 to 14 | `Qa*` – `Qq*` | Theorem 12.1 |

[RESULTS.md](RESULTS.md) goes through the numbered results of the paper one by one.

## How the statements were checked

- **Axioms.** [`Check.lean`](Check.lean) runs `assert_no_sorry` and `#print axioms` on the theorems. It also walks through every declaration of
  the project modules which they import and fails on any axiom other than the three standard ones.
- **Statements.** The Lean statements and all definitions below them were compared with the paper by independent reviewers (AI agents), two for Theorem 1.1 with the first formula and two for the other theorems. The versions for every kernel were
  added after these reviews. The statements were then fixed by checksum, and the types of the 35 theorems were compared with them by Lean.
- **Kernel.** The 358 modules of the development sources below the theorems were built from scratch in a separate copy, without an error, and Lean's `leanchecker`
  replayed all of them in the kernel, again without an error, on 24 December 2026. The files here have the same proofs. Two differ from those sources in code: `StatementBKernels` keeps
  only its definitions, and in `OhFinal` the statements of five theorems are written out. These two, `StatementBCheckChaos` and the supporting file `PositiveQMetric/S04/CompactSetsConv.lean` were replayed in the exported form.
- **Public certificate.** `scripts/verify.py` compiles [`Check.lean`](Check.lean) after the fresh build of all modules.

The library has 359 Lean files (about 42,300 lines). It uses released libraries of this repository, mainly [`NonposCharge`](../nonpositive-charge-metric/), [`PositiveQMetric`](../positive-q-metric/),
[`HigherDimLQGMetric`](../higher-dimensional-lqg-metric/), [`AlmostSureLFPP`](../almost-sure-lfpp/), [`AllChargeCovariance`](../all-charge-conformal-covariance/) and `LBMHigherDim`.

## Reproduce

```sh
lake exe cache get
lake build ThickPoints
lake env lean results/critical-thick-point-percolation/Check.lean
```
