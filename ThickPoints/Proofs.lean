import ThickPoints.JnMain

/-!
# The main theorems of "Critical percolation of thick points in every dimension at least three"

Every theorem here is proved without a hypothesis which is not in its statement. The comments compare the statements with the paper.
The proofs are joined in `JnMain.lean` from the steps in `JnInputs.lean`. The words are defined in `StatementDefs.lean`, `StatementDim.lean`, `StatementBDefs.lean`, `StatementBKernels.lean`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set Asymptotics
open PositiveQMetric
open scoped unitInterval NNReal ENNReal

namespace ThickPoints.Proofs

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### Theorem 1.1, display (1.2), the first formula -/

/-- **Theorem 1.1, the number**: `0 < α_c(d) ≤ √(2(d-1))` for `d ≥ 3`. `α_c(d)` is deterministic: it is the number `alphaC d`, defined from `d` alone. -/
theorem alphaC_bounds (hd : 3 ≤ d) : 0 < alphaC d ∧ alphaC d ≤ √(2 * ((d : ℝ) - 1)) :=
  Jn.alphaC_bounds hd

/-- **Theorem 1.1 (Critical connectivity)**, page 1. Let `d ≥ 3`. Almost surely:

(i) for every connected open `U ⊆ ℝ^d` and all `x, y ∈ U` there is a continuous `γ : [0,1] → U` from `x` to `y` with `γ((0,1)) ⊆ T_{α_c(d)}`;

(ii) for every real `α ≤ α_c(d)` (also `α ≤ 0`) the set `T_α` is dense, path connected and locally path connected (in the subspace topology), and from every point of `T_α` there is a continuous `γ : [0,∞) → T_α` with `|γ(t)| → ∞`;

(iii) for every `α > α_c(d)` the set `T_α` is totally disconnected (each connected subset has at most one point), and if it is nonempty, its covering dimension is zero. -/
theorem critical_connectivity [IsProbabilityMeasure P] (hd : 3 ≤ d) (h : Ω → Distribution d) (hh : IsLogField h P) (ρ : SmoothDensity d) : ∀ᵐ ω ∂P,
    (∀ U : Set (Space d), IsOpen U → IsConnected U → ∀ x ∈ U, ∀ y ∈ U,
      ∃ γ : Curve d, γ 0 = x ∧ γ 1 = y ∧ (∀ t, γ t ∈ U) ∧ ∀ t ∈ Ioo (0 : I) 1, γ t ∈ thick ρ (h ω) (alphaC d)) ∧
    (∀ α ≤ alphaC d,
      Dense (thick ρ (h ω) α) ∧ IsPathConnected (thick ρ (h ω) α) ∧ LocallyPathConnectedSpace (thick ρ (h ω) α) ∧
      ∀ x ∈ thick ρ (h ω) α, ∃ γ : C(ℝ≥0, Space d), γ 0 = x ∧ (∀ t, γ t ∈ thick ρ (h ω) α) ∧ Tendsto (fun t => ‖γ t‖) atTop atTop) ∧
    (∀ α > alphaC d,
      IsTotallyDisconnected (thick ρ (h ω) α) ∧ ((thick ρ (h ω) α).Nonempty → coveringDim (thick ρ (h ω) α) = 0)) :=
  Jn.critical_connectivity hd h hh ρ

/-- **"Thus the four suprema obtained by asking for a nonsingleton connected component, a nonconstant path, an unbounded connected component, or a proper path to infinity all agree. Each property holds at the common supremum"**, page 1: almost surely, for each of the four properties the set of the levels
`α ∈ ℝ` at which `T_α` has the property is `(-∞, α_c(d)]`. -/
theorem four_suprema [IsProbabilityMeasure P] (hd : 3 ≤ d) (h : Ω → Distribution d) (hh : IsLogField h P) (ρ : SmoothDensity d) : ∀ᵐ ω ∂P,
    {α | HasNonsingletonComponent (thick ρ (h ω) α)} = Iic (alphaC d) ∧
    {α | HasNonconstantPath (thick ρ (h ω) α)} = Iic (alphaC d) ∧
    {α | HasUnboundedComponent (thick ρ (h ω) α)} = Iic (alphaC d) ∧
    {α | HasPathToInfinity (thick ρ (h ω) α)} = Iic (alphaC d) :=
  Jn.four_suprema hd h hh ρ

/-- **Display (1.2)**, page 2: almost surely, for every connected open `U` and all distinct `x, y ∈ U`,
`max_{γ : x → y, γ ⊆ U} liminf_{ε ↓ 0} min_{z ∈ γ} (h ∗ ρ_ε)(z) / log(1/ε) = min {α_c(d), ℓ(x), ℓ(y)}`, and "the maximum is attained by a curve as in (i)".
The first clause is the upper bound for every curve, the second the curve which attains it. Both sides are in `[-∞,∞]`; almost surely `ℓ` is finite at every point. -/
theorem max_uniform_slope [IsProbabilityMeasure P] (hd : 3 ≤ d) (h : Ω → Distribution d) (hh : IsLogField h P) (ρ : SmoothDensity d) : ∀ᵐ ω ∂P,
    ∀ U : Set (Space d), IsOpen U → IsConnected U → ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
      (∀ γ : Curve d, γ 0 = x → γ 1 = y → (∀ t, γ t ∈ U) →
        curveSlope ρ (h ω) γ ≤ min (alphaC d : EReal) (min (slope ρ (h ω) x) (slope ρ (h ω) y))) ∧
      ∃ γ : Curve d, γ 0 = x ∧ γ 1 = y ∧ (∀ t, γ t ∈ U) ∧ (∀ t ∈ Ioo (0 : I) 1, γ t ∈ thick ρ (h ω) (alphaC d)) ∧
        curveSlope ρ (h ω) γ = min (alphaC d : EReal) (min (slope ρ (h ω) x) (slope ρ (h ω) y)) :=
  Jn.max_uniform_slope hd h hh ρ

/-- **"Even more, every continuous curve with distinct endpoints can be uniformly approximated, keeping its endpoints fixed, by curves with this property"**, page 2: almost surely, for every continuous `γ : [0,1] → ℝ^d` with `γ(0) ≠ γ(1)` and every `δ > 0` there is a continuous `γ'` with the same endpoints and
`|γ'(t) - γ(t)| < δ` for all `t`, which maps `(0,1)` into `T_{α_c(d)}` and attains the maximum in (1.2). -/
theorem approximation [IsProbabilityMeasure P] (hd : 3 ≤ d) (h : Ω → Distribution d) (hh : IsLogField h P) (ρ : SmoothDensity d) : ∀ᵐ ω ∂P,
    ∀ γ : Curve d, γ 0 ≠ γ 1 → ∀ δ > 0, ∃ γ' : Curve d, γ' 0 = γ 0 ∧ γ' 1 = γ 1 ∧ (∀ t, ‖γ' t - γ t‖ < δ) ∧
      (∀ t ∈ Ioo (0 : I) 1, γ' t ∈ thick ρ (h ω) (alphaC d)) ∧
      curveSlope ρ (h ω) γ' = min (alphaC d : EReal) (min (slope ρ (h ω) (γ 0)) (slope ρ (h ω) (γ 1))) :=
  Jn.approximation hd h hh ρ

/-- **"Thus every box of positive side lengths admits a crossing between any two opposite faces wholly in `T_{α_c(d)}`"**, page 2: almost surely, for all `a, b ∈ ℝ^d` with `a_j < b_j` for all `j`, and every direction `i`, there is a continuous curve in the closed box `∏_j [a_j, b_j]` from the face `{z_i = a_i}` to
the face `{z_i = b_i}` which lies in `T_{α_c(d)}`, endpoints included. -/
theorem box_crossings [IsProbabilityMeasure P] (hd : 3 ≤ d) (h : Ω → Distribution d) (hh : IsLogField h P) (ρ : SmoothDensity d) : ∀ᵐ ω ∂P,
    ∀ a b : Fin d → ℝ, (∀ j, a j < b j) → ∀ i : Fin d, ∃ γ : Curve d, γ 0 i = a i ∧ γ 1 i = b i ∧
      (∀ t j, γ t j ∈ Icc (a j) (b j)) ∧ ∀ t, γ t ∈ thick ρ (h ω) (alphaC d) :=
  Jn.box_crossings hd h hh ρ

/-- **"The argument also shows that every superset of `T_{α_c(d)}` is locally path connected and path connected"**, page 2: almost surely this holds for all sets `S ⊇ T_{α_c(d)}` at once, measurable or not, with the subspace topology. -/
theorem supersets [IsProbabilityMeasure P] (hd : 3 ≤ d) (h : Ω → Distribution d) (hh : IsLogField h P) (ρ : SmoothDensity d) : ∀ᵐ ω ∂P,
    ∀ S : Set (Space d), thick ρ (h ω) (alphaC d) ⊆ S → LocallyPathConnectedSpace S ∧ IsPathConnected S :=
  Jn.supersets hd h hh ρ

/-- **The first formula for the threshold**, page 2: almost surely `α_c(d) = lim_{n → ∞} (1 / (n log 2)) sup_{γ : Q_1 → ∂Q_2, γ ⊆ Q_2} min_{z ∈ γ} H_n(z)`.

`W` is a white noise on an arbitrary probability space and `H n` continuous versions of its bands `H_{0,n}`, for the normalized ball kernel. No relation between `W` and the field `h` is supposed. The formula is stated for `d ≥ 2`; in the plane it says that the limit is `α_c(2)`. (At `n = 0` Lean divides by `0`; only
`n → ∞` matters.) -/
theorem first_formula (hd : 2 ≤ d) (W : WhiteNoiseIndex d → Ω → ℝ) (hW : IsWhiteNoise P W) (H : ℕ → Space d → Ω → ℝ) (hH : IsBandSequence P W (ballKernel d) H) : ∀ᵐ ω ∂P,
    Tendsto (fun n : ℕ => 1 / (n * Real.log 2) * annularHeight fun x => H n x ω) atTop (𝓝 (alphaC d)) :=
  Jn.first_formula hd W hW H hH

/-! ### The first formula for every kernel -/

/-- **The first formula for every admissible kernel `K`**: almost surely `α_c(d) = lim_n (1 / (n log 2)) sup_{γ ∈ 𝒜} min_γ H_n`. -/
theorem first_formula_kernel {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (hd : 2 ≤ d) (K : Space d → ℝ) (hK : IsBandKernel K) (W : WhiteNoiseIndex d → Ω → ℝ) (hW : IsWhiteNoise P W)
    (H : ℕ → Space d → Ω → ℝ) (hH : IsBandSequence P W K H) : ∀ᵐ ω ∂P,
    Tendsto (fun n : ℕ => 1 / (n * Real.log 2) * annularHeight fun x => H n x ω) atTop (𝓝 (alphaC d)) :=
  Jn.first_formula_kernel hd K hK W hW H hH

/-! ### Theorems 1.2 and 11.1 -/

/-- **`α_c(2) = 0`**, Theorem 1.2 and Section 7.3, page 21 ("Planar endpoint"). -/
theorem alphaC_two : alphaC 2 = 0 :=
  Jn.alphaC_two

/-- **The planar statement behind `α_c(2) = 0`**, page 21: in the plane, almost surely for every `α > 0` the set `T_α` has no connected subset with two points, and its covering dimension is at most zero. -/
theorem planar_disconnection [IsProbabilityMeasure P] (h : Ω → Distribution 2) (hh : IsLogField h P) (ρ : SmoothDensity 2) : ∀ᵐ ω ∂P,
    ∀ α > 0, IsTotallyDisconnected (thick ρ (h ω) α) ∧ coveringDim (thick ρ (h ω) α) ≤ 0 :=
  Jn.planar_disconnection h hh ρ

/-- **Theorem 1.2, "`α_c(2) < α_c(3) < α_c(4) < ⋯`"**; with `alphaC_two`. -/
theorem alphaC_strictMono : StrictMonoOn alphaC (Ici 2) :=
  Jn.alphaC_strictMono

/-- **Theorem 1.2 (Geometry of the level sets)**, page 2. Let `d ≥ 3`. Almost surely:

* for every `0 < α ≤ α_c(d)` and every nonempty open set `U`,
  `dim_H (T_α ∩ U) = d - α²/2` (1.3), and `1 ≤ dim_top (T_α ∩ U) ≤ d - max {j : 2 ≤ j < d, α_c(j) < α}` (1.4);
* "in particular the covering dimension is one throughout the nonempty interval `(α_c(d-1), α_c(d)]`", for the sets `T_α ∩ U`, and so for `T_α` itself (`U = ℝ^d`);
* "the union of all positive levels has covering dimension at most `d - 2`";
* "every nonempty open set contains a simple closed curve in `T_{α_c(d)}`": the image of an injective continuous map of the circle.

In (1.3) `ofReal` cuts off negative numbers; `d - α²/2 ≥ 1` here, since `α_c(d)² ≤ 2(d-1)`. The subtractions `d - sectionDim d α` and `d - 2` of natural numbers are not cut off: `sectionDim d α < d` and `2 < d`. -/
theorem geometry_of_level_sets [IsProbabilityMeasure P] (hd : 3 ≤ d) (h : Ω → Distribution d) (hh : IsLogField h P) (ρ : SmoothDensity d) : ∀ᵐ ω ∂P,
    (∀ α, 0 < α → α ≤ alphaC d → ∀ U : Set (Space d), IsOpen U → U.Nonempty →
      dimH (thick ρ (h ω) α ∩ U) = ENNReal.ofReal (d - α ^ 2 / 2) ∧
      1 ≤ coveringDim ↥(thick ρ (h ω) α ∩ U) ∧ coveringDim ↥(thick ρ (h ω) α ∩ U) ≤ ((d - sectionDim d α : ℕ) : WithBot ℕ∞)) ∧
    (∀ α ∈ Ioc (alphaC (d - 1)) (alphaC d), ∀ U : Set (Space d), IsOpen U → U.Nonempty → coveringDim ↥(thick ρ (h ω) α ∩ U) = 1) ∧
    coveringDim ↥(⋃ α ∈ Ioi (0 : ℝ), thick ρ (h ω) α) ≤ ((d - 2 : ℕ) : WithBot ℕ∞) ∧
    ∀ U : Set (Space d), IsOpen U → U.Nonempty → ∃ γ : C(Circle, Space d), Function.Injective γ ∧ ∀ s, γ s ∈ thick ρ (h ω) (alphaC d) ∩ U :=
  Jn.geometry_of_level_sets hd h hh ρ

/-- **"The upper bound `d - 2` rules out a topologically embedded `(d-1)`-disk at every positive level"**, page 2: almost surely, for every `α > 0` there is no injective continuous map of the closed unit ball of `ℝ^{d-1}` into `ℝ^d` with values in `T_α`. (The ball is compact, so an injective continuous map is an embedding.) -/
theorem no_embedded_disk [IsProbabilityMeasure P] (hd : 3 ≤ d) (h : Ω → Distribution d) (hh : IsLogField h P) (ρ : SmoothDensity d) : ∀ᵐ ω ∂P,
    ∀ α > 0, ¬ ∃ f : C(Metric.closedBall (0 : Space (d - 1)) 1, Space d), Function.Injective f ∧ ∀ v, f v ∈ thick ρ (h ω) α :=
  Jn.no_embedded_disk hd h hh ρ

/-- **Theorem 12.1 (Strict comparison)**, (12.1), page 32: `α_c(d) > α_c(d-1)` for every `d ≥ 3`. -/
theorem strict_comparison (hd : 3 ≤ d) : alphaC (d - 1) < alphaC d :=
  Jn.strict_comparison hd

/-- **Theorem 12.1, the last sentence**: "in particular `dim_top (T_{α_c(d)} ∩ U) = 1` almost surely for every nonempty open `U ⊆ ℝ^d`", for all `U` on one event. -/
theorem critical_dimension_one [IsProbabilityMeasure P] (hd : 3 ≤ d) (h : Ω → Distribution d) (hh : IsLogField h P) (ρ : SmoothDensity d) : ∀ᵐ ω ∂P,
    ∀ U : Set (Space d), IsOpen U → U.Nonempty → coveringDim ↥(thick ρ (h ω) (alphaC d) ∩ U) = 1 :=
  Jn.critical_dimension_one hd h hh ρ

/-- **Theorem 11.1 (Graphs in thick sets)**, page 30. There are absolute constants `c₀, c₁ > 0` (chosen before `d`, `k`, the field and `ρ`) such that for all `d`, all fields `h` on `ℝ^d` and all `ρ`:

* for `1 ≤ k ≤ c₀ d`, almost surely every nonempty open `U ⊆ ℝ^d` contains the graph `{(v, f(v)) : v ∈ Q}` of a continuous function `f : Q → ℝ^{d-k}` over a closed cube `Q = ∏_{i ≤ k} [a_i, a_i + r]` of side `r > 0`, and the graph lies entirely in `T_{c₁√d}`;
* "thus for every such open set `U`": if `c₀ d ≥ 1`, almost surely `dim_top (T_α ∩ U) ≥ ⌊c₀ d⌋` for all nonempty open `U` and all `0 < α ≤ c₁√d`.

`c₀ < 1` is added, since then `k < d`, so `graphPoint v (f v)` is the point `(v, f(v))` of `ℝ^k × ℝ^{d-k}`. No lower bound on `d` is needed: there is no `k` if `d < 1/c₀`. The function `f` is given on `ℝ^k` and is continuous on `Q`; its values outside `Q` play no role. -/
theorem graphs_in_thick_sets : ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ c₀ < 1 ∧ 0 < c₁ ∧
    ∀ (d : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d) (_ : IsLogField h P) (ρ : SmoothDensity d),
      (∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ c₀ * d → ∀ᵐ ω ∂P, ∀ U : Set (Space d), IsOpen U → U.Nonempty →
        ∃ (a : Fin k → ℝ) (r : ℝ) (f : (Fin k → ℝ) → Fin (d - k) → ℝ), 0 < r ∧ ContinuousOn f (Icc a fun i => a i + r) ∧
          ∀ v ∈ Icc a fun i => a i + r, graphPoint v (f v) ∈ thick ρ (h ω) (c₁ * √d) ∩ U) ∧
      (1 ≤ c₀ * d → ∀ᵐ ω ∂P, ∀ U : Set (Space d), IsOpen U → U.Nonempty → ∀ α, 0 < α → α ≤ c₁ * √d →
        ((⌊c₀ * d⌋₊ : ℕ) : WithBot ℕ∞) ≤ coveringDim ↥(thick ρ (h ω) α ∩ U)) :=
  Jn.graphs_in_thick_sets

/-- **"In particular `α_c(d)` has order `√d` as `d → ∞`"**, page 2: `α_c(d)/√d` is bounded above and below by positive constants for all large `d`. -/
theorem alphaC_order : alphaC =Θ[atTop] fun d : ℕ => √d :=
  Jn.alphaC_order

/-! ### Negative levels in the plane -/

/-- In the plane, almost surely, for every `α < 0` the thick set of level `α` has a nonsingleton connected component. -/
theorem planar_negative_levels [IsProbabilityMeasure P] (h : Ω → Distribution 2) (hh : IsLogField h P) (ρ : SmoothDensity 2) : ∀ᵐ ω ∂P,
    ∀ α < 0, HasNonsingletonComponent (thick ρ (h ω) α) :=
  Jn.planar_negative_levels h hh ρ

/-! ### Theorem 10.1, Corollaries 9.1 and 9.2 -/

/-- **Theorem 10.1(i), the exponent exists**: for `d ≥ 3` and `ξ > 0` there is exactly one number `Q` such that the median distances between disjoint compact sets with nonempty interiors are `2^{(-1+ξQ)n+o(n)}`; so it is `Q̃_d(ξ) = lfppExponent d ξ`. -/
theorem lfppExponent_spec (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) : IsLFPPExponent d ξ (lfppExponent d ξ) ∧ ∀ Q, IsLFPPExponent d ξ Q → Q = lfppExponent d ξ :=
  Jn.lfppExponent_spec hd hξ

/-- **Theorem 10.1(i), the limits.** Let `a^ξ = -Q̃_d(ξ)`.
1. `A_n^ξ / t_n → a^ξ` almost surely, `A_n^ξ = J_n(H_n, 𝒜)`, `𝒜` the paths in `Q_2` from `Q_1` to `∂Q_2`;
2. `a_n^ξ / t_n → a^ξ` for all medians `a_n^ξ` of `A_n^ξ`;
3. "for every fixed pair of disjoint compact sets with nonempty interiors the same limit holds for `J_n` between the sets", almost surely and for the medians. -/
theorem distance_exponents (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (W : WhiteNoiseIndex d → Ω → ℝ) (hW : IsWhiteNoise P W) (H : ℕ → Space d → Ω → ℝ) (hH : IsBandSequence P W (ballKernel d) H) :
    (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => passageHeight ξ n (fun z => H n z ω) (crossings d) / bandTime n) atTop (𝓝 (-lfppExponent d ξ))) ∧
    (∀ a : ℕ → ℝ, (∀ n, IsMedian P (fun ω => passageHeight ξ n (fun z => H n z ω) (crossings d)) (a n)) → Tendsto (fun n : ℕ => a n / bandTime n) atTop (𝓝 (-lfppExponent d ξ))) ∧
    ∀ A B : Set (Space d), IsCompact A → IsCompact B → Disjoint A B → (interior A).Nonempty → (interior B).Nonempty →
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => passageHeight ξ n (fun z => H n z ω) (pathsBetween A B univ) / bandTime n) atTop (𝓝 (-lfppExponent d ξ))) ∧
      ∀ a : ℕ → ℝ, (∀ n, IsMedian P (fun ω => passageHeight ξ n (fun z => H n z ω) (pathsBetween A B univ)) (a n)) → Tendsto (fun n : ℕ => a n / bandTime n) atTop (𝓝 (-lfppExponent d ξ)) :=
  Jn.distance_exponents hd hξ W hW H hH

/-- **(10.1)**: `0 ≤ α_c(d) + Q̃_d(ξ) ≤ d/ξ` for every `ξ > 0`. (The first part of (10.1), `Q̃_d(ξ) = -a^ξ`, is `distance_exponents`.) -/
theorem alphaC_add_lfppExponent (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) : 0 ≤ alphaC d + lfppExponent d ξ ∧ alphaC d + lfppExponent d ξ ≤ d / ξ :=
  Jn.alphaC_add_lfppExponent hd hξ

/-- **The second formula for the threshold**, pages 2 and 27: `α_c(d) = -lim_{ξ → ∞} Q̃_d(ξ)`. -/
theorem second_formula (hd : 3 ≤ d) : Tendsto (fun ξ : ℝ => -lfppExponent d ξ) atTop (𝓝 (alphaC d)) :=
  Jn.second_formula hd

/-- **Theorem 10.1(ii), (10.2).** Let `x ≠ y` be fixed points of a connected open set `U`, and `D_n^β(x,y;U)` the infimum over the paths from `x` to `y` in `U` of the lengths for the field `H_n + β (C_n(·,x) + C_n(·,y))`. Almost surely, simultaneously for all `β ∈ ℝ`,
`log D_n^β(x,y;U) / t_n → -1 - ξ min{a^ξ, β}`, `a^ξ = -Q̃_d(ξ)`. The distances are in `(0,∞)`, so `toReal` and `log` have no default values here. -/
theorem point_to_point (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (W : WhiteNoiseIndex d → Ω → ℝ) (hW : IsWhiteNoise P W) (H : ℕ → Space d → Ω → ℝ) (hH : IsBandSequence P W (ballKernel d) H)
    {U : Set (Space d)} (hU : IsOpen U) (hUc : IsConnected U) {x y : Space d} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) : ∀ᵐ ω ∂P,
    ∀ β : ℝ, Tendsto (fun n : ℕ => Real.log (passageDist ξ (fun z => H n z ω + β * insertion n x y z) (pathsBetween {x} {y} U)).toReal / bandTime n) atTop
      (𝓝 (-1 - ξ * min (-lfppExponent d ξ) β)) :=
  Jn.point_to_point hd hξ W hW H hH hU hUc hx hy hxy

/-- **Theorem 10.1(ii), the last sentence**: "the point-to-point exponent, in the same convention as `Q̃_d`, is `Q_d(ξ) = max{Q̃_d(ξ), 0}`": all medians `m_n` of the distance from `x` to `y` in `U` for the field `H_n` satisfy `m_n = 2^{(-1 + ξ max{Q̃_d(ξ), 0}) n + o(n)}`. -/
theorem point_to_point_exponent (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (W : WhiteNoiseIndex d → Ω → ℝ) (hW : IsWhiteNoise P W) (H : ℕ → Space d → Ω → ℝ) (hH : IsBandSequence P W (ballKernel d) H)
    {U : Set (Space d)} (hU : IsOpen U) (hUc : IsConnected U) {x y : Space d} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y)
    (m : ℕ → ℝ) (hm : ∀ n, IsMedian P (fun ω => (passageDist ξ (fun z => H n z ω) (pathsBetween {x} {y} U)).toReal) (m n)) :
    Tendsto (fun n : ℕ => Real.logb 2 (m n) / n) atTop (𝓝 (-1 + ξ * max (lfppExponent d ξ) 0)) :=
  Jn.point_to_point_exponent hd hξ W hW H hH hU hUc hx hy hxy m hm

/-- **Corollary 9.1, (9.1).** Almost surely, simultaneously for all connected open `U`, all distinct `x, y ∈ U` and all `β ≥ 0`,
`liminf_{j → ∞} B_j(β;x,y,U) / t_j = min{α_c(d), ℓ(x) + β, ℓ(y) + β}`, with `ℓ(x) = liminf_j H_j(x)/t_j`.
"The right side is attained as a uniform lower slope along a single fixed curve": there is one curve `γ` from `x` to `y` in `U`, the same for all `j` and all `β ≥ 0`, with `liminf_j min_{z ∈ γ} {H_j(z) + β (C_j(z,x) + C_j(z,y))} / t_j` equal to the right side.
Both sides are in `[-∞,∞]`; almost surely `ℓ` is finite everywhere. -/
theorem endpoint_strengths (hd : 3 ≤ d) (W : WhiteNoiseIndex d → Ω → ℝ) (hW : IsWhiteNoise P W) (H : ℕ → Space d → Ω → ℝ) (hH : IsBandSequence P W (ballKernel d) H) : ∀ᵐ ω ∂P,
    ∀ U : Set (Space d), IsOpen U → IsConnected U → ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
      (∀ β : ℝ, 0 ≤ β → liminf (fun j : ℕ => ((insertedHeight β x y U j (fun z => H j z ω) / bandTime j : ℝ) : EReal)) atTop =
        min (alphaC d : EReal) (min (bandSlope (fun j z => H j z ω) x + β) (bandSlope (fun j z => H j z ω) y + β))) ∧
      ∃ γ ∈ pathsBetween {x} {y} U, ∀ β : ℝ, 0 ≤ β → bandCurveSlope (fun j z => H j z ω + β * insertion j x y z) γ =
        min (alphaC d : EReal) (min (bandSlope (fun j z => H j z ω) x + β) (bandSlope (fun j z => H j z ω) y + β)) :=
  Jn.endpoint_strengths hd W hW H hH

/-- **Corollary 9.1, (9.2).** For each fixed pair `x ≠ y`, almost surely, simultaneously for all real `β` and all connected open `U` containing `x` and `y`, `B_j(β;x,y,U) / t_j → min{α_c(d), β}`. -/
theorem endpoint_strengths_fixed (hd : 3 ≤ d) (W : WhiteNoiseIndex d → Ω → ℝ) (hW : IsWhiteNoise P W) (H : ℕ → Space d → Ω → ℝ) (hH : IsBandSequence P W (ballKernel d) H) {x y : Space d} (hxy : x ≠ y) : ∀ᵐ ω ∂P,
    ∀ β : ℝ, ∀ U : Set (Space d), IsOpen U → IsConnected U → x ∈ U → y ∈ U →
      Tendsto (fun j : ℕ => insertedHeight β x y U j (fun z => H j z ω) / bandTime j) atTop (𝓝 (min (alphaC d) β)) :=
  Jn.endpoint_strengths_fixed hd W hW H hH hxy

/-- **Corollary 9.2.** Let `0 < b < √(2d)` be fixed, `M` the Gaussian multiplicative chaos of parameter `b` of the field `h`, and `T = T_{min(α_c(d), b)}`. Almost surely:
* `T` is dense and path connected, and "carries the full mass": `M(ℝ^d ∖ T) = 0`;
* "almost every point for this measure belongs to a single class under connection by paths with uniform lower slope at least `min(α_c(d), b)`": there is a set `S` with `M(ℝ^d ∖ S) = 0` such that any two points of `S` are joined by a curve `γ` with `liminf_{ε ↓ 0} min_{z ∈ γ} (h ∗ ρ_ε)(z)/log(1/ε) ≥ min(α_c(d), b)`.
`M(ℝ^d ∖ S) = 0` is meant for the outer measure, so no measurability of `T` or `S` has to be known. -/
theorem typical_chaos_points [IsProbabilityMeasure P] (hd : 3 ≤ d) {b : ℝ} (hb : 0 < b) (hb' : b < √(2 * d)) (h : Ω → Distribution d) (hh : IsLogField h P) (ρ : SmoothDensity d) (M : Ω → Measure (Space d)) (hM : IsChaos P b h M) : ∀ᵐ ω ∂P,
    (Dense (thick ρ (h ω) (min (alphaC d) b)) ∧ IsPathConnected (thick ρ (h ω) (min (alphaC d) b)) ∧ M ω (thick ρ (h ω) (min (alphaC d) b))ᶜ = 0) ∧
    ∃ S : Set (Space d), M ω Sᶜ = 0 ∧ ∀ x ∈ S, ∀ y ∈ S, ∃ γ : Curve d, γ 0 = x ∧ γ 1 = y ∧ ((min (alphaC d) b : ℝ) : EReal) ≤ curveSlope ρ (h ω) γ :=
  Jn.typical_chaos_points hd hb hb' h hh ρ M hM

/-- **Lemma 2.2, as used on page 5**: every white noise carries a log-correlated field `h` ("there is a realization of `h`") such that almost surely, for every `x` at once, the lower slope `ℓ(x)` of `h` is `liminf_n H_n(x)/t_n`. So `bandSlope` in Corollary 9.1 is the `ℓ` of page 2. -/
theorem exists_field_of_bands (hd : 2 ≤ d) (W : WhiteNoiseIndex d → Ω → ℝ) (hW : IsWhiteNoise P W) (H : ℕ → Space d → Ω → ℝ) (hH : IsBandSequence P W (ballKernel d) H) :
    ∃ h : Ω → Distribution d, IsLogField h P ∧ ∀ ρ : SmoothDensity d, ∀ᵐ ω ∂P, ∀ x, slope ρ (h ω) x = bandSlope (fun n z => H n z ω) x :=
  Jn.exists_field_of_bands hd W hW H hH

/-- **`Q̃_d(ξ)` is the set-to-set charge of the libraries** on the metrics of every charge, for every smooth kernel `K` of the library. There the weight is `e^{ξ H}`; since `-H` has the law of `H`, the exponent is the same. Not a statement of the paper; it says that both speak of the same number. -/
theorem lfppExponent_eq_setCharge (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (K : NoiseKernel d) : lfppExponent d ξ = AllChargeCovariance.setCharge K ξ :=
  Jn.lfppExponent_eq_setCharge hd hξ K

/-! ### Theorem 10.1 and Corollary 9.1 for every kernel -/

/-- Theorem 10.1(i) for every admissible `K`. -/
theorem distance_exponents_kernel (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (K : Space d → ℝ) (hK : IsBandKernel K) (W : WhiteNoiseIndex d → Ω → ℝ) (hW : IsWhiteNoise P W)
    (H : ℕ → Space d → Ω → ℝ) (hH : IsBandSequence P W K H) :
    (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => passageHeight ξ n (fun z => H n z ω) (crossings d) / bandTime n) atTop (𝓝 (-lfppExponent d ξ))) ∧
    (∀ a : ℕ → ℝ, (∀ n, IsMedian P (fun ω => passageHeight ξ n (fun z => H n z ω) (crossings d)) (a n)) → Tendsto (fun n : ℕ => a n / bandTime n) atTop (𝓝 (-lfppExponent d ξ))) ∧
    ∀ A B : Set (Space d), IsCompact A → IsCompact B → Disjoint A B → (interior A).Nonempty → (interior B).Nonempty →
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => passageHeight ξ n (fun z => H n z ω) (pathsBetween A B univ) / bandTime n) atTop (𝓝 (-lfppExponent d ξ))) ∧
      (∀ a : ℕ → ℝ, (∀ n, IsMedian P (fun ω => passageHeight ξ n (fun z => H n z ω) (pathsBetween A B univ)) (a n)) → Tendsto (fun n : ℕ => a n / bandTime n) atTop (𝓝 (-lfppExponent d ξ))) ∧
      ∀ m : ℕ → ℝ, (∀ n, IsMedian P (fun ω => (passageDist ξ (fun z => H n z ω) (pathsBetween A B univ)).toReal) (m n)) →
        Tendsto (fun n : ℕ => Real.logb 2 (m n) / n) atTop (𝓝 (-1 + ξ * lfppExponent d ξ)) :=
  Jn.distance_exponents_kernel hd hξ K hK W hW H hH

/-- Theorem 10.1(ii), (10.2), for every admissible `K`. -/
theorem point_to_point_kernel (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (K : Space d → ℝ) (hK : IsBandKernel K) (W : WhiteNoiseIndex d → Ω → ℝ) (hW : IsWhiteNoise P W)
    (H : ℕ → Space d → Ω → ℝ) (hH : IsBandSequence P W K H)
    {U : Set (Space d)} (hU : IsOpen U) (hUc : IsConnected U) {x y : Space d} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) :
    (∀ᵐ ω ∂P, ∀ β : ℝ, Tendsto (fun n : ℕ => Real.log (passageDist ξ (fun z => H n z ω + β * insertionK K n x y z) (pathsBetween {x} {y} U)).toReal / bandTime n) atTop
      (𝓝 (-1 - ξ * min (-lfppExponent d ξ) β))) ∧
    ∀ m : ℕ → ℝ, (∀ n, IsMedian P (fun ω => (passageDist ξ (fun z => H n z ω) (pathsBetween {x} {y} U)).toReal) (m n)) →
      Tendsto (fun n : ℕ => Real.logb 2 (m n) / n) atTop (𝓝 (-1 + ξ * max (lfppExponent d ξ) 0)) :=
  Jn.point_to_point_kernel hd hξ K hK W hW H hH hU hUc hx hy hxy

/-- Corollary 9.1, (9.1), for every admissible `K`. -/
theorem endpoint_strengths_kernel (hd : 3 ≤ d) (K : Space d → ℝ) (hK : IsBandKernel K) (W : WhiteNoiseIndex d → Ω → ℝ) (hW : IsWhiteNoise P W)
    (H : ℕ → Space d → Ω → ℝ) (hH : IsBandSequence P W K H) : ∀ᵐ ω ∂P,
    ∀ U : Set (Space d), IsOpen U → IsConnected U → ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
      (∀ β : ℝ, 0 ≤ β → liminf (fun j : ℕ => ((insertedHeightK K β x y U j (fun z => H j z ω) / bandTime j : ℝ) : EReal)) atTop =
        min (alphaC d : EReal) (min (bandSlope (fun j z => H j z ω) x + β) (bandSlope (fun j z => H j z ω) y + β))) ∧
      ∃ γ ∈ pathsBetween {x} {y} U, ∀ β : ℝ, 0 ≤ β → bandCurveSlope (fun j z => H j z ω + β * insertionK K j x y z) γ =
        min (alphaC d : EReal) (min (bandSlope (fun j z => H j z ω) x + β) (bandSlope (fun j z => H j z ω) y + β)) :=
  Jn.endpoint_strengths_kernel hd K hK W hW H hH

/-- Corollary 9.1, (9.2), for every admissible `K`. -/
theorem endpoint_strengths_fixed_kernel (hd : 3 ≤ d) (K : Space d → ℝ) (hK : IsBandKernel K) (W : WhiteNoiseIndex d → Ω → ℝ) (hW : IsWhiteNoise P W)
    (H : ℕ → Space d → Ω → ℝ) (hH : IsBandSequence P W K H) {x y : Space d} (hxy : x ≠ y) : ∀ᵐ ω ∂P,
    ∀ β : ℝ, ∀ U : Set (Space d), IsOpen U → IsConnected U → x ∈ U → y ∈ U →
      Tendsto (fun j : ℕ => insertedHeightK K β x y U j (fun z => H j z ω) / bandTime j) atTop (𝓝 (min (alphaC d) β)) :=
  Jn.endpoint_strengths_fixed_kernel hd K hK W hW H hH hxy

/-- The `ℓ` of Corollary 9.1 is the `ℓ` of page 2 (Lemma 2.2), for every admissible `K`. -/
theorem exists_field_of_bands_kernel (hd : 2 ≤ d) (K : Space d → ℝ) (hK : IsBandKernel K) (W : WhiteNoiseIndex d → Ω → ℝ) (hW : IsWhiteNoise P W)
    (H : ℕ → Space d → Ω → ℝ) (hH : IsBandSequence P W K H) :
    ∃ h : Ω → Distribution d, IsLogField h P ∧ ∀ ρ : SmoothDensity d, ∀ᵐ ω ∂P, ∀ x, slope ρ (h ω) x = bandSlope (fun n z => H n z ω) x :=
  Jn.exists_field_of_bands_kernel hd K hK W hW H hH

end ThickPoints.Proofs
