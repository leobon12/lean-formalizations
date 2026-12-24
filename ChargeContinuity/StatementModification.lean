import ChargeContinuity.StatementAssignment

/-!
# The normalization (N) and the continuous modification (the paper, pages 1, 3, 42 to 44)

| paper | Lean |
|---|---|
| `C_r = [-r,r]^d`, `∂C_r` | `cube d r`, `frontier (cube d r)` |
| `ρ = 1/(200√d)` | `rho d` |
| `T(D) = D(C_ρ, ∂C_{2ρ})`, "the infimum over endpoint pairs" | `shellCrossing D` |
| lower median `inf{a : P(Y ≤ a) ≥ 1/2}` | `lowerMedian P Y` |
| (N): `Med T(D^h_ψ) = 1` | `IsNormalized D` |
| (L) and (R) | `LscConverges` |
| "`(0,∞) ∋ ψ ↦ D̂_ψ` is continuous in the lsc topology" | `LscContinuous` |
| "a modification `D̂`, jointly measurable in `(h,ψ)`, such that on one event of probability one ..." | `IsContinuousModification D Dhat` |
| `ᾱ_h(x) = limsup h_k(x)/(k log 2)`, page 42 | `upperThickness φ h x` |
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric AllChargeCovariance StrongConfluence
open scoped Distributions ENNReal

namespace ChargeContinuity

/-! ### The normalization (N) -/

/-- The closed cube `C_r = [-r,r]^d`. -/
def cube (d : ℕ) (r : ℝ) : Set (Space d) := {x | ∀ i, |x i| ≤ r}

/-- `ρ = 1/(200√d)`. -/
def rho (d : ℕ) : ℝ := 1 / (200 * √d)

variable {d : ℕ}

/-- **`T(D) = D(C_ρ, ∂C_{2ρ})`**: the infimum of `D(x,y)` over `x ∈ C_ρ` and `y ∈ ∂C_{2ρ}`. The distance is the one of the whole space; both sets are nonempty for `d ≥ 1`. -/
def shellCrossing (D : LSCMetric (Space d)) : ℝ≥0∞ := ⨅ x ∈ cube d (rho d), ⨅ y ∈ frontier (cube d (2 * rho d)), D (x, y)

/-- **The lower median** `inf{a : P(Y ≤ a) ≥ 1/2}` (page 3) of a random variable with values in `[0,∞]`. The set of all such `a ∈ [0,∞]` contains `∞`, so it is not empty, and the infimum is attained (`ST.lowerMedian_spec`). -/
def lowerMedian {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ≥0∞) : ℝ≥0∞ := sInf {a | 1 / 2 ≤ P {ω | Y ω ≤ a}}

/-- **The normalization (N)**: `Med T(D_h) = 1` for the field `h` pinned on the unit sphere. The law of `h` is unique, so it does not matter on which probability space `h` lives. -/
def IsNormalized (D : Distr d → LSCMetric (Space d)) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distr d), IsSpherePinnedField h P → lowerMedian P (fun ω => shellCrossing (D (h ω))) = 1

/-! ### Convergence and continuity in the lsc topology -/

/-- **Convergence `D_n → D` in the lsc topology**, by the two conditions on page 1. This is convergence of the closed epigraphs, i.e. convergence in the topology of `LSCMetric` (`ST.lscConverges_iff`). -/
structure LscConverges (Dn : ℕ → LSCMetric (Space d)) (D : LSCMetric (Space d)) : Prop where
  /-- (L): `D(x,y) ≤ liminf D_n(x_n,y_n)` whenever `(x_n,y_n) → (x,y)` -/
  lower : ∀ (x y : Space d) (xn yn : ℕ → Space d), Tendsto xn atTop (𝓝 x) → Tendsto yn atTop (𝓝 y) → D (x, y) ≤ liminf (fun n => Dn n (xn n, yn n)) atTop
  /-- (R): `D(x,y) = lim D_n(x_n,y_n)` for some `(x_n,y_n) → (x,y)`, for each `(x,y)`; also if `D(x,y) = ∞` -/
  recovery : ∀ x y : Space d, ∃ xn yn : ℕ → Space d, Tendsto xn atTop (𝓝 x) ∧ Tendsto yn atTop (𝓝 y) ∧ Tendsto (fun n => Dn n (xn n, yn n)) atTop (𝓝 (D (x, y)))

/-- **`(0,∞) ∋ ψ ↦ M_ψ` is continuous in the lsc topology**: `M_{ψ_n} → M_ψ` for every sequence `ψ_n → ψ` in `(0,∞)`. The values `M_ψ` for `ψ ≤ 0` do not occur. Equivalent to continuity on `(0,∞)` for the topology of `LSCMetric` (`ST.lscContinuous_iff`). -/
def LscContinuous (M : ℝ → LSCMetric (Space d)) : Prop :=
  ∀ (ψn : ℕ → ℝ) (ψ : ℝ), (∀ n, 0 < ψn n) → 0 < ψ → Tendsto ψn atTop (𝓝 ψ) → LscConverges (fun n => M (ψn n)) (M ψ)

/-- **`D̂` is a continuous modification of the family `ψ ↦ D_ψ`, `ψ > 0`** (Main theorem). `D ψ g` is the metric at the parameter `ψ` for the field `g`; `Dhat g ψ` is the modification. Nothing is assumed about the dependence of `D ψ` on `ψ`. The values at `ψ ≤ 0` do not occur.

`Dhat` is one function of the field and the parameter, the same for all probability spaces, and uses no further randomness. For every `g` and `ψ` its value is a separating, symmetric, lower semicontinuous extended metric: this is the type `LSCMetric`. -/
structure IsContinuousModification (D : ℝ → Distr d → LSCMetric (Space d)) (Dhat : Distr d → ℝ → LSCMetric (Space d)) : Prop where
  /-- "jointly measurable in `(h,ψ)`", `ψ ∈ (0,∞)`: for the product of the `σ`-algebra of the pairings with the Borel `σ`-algebra of `(0,∞)`, and the Borel `σ`-algebra of the epigraph topology on the values. No completion is needed. -/
  measurable : Measurable[(AllChargeCovariance.cylinder ⊤).prod inferInstance] fun p : Distr d × Ioi (0 : ℝ) => Dhat p.1 p.2
  /-- "For each fixed deterministic `ψ`, `D̂_ψ^h = D_ψ^h` almost surely on all pairs." -/
  modification : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distr d), IsSpherePinnedField h P → ∀ ψ : ℝ, 0 < ψ → ∀ᵐ ω ∂P, ∀ x y : Space d, Dhat (h ω) ψ (x, y) = D ψ (h ω) (x, y)
  /-- "on one event of probability one every value is a ... length metric": the event does not depend on `ψ`. -/
  length : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distr d), IsSpherePinnedField h P → ∀ᵐ ω ∂P, ∀ ψ : ℝ, 0 < ψ → (Dhat (h ω) ψ).toExtMetric.IsLength
  /-- "length metric" with the paths of page 3 ("A path ... is Euclidean continuous"): on one event, for every `ψ`, the `D̂_ψ`-continuous curves of finite length are Euclidean continuous. Without this clause, `length` would admit paths which jump in `ℝ^d`. -/
  curves : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distr d), IsSpherePinnedField h P → ∀ᵐ ω ∂P, ∀ ψ : ℝ, 0 < ψ → ∀ (γ : ℝ → Space d) (a b : ℝ),
    (Dhat (h ω) ψ).toExtMetric.IsCurve γ a b → (Dhat (h ω) ψ).toExtMetric.len γ a b ≠ ∞ → ContinuousOn γ (Icc a b)
  /-- "and `(0,∞) ∋ ψ ↦ D̂_ψ^h` is continuous in the lsc topology": almost surely (L) and (R) hold for all sequences `ψ_n → ψ > 0` and all points. "The parameters and endpoints may be chosen after observing `h`." -/
  continuous : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distr d), IsSpherePinnedField h P → ∀ᵐ ω ∂P, LscContinuous (Dhat (h ω))

/-! ### The points at which the values are continuous -/

/-- **`h_k(x)`**, the average of `h` at `x` at radius `2^{-k}` (page 5): `h_k(x) = ⟨h(x + 2^{-k}·), φ⟩` for a fixed smooth probability density `φ`. -/
def smoothAvg (φ : PinDensity (Space d)) (h : Distr d) (k : ℕ) (x : Space d) : ℝ := similar (r := (2 : ℝ)⁻¹ ^ k) (by positivity) x h φ.toFun

/-- **`ᾱ_h(x) = limsup_{k → ∞} h_k(x) / (k log 2)`** (page 42), in `[-∞,∞]`, so that the upper limit always exists. The term `k = 0`, where Lean divides by `0`, has no influence. -/
def upperThickness (φ : PinDensity (Space d)) (h : Distr d) (x : Space d) : EReal := limsup (fun k : ℕ => ((smoothAvg φ h k x / (k * Real.log 2) : ℝ) : EReal)) atTop

end ChargeContinuity
