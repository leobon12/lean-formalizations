import ThickPoints.StatementDefs
import ThickPoints.StatementDim
import HigherDimLQGMetric.Metric.WeightedLength
import LBMHigherDim.Frozen.IsGMCOf

/-!
# More words: sections, graphs, medians, lengths, insertions, chaos (paper.pdf, pages 2, 24, 27, 30)

The field, `T_α`, `ℓ`, `α_c(d)`, the bands and the curves are defined in `StatementDefs.lean`, the covering dimension in `StatementDim.lean`.

| paper | Lean |
|---|---|
| `max {j : 2 ≤ j < d, α_c(j) < α}`, (1.4) | `sectionDim d α` |
| the point `(v, w) ∈ ℝ^k × ℝ^{d-k} = ℝ^d`, "graph over a cube" | `graphPoint v w` |
| `t_n = n log 2` | `bandTime n` |
| "`m` is a median of `X`" | `IsMedian P X m` |
| the paths from `A` to `B` in `U` | `pathsBetween A B U` |
| `L_ξ(f,P) = ∫_P e^{-ξ f(z)} \|dz\|`, page 27 | `passageLength ξ f P`, in `[0,∞]` |
| the infimum of `L_ξ(f, ·)` over a path family `Γ` | `passageDist ξ f Γ`, in `[0,∞]` |
| `J_n(f, Γ) = sup_{P ∈ Γ} -ξ^{-1} log(2^n L_ξ(f,P))` | `passageHeight ξ n f Γ` |
| `Q̃_d(ξ)`: "median distances have order `2^{(-1+ξQ̃_d(ξ))n+o(n)}`" | `IsLFPPExponent d ξ Q`; `lfppExponent d ξ` |
| `V_n(z) = C_n(z,x) + C_n(z,y)`, the insertions at `x` and `y` | `insertion n x y z` |
| `B_j(β;x,y,U)`, page 24 | `insertedHeight β x y U j f` |
| `ℓ(x) = liminf H_n(x)/t_n`; the uniform lower slope of `f_n` along `P` | `bandSlope H x`; `bandCurveSlope f P` |
| "subcritical Gaussian multiplicative chaos of parameter `b`" | `M` with `IsChaos P b h M` |
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric
open scoped unitInterval ENNReal

namespace ThickPoints

variable {d : ℕ}

/-! ### Sections and graphs -/

/-- **`max {j : 2 ≤ j < d, α_c(j) < α}`** in (1.4). For `d ≥ 3` and `α > 0` the set contains `2`, since `α_c(2) = 0`, and it is finite, so this is a maximum (`ST2.sectionDim_mem`). (For the empty set Lean's value is `0`, and (1.4) would only say that the dimension is at most `d`.) -/
def sectionDim (d : ℕ) (α : ℝ) : ℕ := sSup {j : ℕ | 2 ≤ j ∧ j < d ∧ alphaC j < α}

/-- **The point `(v, w)` of `ℝ^d = ℝ^k × ℝ^{d-k}`**: the first `k` coordinates are those of `v`, the last `d - k` those of `w`. Used for `k ≤ d`. -/
def graphPoint {k : ℕ} (v : Fin k → ℝ) (w : Fin (d - k) → ℝ) : Space d :=
  WithLp.toLp 2 fun i => if h : i.1 < k then v ⟨i.1, h⟩ else w ⟨i.1 - k, by omega⟩

/-! ### Times and medians -/

/-- `t_n = n log 2`, page 3. -/
def bandTime (n : ℕ) : ℝ := n * Real.log 2

/-- **`m` is a median of `X`**: `P(X ≤ m) ≥ 1/2` and `P(X ≥ m) ≥ 1/2`. The theorems are stated for every choice of the medians. -/
def IsMedian {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (m : ℝ) : Prop := 2⁻¹ ≤ P {ω | X ω ≤ m} ∧ 2⁻¹ ≤ P {ω | m ≤ X ω}

/-! ### First passage percolation, page 27 -/

/-- The continuous paths `P : [0,1] → U` with `P(0) ∈ A` and `P(1) ∈ B`. -/
def pathsBetween (A B U : Set (Space d)) : Set (Curve d) := {P | P 0 ∈ A ∧ P 1 ∈ B ∧ ∀ t, P t ∈ U}

/-- **`L_ξ(f,P) = ∫_P e^{-ξ f(z)} |dz|`**, for a continuous curve `P : [0,1] → ℝ^d` and a continuous function `f`. "The minus sign means that high values shorten paths."

This is the line integral of the libraries, the supremum over the subdivisions `0 = s_0 ≤ s_1 ≤ … ≤ s_N = 1` of `∑_i (inf_{[s_i, s_{i+1}]} e^{-ξ f ∘ P}) · length(P|_{[s_i, s_{i+1}]})`. It is defined for every continuous curve. It is finite exactly for the rectifiable ones (`ST2.passageLength_ne_top_iff`), and for a piecewise
`C¹` curve it is `∫_0^1 e^{-ξ f(P(t))} |P'(t)| dt`. (Outside `[0,1]` the curve is continued by constants; this has no effect.) -/
def passageLength (ξ : ℝ) (f : Space d → ℝ) (P : Curve d) : ℝ≥0∞ := HigherDimLQGMetric.weightedLength (fun z => Real.exp (-ξ * f z)) (IccExtend zero_le_one P) 0 1

/-- **The first passage distance of a path family `Γ`: `inf_{P ∈ Γ} L_ξ(f,P)`.** "Restricting to rectifiable paths" changes nothing, since the other paths have infinite length (`ST2.passageDist_eq_rectifiable`). `inf ∅ = ∞`.
For the paths from `x` to `y` in an open set it is the distance `weightedDistanceIn (-ξ) f U x y` of the libraries, an infimum over piecewise `C¹` paths (`ST2.passageDist_eq_weightedDistanceIn`). -/
def passageDist (ξ : ℝ) (f : Space d → ℝ) (Γ : Set (Curve d)) : ℝ≥0∞ := ⨅ P ∈ Γ, passageLength ξ f P

/-- **`J_n(f, Γ) = sup_{P ∈ Γ} J_n(f,P)`, `J_n(f,P) = -ξ^{-1} log(2^n L_ξ(f,P))`.** Since `s ↦ -ξ^{-1} log(2^n s)` is decreasing and continuous, the supremum is its value at the infimum of the lengths (`ST2.isLUB_passageHeight`).
Default values: `toReal` sends `∞` to `0`, and Lean has `log 0 = 0`. Neither occurs in the theorems: a continuous `f` has distances in `(0,∞)` for the crossings `𝒜` and between disjoint compact sets which are not empty. -/
def passageHeight (ξ : ℝ) (n : ℕ) (f : Space d → ℝ) (Γ : Set (Curve d)) : ℝ := -ξ⁻¹ * Real.log (2 ^ n * (passageDist ξ f Γ).toReal)

/-- **"Median distances have order `2^{(-1 + ξQ)n + o(n)}`"**, the set-to-set convention of pages 2 and 27: for every pair of disjoint compact sets `A, B ⊆ ℝ^d` with nonempty interiors, and all medians `m_n` of the distance from `A` to `B` for the field `H_n`, `(1/n) log₂ m_n → -1 + ξQ`.
`H_n` are continuous versions of the bands of any white noise, on any probability space, for the ball kernel; the law of the distances does not depend on these choices. The distances are positive, so the medians are positive too. -/
def IsLFPPExponent (d : ℕ) (ξ Q : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ) (_ : IsWhiteNoise P W) (H : ℕ → Space d → Ω → ℝ) (_ : IsBandSequence P W (ballKernel d) H),
    ∀ A B : Set (Space d), IsCompact A → IsCompact B → Disjoint A B → (interior A).Nonempty → (interior B).Nonempty →
      ∀ m : ℕ → ℝ, (∀ n, IsMedian P (fun ω => (passageDist ξ (fun z => H n z ω) (pathsBetween A B univ)).toReal) (m n)) →
        Tendsto (fun n : ℕ => Real.logb 2 (m n) / n) atTop (𝓝 (-1 + ξ * Q))

/-- **The set-to-set exponent `Q̃_d(ξ)`**: the number `Q` with `IsLFPPExponent d ξ Q`. For `d ≥ 3` and `ξ > 0` there is exactly one such number: Theorem 10.1, `lfppExponent_spec`. (If there were none, Lean's `epsilon` would be an unspecified real number, about which nothing could be proved.) -/
def lfppExponent (d : ℕ) (ξ : ℝ) : ℝ := Classical.epsilon (IsLFPPExponent d ξ)

/-! ### Logarithmic insertions, page 24 -/

/-- **`C_n(z,x) + C_n(z,y)`**: the truncated logarithmic potentials at the points `x` and `y`, for the covariance `C_n` of the band `H_n` with the ball kernel. -/
def insertion (n : ℕ) (x y z : Space d) : ℝ := bandCov (ballKernel d) 0 n z x + bandCov (ballKernel d) 0 n z y

/-- **`B_j(β;x,y,U) = sup_{P : x → y, P ⊆ U} min_{z ∈ P} {f(z) + β (C_j(z,x) + C_j(z,y))}`** for `f = H_j`. For `x, y` in a connected open `U` and continuous `f` the set of heights is nonempty, and bounded above by the value at `x`, so no default value of the supremum occurs (`ST2.insertedHeight_isLUB`). -/
def insertedHeight (β : ℝ) (x y : Space d) (U : Set (Space d)) (j : ℕ) (f : Space d → ℝ) : ℝ :=
  sSup (height (fun z => f z + β * insertion j x y z) '' pathsBetween {x} {y} U)

/-- **`liminf_{n → ∞} H_n(x) / t_n`**, in `[-∞,∞]`, for a sequence of functions `H_n`. "Consequently we may use `T_α = {x : liminf H_n(x)/t_n ≥ α}` on one event", page 5: for the field made from the same noise this is the lower slope `ℓ(x)` of page 2, at all `x` at once (`exists_field_of_bands`). (At `n = 0` Lean divides by `0`; only `n → ∞` matters.) -/
def bandSlope (H : ℕ → Space d → ℝ) (x : Space d) : EReal := liminf (fun n : ℕ => ((H n x / bandTime n : ℝ) : EReal)) atTop

/-- **`liminf_{n → ∞} min_{z ∈ P} f_n(z) / t_n`**, the uniform lower slope of the functions `f_n` along the fixed curve `P`. -/
def bandCurveSlope (f : ℕ → Space d → ℝ) (P : Curve d) : EReal := liminf (fun n : ℕ => ((height (f n) P / bandTime n : ℝ) : EReal)) atTop

/-! ### Gaussian multiplicative chaos -/

/-- **`M` is the Gaussian multiplicative chaos `e^{b h} dx` of parameter `b`** of the random field `h` on `ℝ^d`: for every continuous `ψ` of compact support, `∫ ψ(x) ε^{b²/2} e^{b h_ε(x)} dx → ∫ ψ dM` in probability as `ε ↓ 0` through the reals, where `h_ε(x)` is the average of `h` over the sphere of radius `ε` about `x`.
This is the word of the libraries (`LBMHigherDim.IsGMCOf`). For the log-correlated field and `0 < b < √(2d)` ("subcritical") such an `M` exists, is almost surely locally finite, charges every nonempty open set, and is unique up to a null set. Another representative `h + c` multiplies `M` by the positive number `e^{bc}`; the sets of measure zero do not change. -/
abbrev IsChaos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (b : ℝ) (h : Ω → Distribution d) (M : Ω → Measure (Space d)) : Prop := LBMHigherDim.IsGMCOf P b h univ M

end ThickPoints
