import PositiveQMetric.Metric.LowerSemicontinuous
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Completion

/-!
# Geodesics, components and completions of an extended metric

| notion | Lean |
|---|---|
| separating extended metric `D` on `ℝ^d` | `D : ExtMetric E` (`PositiveQMetric`), the points with the topology of `D`: `D.Space` |
| `𝒞 = {x : ∃ y ≠ x, D(x,y) < ∞}` | `finitePoints D` |
| "nonempty and one finite-distance component" | `OneFiniteComponent D` |
| finite geodesic, "identified with its compact image" | `IsGeodesicImage P x y`: `P` is the image of an isometric map of an interval `[0,L]`, from `x` to `y` |
| Hausdorff distance `d_H^D(I,J)` | Mathlib's `Metric.hausdorffEDist I J`, in `[0,∞]` (`Geo.hausdorffEDist_eq` is the formula) |
| `P_n △ P` | `symmDiff (P_n) P` |
| open ball `B_D(x,ε)` | `Metric.eball x (ENNReal.ofReal ε)` |
| the convergence property of finite geodesics, defined below | `StronglyConfluent X` |
| metric completion of `𝒞` | `ComponentCompletion D x₀`, `x₀ ∈ 𝒞` |
| the same property for `(ℝ^d, D)` and for the completion of `𝒞` | `HasStrongConfluence D` |

`StronglyConfluent X` is defined for every extended metric space `X`, so that the same words serve for `(ℝ^d, D)` and for the completion, "with all distances there".
No default value enters: distances are in `[0,∞]`, and `ENNReal.ofReal` is applied to nonnegative numbers only.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open PositiveQMetric
open scoped ENNReal

namespace StrongConfluence

/-! ### Geodesics in an extended metric space, convergence of geodesics -/

section Space
variable {X : Type*} [EMetricSpace X]

/-- **`P` is (the image of) a finite geodesic from `x` to `y`**: `P = γ([0,L])`, `0 ≤ L < ∞`, `γ(0) = x`, `γ(L) = y` and `D(γ(s),γ(t)) = |s - t|`. This is a path whose length is the finite distance of its
endpoints, parametrized by length. `L = 0` is allowed: then `P = {x}` and `x = y`, the constant geodesic; it exists at every point, also at points which have infinite distance
to all others. `L = D(x,y)`, so `P` is nonconstant exactly if `x ≠ y`. Only the values of `γ` on `[0,L]` matter. -/
def IsGeodesicImage (P : Set X) (x y : X) : Prop :=
  ∃ (L : ℝ) (γ : ℝ → X), 0 ≤ L ∧ γ 0 = x ∧ γ L = y ∧ (∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, edist (γ s) (γ t) = ENNReal.ofReal |s - t|) ∧ P = γ '' Icc 0 L

variable (X) in
/-- The predicate `StronglyConfluent X`: for all nonconstant finite geodesics `P` from `x` to `y`, all sequences of finite geodesics `P_n` (with arbitrary endpoints, constant ones are allowed) and all `ε > 0`: if
`d_H(P_n,P) → 0`, then `P_n △ P ⊆ B(x,ε) ∪ B(y,ε)` for all sufficiently large `n`. -/
def StronglyConfluent : Prop :=
  ∀ (x y : X) (P : Set X) (Pn : ℕ → Set X), x ≠ y → IsGeodesicImage P x y → (∀ n, ∃ u v : X, IsGeodesicImage (Pn n) u v) →
    Tendsto (fun n => Metric.hausdorffEDist (Pn n) P) atTop (𝓝 0) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, symmDiff (Pn n) P ⊆ Metric.eball x (ENNReal.ofReal ε) ∪ Metric.eball y (ENNReal.ofReal ε)

end Space

/-! ### The finite component of an extended metric and its completion -/

section Component
variable {α : Type*}

/-- **`𝒞 = {x : ∃ y ≠ x, D(x,y) < ∞}`**, (M1). Off this set every finite-distance component is a singleton, by definition (`Geo.eq_of_notMem_finitePoints`). -/
def finitePoints (D : ExtMetric α) : Set α := {x | ∃ y, y ≠ x ∧ D (x, y) < ∞}

/-- **`𝒞` is nonempty and is one finite-distance component**, (M1): any two of its points have finite distance. (A point at finite distance from a point of `𝒞` is in `𝒞`, `Geo.mem_finitePoints_of_lt_top`, so `𝒞` is a whole
component.) -/
structure OneFiniteComponent (D : ExtMetric α) : Prop where
  nonempty : (finitePoints D).Nonempty
  finite : ∀ x ∈ finitePoints D, ∀ y ∈ finitePoints D, D (x, y) < ∞

/-- **The metric completion of the finite-distance component of `x₀`**: Mathlib's completion of the metric space `D.Component x₀ = {y : D(x₀,y) < ∞}`, whose distance is `D`. All distances in the component are finite, so it is a metric
space for every `D` and `x₀`; the hypothesis "one component" is not needed for the definition. If `𝒞` is one component and `x₀ ∈ 𝒞`, the component of `x₀` is `𝒞` (`Geo.component_eq`), and this is the completion of `𝒞`. -/
def ComponentCompletion (D : ExtMetric α) (x₀ : α) : Type _ :=
  @UniformSpace.Completion (D.Component x₀) (D.componentMetricSpace x₀).toPseudoMetricSpace.toUniformSpace

instance (D : ExtMetric α) (x₀ : α) : MetricSpace (ComponentCompletion D x₀) :=
  @UniformSpace.Completion.instMetricSpace (D.Component x₀) (D.componentMetricSpace x₀).toPseudoMetricSpace

/-- The predicate `StronglyConfluent` for the space `(ℝ^d, D)`, and for the metric completion of `𝒞`. The base
point `x₀ ∈ 𝒞` only names the component. -/
structure HasStrongConfluence (D : ExtMetric α) : Prop where
  space : StronglyConfluent D.Space
  completion : ∀ x₀ ∈ finitePoints D, StronglyConfluent (ComponentCompletion D x₀)

end Component
end StrongConfluence
