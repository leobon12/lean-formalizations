import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.InnerProductSpace.PiL2
import ThickPoints.StatementDefs

/-!
# A walk in independent stationary random environments sees fresh environments: the statement (step H5)

`ξ_0, …, ξ_{N-1}` are independent random continuous functions `ℝ^d → F`, each with a translation invariant law, and
`x_{i+1} = x_i + s_i(ξ_i(x_i))` is a walk with a deterministic start. Then the environments seen from the walk,
`ξ_i(x_i + ·)`, have the same joint law as the `ξ_i`.

`StH5` has the laws on functions with the product `σ`-algebra; `StH5C` has the laws on `C(ℝ^d, F)` with the topology of
locally uniform convergence and its Borel `σ`-algebra (Mathlib's instances).

Extreme cases. `N = 0`: both sides are the law of the only point of `C^0`. `N = 1`: the invariance of the law of `ξ_0`
under the translation by `x₀`. `d = 0` or `F = 0`: one-point spaces, nothing moves. All maps in `Measure.map` are
measurable under the hypotheses (proved in `HdMain.lean`), so no default value `0` of `Measure.map` occurs.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric

namespace ThickPoints.Hd

/-- The translated function `shift z f = f(z + ·)`. -/
def shift {X F : Type*} [TopologicalSpace X] [Add X] [ContinuousAdd X] [TopologicalSpace F] (z : X) (f : C(X, F)) :
    C(X, F) := ⟨fun y => f (z + y), f.continuous.comp (continuous_const.add continuous_id)⟩

@[simp] lemma shift_apply {X F : Type*} [TopologicalSpace X] [Add X] [ContinuousAdd X] [TopologicalSpace F] (z : X)
    (f : C(X, F)) (y : X) : shift z f y = f (z + y) := rfl

/-- **H5**, the statement of `SkelRT7.lean`: the laws are those on the functions
`ℝ^d → ℝ × ℝ^m` with the product `σ`-algebra. The environments seen from the walk have the original joint law. -/
def StH5 : Prop := ∀ (d m N : ℕ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ξ : Fin N → Ω → C(Space d, ℝ × Space m)),
  (∀ i x, Measurable fun ω => ξ i ω x) → iIndepFun (fun i ω (x : Space d) => ξ i ω x) P →
  (∀ i y, P.map (fun ω (x : Space d) => ξ i ω (x + y)) = P.map fun ω (x : Space d) => ξ i ω x) →
  ∀ (s : Fin N → ℝ × Space m → Space d), (∀ i, Measurable (s i)) → ∀ X : ℕ → Ω → Space d, (∃ x₀, ∀ ω, X 0 ω = x₀) →
  (∀ (i : Fin N) ω, X (i + 1) ω = X i ω + s i (ξ i ω (X i ω))) →
  P.map (fun ω (p : Fin N × Space d) => ξ p.1 ω (X p.1 ω + p.2)) = P.map fun ω (p : Fin N × Space d) => ξ p.1 ω p.2

/-- **H5 for laws on `C(ℝ^d, F)`**, `F` any finite-dimensional normed space. -/
def StH5C : Prop :=
  ∀ (d N : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : Fin N → Ω → C(EuclideanSpace ℝ (Fin d), F)),
    (∀ i, Measurable (ξ i)) → iIndepFun ξ P → (∀ i z, (P.map (ξ i)).map (shift z) = P.map (ξ i)) →
    ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (s : Fin N → F → EuclideanSpace ℝ (Fin d)), (∀ i, Measurable (s i)) →
    ∀ x : Fin (N + 1) → Ω → EuclideanSpace ℝ (Fin d), (∀ ω, x 0 ω = x₀) →
      (∀ i ω, x i.succ ω = x i.castSucc ω + s i (ξ i ω (x i.castSucc ω))) →
      P.map (fun ω i => shift (x i.castSucc ω) (ξ i ω)) = P.map (fun ω i => ξ i ω)

end ThickPoints.Hd
