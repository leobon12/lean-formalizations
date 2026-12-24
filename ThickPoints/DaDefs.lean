import ThickPoints.StatementDim
import ConformalDimension.Brouwer.PoincareMiranda

/-!
# Lower bounds for the covering dimension: the statements (steps C1 and C2)

Each statement is a `def … : Prop`; the proofs are in `DaCube.lean` and `DaMain.lean`.
`ConformalDimension.Brouwer.unitCube (Fin k)` is `{x : EuclideanSpace ℝ (Fin k) | ∀ i, x i ∈ Icc 0 1}`.

Extreme cases. `k = 0`: every cube is one point, and the claims say `0 ≤ coveringDim S`, that is, `S` is not
empty. In C1 the hypothesis "points are closed" is needed: two points with the indiscrete topology are
connected and have dimension zero. In the graph statement `k ≤ d` is needed: for `d = 0`, `k = 1` the
"graph point" is always the only point of `ℝ^0`.
-/

open Set
open ConformalDimension.Brouwer (unitCube)

namespace ThickPoints.Da

universe u

/-- **C1.** A space with closed points and with a preconnected subset with two points has dimension at least `1`. -/
def StConnected : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [T1Space X] (C : Set X),
    IsPreconnected C → C.Nontrivial → 1 ≤ coveringDim X

/-- **C1 for subsets**: `S` contains a preconnected set with two points. -/
def StConnectedSubset : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [T1Space X] (S C : Set X),
    C ⊆ S → IsPreconnected C → C.Nontrivial → 1 ≤ coveringDim S

/-- **C2, Lebesgue's covering theorem**: the closed `k`-cube has dimension at least `k`. -/
def StCube : Prop :=
  ∀ k : ℕ, (k : WithBot ℕ∞) ≤ coveringDim (unitCube (Fin k))

/-- **Homeomorphic images of a cube**: `S` contains a set `K` homeomorphic to the closed `k`-cube. -/
def StHomeo : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [T2Space X] (k : ℕ) (S K : Set X),
    K ⊆ S → Nonempty (unitCube (Fin k) ≃ₜ K) → (k : WithBot ℕ∞) ≤ coveringDim S

/-- **Continuous injective images of a box** `∏ [a_i, b_i]` with `a_i < b_i`. -/
def StImage : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [T2Space X] (k : ℕ) (S : Set X) (a b : Fin k → ℝ)
    (F : (Fin k → ℝ) → X), (∀ i, a i < b i) → ContinuousOn F (Icc a b) → InjOn F (Icc a b) →
    MapsTo F (Icc a b) S → (k : WithBot ℕ∞) ≤ coveringDim S

/-- **Graphs.** `S ⊆ ℝ^d` contains the graph `{(v, f v) : v ∈ ∏ [a_i, b_i]}` of a continuous
`ℝ^{d-k}`-valued function over a nondegenerate closed box (for a cube, `b i = a i + r`). The point
`(v, f v)` is written out; it is `graphPoint v (f v)` of `StatementBDefs.lean`. -/
def StGraph : Prop :=
  ∀ (d k : ℕ) (_ : k ≤ d) (S : Set (EuclideanSpace ℝ (Fin d))) (a b : Fin k → ℝ)
    (f : (Fin k → ℝ) → Fin (d - k) → ℝ), (∀ i, a i < b i) → ContinuousOn f (Icc a b) →
    (∀ v ∈ Icc a b, (WithLp.toLp 2 fun i : Fin d =>
      if h : i.1 < k then v ⟨i.1, h⟩ else f v ⟨i.1 - k, by omega⟩ : EuclideanSpace ℝ (Fin d)) ∈ S) →
    (k : WithBot ℕ∞) ≤ coveringDim S

end ThickPoints.Da
