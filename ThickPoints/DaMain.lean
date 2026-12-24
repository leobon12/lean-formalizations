import ThickPoints.DaCube
import ThickPoints.DaFrom

/-!
# Steps C1 and C2: the final theorems

C1 is `one_le_coveringDim_of_isPreconnected`, `one_le_coveringDim_of_subset` (`DaFrom.lean`), C2 is
`le_coveringDim_unitCube` (`DaCube.lean`). Here: the statements of `DaDefs.lean`, and the corollaries of C2
without hypothesis.
-/

open Set
open ConformalDimension.Brouwer (unitCube)

namespace ThickPoints.Da

universe u

theorem stConnected : StConnected.{u} := fun _ _ _ _ hC h => one_le_coveringDim_of_isPreconnected hC h

theorem stConnectedSubset : StConnectedSubset.{u} :=
  fun _ _ _ _ _ hCS hC h => one_le_coveringDim_of_subset hCS hC h

theorem stHomeo : StHomeo.{u} := fun _ _ _ _ _ _ hKS ⟨e⟩ => homeo_of_stCube stCube hKS e

theorem stImage : StImage.{u} := fun _ _ _ _ _ _ _ _ hab hF hi hS => image_of_stCube stCube hab hF hi hS

theorem stGraph : StGraph := stGraph_of_stCube stCube

variable {X : Type*} [TopologicalSpace X]

/-- A set which contains a homeomorphic image of the closed `k`-cube has dimension at least `k`. -/
theorem le_coveringDim_of_homeomorph [T2Space X] {k : ℕ} {S K : Set X} (hKS : K ⊆ S)
    (e : unitCube (Fin k) ≃ₜ K) : (k : WithBot ℕ∞) ≤ coveringDim S := homeo_of_stCube stCube hKS e

/-- A set which contains a continuous injective image of a nondegenerate closed `k`-box has dimension
at least `k`. -/
theorem le_coveringDim_of_injOn [T2Space X] {k : ℕ} {S : Set X} {a b : Fin k → ℝ}
    {F : (Fin k → ℝ) → X} (hab : ∀ i, a i < b i) (hF : ContinuousOn F (Icc a b))
    (hi : InjOn F (Icc a b)) (hS : MapsTo F (Icc a b) S) : (k : WithBot ℕ∞) ≤ coveringDim S :=
  image_of_stCube stCube hab hF hi hS

/-- Graphs over any choice `σ` of `k` coordinates. -/
theorem le_coveringDim_of_coordinates {ι : Type*} {k : ℕ} {S : Set (EuclideanSpace ℝ ι)}
    {a b : Fin k → ℝ} (σ : Fin k → ι) {F : (Fin k → ℝ) → EuclideanSpace ℝ ι} (hab : ∀ i, a i < b i)
    (hF : ContinuousOn F (Icc a b)) (hσ : ∀ v ∈ Icc a b, ∀ i, F v (σ i) = v i)
    (hS : ∀ v ∈ Icc a b, F v ∈ S) : (k : WithBot ℕ∞) ≤ coveringDim S :=
  graph_of_stCube stCube σ hab hF hσ hS

/-- **The form of Theorem 11.1**: the graph over the closed cube `∏ [a_i, a_i + r]`, `r > 0`, of a continuous
`ℝ^{d-k}`-valued function lies in `S`. -/
theorem le_coveringDim_of_graph {d k : ℕ} (hkd : k ≤ d) {S : Set (EuclideanSpace ℝ (Fin d))}
    {a : Fin k → ℝ} {r : ℝ} (hr : 0 < r) {f : (Fin k → ℝ) → Fin (d - k) → ℝ}
    (hf : ContinuousOn f (Icc a fun i => a i + r))
    (hS : ∀ v ∈ Icc a fun i => a i + r, (WithLp.toLp 2 fun i : Fin d =>
      if h : i.1 < k then v ⟨i.1, h⟩ else f v ⟨i.1 - k, by omega⟩ : EuclideanSpace ℝ (Fin d)) ∈ S) :
    (k : WithBot ℕ∞) ≤ coveringDim S :=
  stGraph d k hkd S a _ f (fun i => by linarith) hf hS

/-- A subset of `ℝ^d` with nonempty interior has dimension at least `d`. -/
theorem le_coveringDim_of_interior_nonempty {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : (interior S).Nonempty) : (d : WithBot ℕ∞) ≤ coveringDim S := interior_of_stCube stCube hS

end ThickPoints.Da
