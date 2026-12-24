import Mathlib

/-!
# Step D4: the statement (as in `SkelRT5.lean`), and D3, which it uses
-/

open Set Topology
open scoped unitInterval

namespace ThickPoints.De

abbrev Sp (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- **D3.** A path with distinct ends in a metric space contains an arc with the same ends. -/
def StD3 : Prop := ∀ (X : Type) [MetricSpace X] (f : C(I, X)), f 0 ≠ f 1 → ∃ g : C(I, X), Function.Injective g ∧ g 0 = f 0 ∧ g 1 = f 1 ∧ range g ⊆ range f

/-- **D4.** Simple closed curves from connecting paths. -/
def StD4 : Prop := ∀ (d : ℕ), 2 ≤ d → ∀ T : Set (Sp d),
  (∀ U : Set (Sp d), IsOpen U → IsConnected U → ∀ x ∈ U, ∀ y ∈ U, ∃ P : C(I, Sp d), P 0 = x ∧ P 1 = y ∧ (∀ t, P t ∈ U) ∧ ∀ t, t ≠ 0 → t ≠ 1 → P t ∈ T) →
  ∀ U : Set (Sp d), IsOpen U → U.Nonempty → ∃ γ : C(Circle, Sp d), Function.Injective γ ∧ range γ ⊆ T ∩ U

end ThickPoints.De
