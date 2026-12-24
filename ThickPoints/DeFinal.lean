import ThickPoints.DeMain
import ThickPoints.DdMain

/-!
# Step D4, without hypothesis (D3 is `ThickPoints.Dd.main_D3`)
-/

open Set
open scoped unitInterval

namespace ThickPoints.De

/-- **D4.** If any two points of any connected open set are joined in it by a path which is in `T` at all inner times (`d ≥ 2`),
then every nonempty open set contains a simple closed curve inside `T`. -/
theorem main_D4 : StD4 := main_D4_of Dd.main_D3

/-- An arc `A` and a path `P` between two of its points: `exists_circle_of_arc_path` with D3 put in. -/
theorem exists_circle_of_arc_path' {X : Type} [MetricSpace X] (A P : C(I, X)) (hA : Function.Injective A) {L R : Set X}
    (hL : IsClosed L) (hR : IsClosed R) (hLR : Disjoint L R) (h0 : P 0 ∈ range A ∩ L) (h1 : P 1 ∈ range A ∩ R)
    (hP : ∀ t, P t ∈ range A → P t ∈ L ∪ R) :
    ∃ γ : C(Circle, X), Function.Injective γ ∧ range γ ⊆ range A ∪ range P :=
  exists_circle_of_arc_path Dd.main_D3 A P hA hL hR hLR h0 h1 hP

end ThickPoints.De
