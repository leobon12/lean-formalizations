import ThickPoints.StatementDim

/-!
# A path between distinct points contains an arc: the statement (step D3)

The statement is that of `SkelRT5.lean`. Extreme cases: `X` empty or with one
point: no path with `f 0 ≠ f 1`. A path which is already injective: `g = f`.
-/

open Set
open scoped unitInterval

namespace ThickPoints.Dd

/-- **D3.** A path with two different ends in a metric space contains an arc between its ends. -/
def StD3 : Prop := ∀ (X : Type) [MetricSpace X] (f : C(I, X)), f 0 ≠ f 1 → ∃ g : C(I, X), Function.Injective g ∧ g 0 = f 0 ∧ g 1 = f 1 ∧ range g ⊆ range f

end ThickPoints.Dd
