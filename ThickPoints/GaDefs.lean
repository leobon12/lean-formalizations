import Mathlib.Data.Int.Order.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Data.Fin.Basic

/-!
# Two colours on a square grid: the statement (step G1)

`StarNear` and `StG1` are those of `SkelRT2.lean`. Extreme cases: `m = 0`: the only site is a
crossing of its colour in both directions (`r = 0`). All sites white: a horizontal crossing. `γ` is used only up to `r`.
-/

set_option autoImplicit false

namespace ThickPoints.Ga

/-- Star adjacency (or equality) in the grid `{0,…,m}²`. -/
def StarNear {m : ℕ} (v w : Fin (m + 1) × Fin (m + 1)) : Prop := |(v.1.1 : ℤ) - w.1.1| ≤ 1 ∧ |(v.2.1 : ℤ) - w.2.1| ≤ 1

/-- G1: two colours on a square grid: a white left–right or a black bottom–top star crossing. -/
def StG1 : Prop :=
  ∀ (m : ℕ) (W B : Fin (m + 1) × Fin (m + 1) → Prop), (∀ v, W v ∨ B v) →
    (∃ (r : ℕ) (γ : ℕ → Fin (m + 1) × Fin (m + 1)), (γ 0).1 = 0 ∧ (γ r).1 = Fin.last m ∧ (∀ i < r, StarNear (γ i) (γ (i + 1))) ∧ ∀ i ≤ r, W (γ i)) ∨
    ∃ (r : ℕ) (γ : ℕ → Fin (m + 1) × Fin (m + 1)), (γ 0).2 = 0 ∧ (γ r).2 = Fin.last m ∧ (∀ i < r, StarNear (γ i) (γ (i + 1))) ∧ ∀ i ≤ r, B (γ i)

end ThickPoints.Ga
