import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic

/-!
# Walks as a start vertex plus a list (blueprint A §A8.2 Node A8.G, §A8.3; packet PA-34)

A *walk* in a type `V` is a start vertex `a` together with the list `l` of the vertices visited after `a`;
its vertex sequence is `a :: l`. For a link relation `R` and link costs `c : V → V → ℝ`:

* `wend a l` — the end vertex (`a` for the empty list);
* `IsWalk R a l` — consecutive vertices of `a :: l` are `R`-related;
* `wcost c a l` — the sum of the link costs along `a :: l`;
* `vert a l i` — the `i`-th vertex (`vert a l 0 = a`, `vert a l l.length = wend a l`), with
  `wcost c a l = ∑_{i < |l|} c (vert a l i) (vert a l (i+1))` (`wcost_eq_sum`);
* `wrev a l` — the list of the reversed walk, which starts at `wend a l` and ends at `a`;
* `wdedup a l` — the walk with all "stays" (consecutive repeated vertices) removed.

Concatenation is `List.append`: `wcost c a (l₁ ++ l₂) = wcost c a l₁ + wcost c (wend a l₁) l₂`. "Stay" links
(`a`, `a`) are allowed everywhere (blueprint A, pitfalls of PA-4); `wdedup` removes them when needed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace ConformalDimension.Graph

variable {V : Type*}

/-- The end vertex of the walk `a :: l`. -/
def wend : V → List V → V
  | a, [] => a
  | _, b :: l => wend b l

/-- `IsWalk R a l`: consecutive vertices of `a :: l` are `R`-related. -/
def IsWalk (R : V → V → Prop) : V → List V → Prop
  | _, [] => True
  | a, b :: l => R a b ∧ IsWalk R b l

/-- The cost `Σ c(u_{i-1}, u_i)` of the walk `a :: l`. -/
def wcost (c : V → V → ℝ) : V → List V → ℝ
  | _, [] => 0
  | a, b :: l => c a b + wcost c b l

/-- The `i`-th vertex of the walk `a :: l` (`a` for `i = 0`; constant after the end). -/
def vert : V → List V → ℕ → V
  | a, [], _ => a
  | a, _ :: _, 0 => a
  | _, b :: l, i + 1 => vert b l i

/-- The list of the reversed walk: `wend a l :: wrev a l` is `(a :: l).reverse`. -/
def wrev : V → List V → List V
  | _, [] => []
  | a, b :: l => wrev b l ++ [a]

open Classical in
/-- The walk `a :: l` with its stays removed. -/
def wdedup : V → List V → List V
  | _, [] => []
  | a, b :: l => if b = a then wdedup a l else b :: wdedup b l

section Basic

variable {R : V → V → Prop} {c : V → V → ℝ}

@[simp] theorem wend_nil (a : V) : wend a [] = a := rfl

@[simp] theorem wend_cons (a b : V) (l : List V) : wend a (b :: l) = wend b l := rfl

@[simp] theorem isWalk_nil (a : V) : IsWalk R a [] := trivial

@[simp] theorem isWalk_cons (a b : V) (l : List V) : IsWalk R a (b :: l) ↔ R a b ∧ IsWalk R b l := Iff.rfl

@[simp] theorem wcost_nil (a : V) : wcost c a [] = 0 := rfl

@[simp] theorem wcost_cons (a b : V) (l : List V) : wcost c a (b :: l) = c a b + wcost c b l := rfl

theorem wend_append (a : V) (l₁ l₂ : List V) : wend a (l₁ ++ l₂) = wend (wend a l₁) l₂ := by
  induction l₁ generalizing a with
  | nil => rfl
  | cons b l ih => exact ih b

theorem isWalk_append (a : V) (l₁ l₂ : List V) :
    IsWalk R a (l₁ ++ l₂) ↔ IsWalk R a l₁ ∧ IsWalk R (wend a l₁) l₂ := by
  induction l₁ generalizing a with
  | nil => simp
  | cons b l ih => simp only [List.cons_append, isWalk_cons, ih, wend_cons, and_assoc]

theorem wcost_append (a : V) (l₁ l₂ : List V) :
    wcost c a (l₁ ++ l₂) = wcost c a l₁ + wcost c (wend a l₁) l₂ := by
  induction l₁ generalizing a with
  | nil => simp
  | cons b l ih => simp only [List.cons_append, wcost_cons, ih, wend_cons, add_assoc]

theorem wend_mem (a : V) (l : List V) : wend a l ∈ a :: l := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih => exact List.mem_cons_of_mem a (ih b)

theorem wend_mem_of_ne {a : V} {l : List V} (h : wend a l ≠ a) : wend a l ∈ l := by
  rcases List.mem_cons.1 (wend_mem a l) with h' | h'
  · exact absurd h' h
  · exact h'

theorem IsWalk.mono {R' : V → V → Prop} (hRR : ∀ x y, R x y → R' x y) {a : V} {l : List V}
    (h : IsWalk R a l) : IsWalk R' a l := by
  induction l generalizing a with
  | nil => trivial
  | cons b l ih => exact ⟨hRR _ _ h.1, ih h.2⟩

/-- A walk whose links are all in `R` and whose vertices all lie in `S` (as starting points of links). -/
theorem IsWalk.of_and {S : V → V → Prop} {a : V} {l : List V} (h : IsWalk R a l) (h' : IsWalk S a l) :
    IsWalk (fun x y => R x y ∧ S x y) a l := by
  induction l generalizing a with
  | nil => trivial
  | cons b l ih => exact ⟨⟨h.1, h'.1⟩, ih h.2 h'.2⟩

theorem wcost_nonneg (hc : ∀ x y, 0 ≤ c x y) (a : V) (l : List V) : 0 ≤ wcost c a l := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih => exact add_nonneg (hc a b) (ih b)

/-- Costs compare linkwise along a walk. -/
theorem wcost_le_wcost {c' : V → V → ℝ} (hcc : ∀ x y, R x y → c x y ≤ c' x y) {a : V} {l : List V}
    (h : IsWalk R a l) : wcost c a l ≤ wcost c' a l := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih => exact add_le_add (hcc a b h.1) (ih h.2)

/-- Scaling of costs. -/
theorem wcost_const_mul (k : ℝ) (a : V) (l : List V) :
    wcost (fun x y => k * c x y) a l = k * wcost c a l := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih => simp only [wcost_cons, ih, mul_add]

/-- Every walk property holds at its vertices: if `P` holds at every start of a link... (vertex form). -/
theorem IsWalk.rel_of_mem {a : V} {l : List V} (h : IsWalk R a l) {x : V} (hx : x ∈ l) :
    ∃ y ∈ a :: l, R y x := by
  induction l generalizing a with
  | nil => simp at hx
  | cons b l ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨a, List.mem_cons_self, h.1⟩
    · obtain ⟨y, hy, hyx⟩ := ih h.2 hx
      exact ⟨y, List.mem_cons_of_mem a hy, hyx⟩

end Basic

/-! ### Indexed vertices -/

section Vert

variable {R : V → V → Prop} {c : V → V → ℝ}

@[simp] theorem vert_zero (a : V) (l : List V) : vert a l 0 = a := by
  cases l <;> rfl

@[simp] theorem vert_cons_succ (a b : V) (l : List V) (i : ℕ) : vert a (b :: l) (i + 1) = vert b l i := rfl

theorem vert_length (a : V) (l : List V) : vert a l l.length = wend a l := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => exact ih b

theorem vert_mem (a : V) (l : List V) (i : ℕ) : vert a l i ∈ a :: l := by
  induction l generalizing a i with
  | nil => simp [vert]
  | cons b l ih =>
    cases i with
    | zero => simp
    | succ i => exact List.mem_cons_of_mem a (ih b i)

theorem IsWalk.vert {a : V} {l : List V} (h : IsWalk R a l) :
    ∀ i < l.length, R (vert a l i) (vert a l (i + 1)) := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    intro i hi
    cases i with
    | zero => simpa using h.1
    | succ i =>
      simp only [vert_cons_succ]
      exact ih h.2 i (by simpa using hi)

theorem wcost_eq_sum (a : V) (l : List V) :
    wcost c a l = ∑ i ∈ Finset.range l.length, c (vert a l i) (vert a l (i + 1)) := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    rw [List.length_cons, Finset.sum_range_succ', wcost_cons, ih b, add_comm]
    simp

end Vert

/-! ### Reversal -/

section Rev

variable {R : V → V → Prop} {c : V → V → ℝ}

theorem wend_wrev (a : V) (l : List V) : wend (wend a l) (wrev a l) = a := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => simp [wrev, wend_append, ih b]

theorem isWalk_wrev (hR : ∀ x y, R x y → R y x) {a : V} {l : List V} (h : IsWalk R a l) :
    IsWalk R (wend a l) (wrev a l) := by
  induction l generalizing a with
  | nil => trivial
  | cons b l ih =>
    simp only [wrev, wend_cons, isWalk_append, ih h.2, wend_wrev, isWalk_cons, isWalk_nil, and_true, true_and]
    exact hR _ _ h.1

theorem wcost_wrev (hc : ∀ x y, c x y = c y x) (a : V) (l : List V) :
    wcost c (wend a l) (wrev a l) = wcost c a l := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    simp only [wrev, wend_cons, wcost_append, ih b, wend_wrev, wcost_cons, wcost_nil, add_zero, hc b a]
    exact add_comm _ _

theorem mem_wrev {a : V} {l : List V} {x : V} (hx : x ∈ wrev a l) : x ∈ a :: l := by
  induction l generalizing a with
  | nil => simp [wrev] at hx
  | cons b l ih =>
    simp only [wrev, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact List.mem_cons_of_mem a (ih hx)
    · exact List.mem_cons_self

end Rev

/-! ### Removing stays -/

section Dedup

variable {R : V → V → Prop} {c : V → V → ℝ}

theorem wend_wdedup (a : V) (l : List V) : wend a (wdedup a l) = wend a l := by
  classical
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    by_cases hb : b = a
    · subst hb
      simp only [wdedup, wend_cons]
      exact ih b
    · simp only [wdedup, hb, ↓reduceIte, wend_cons]
      exact ih b

/-- After removing stays, every link of an `R`-walk is an `R`-link between distinct vertices. -/
theorem IsWalk.wdedup {a : V} {l : List V} (h : IsWalk R a l) :
    IsWalk (fun x y => R x y ∧ x ≠ y) a (wdedup a l) := by
  classical
  induction l generalizing a with
  | nil => trivial
  | cons b l ih =>
    by_cases hb : b = a
    · subst hb
      simp only [ConformalDimension.Graph.wdedup]
      exact ih h.2
    · simp only [ConformalDimension.Graph.wdedup, hb, ↓reduceIte, isWalk_cons]
      exact ⟨⟨h.1, Ne.symm hb⟩, ih h.2⟩

theorem wcost_wdedup (hc : ∀ x, c x x = 0) (a : V) (l : List V) : wcost c a (wdedup a l) = wcost c a l := by
  classical
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    by_cases hb : b = a
    · subst hb
      simp only [wdedup, wcost_cons, hc, zero_add]
      exact ih b
    · simp only [wdedup, hb, ↓reduceIte, wcost_cons]
      rw [ih b]

theorem mem_wdedup {a : V} {l : List V} {x : V} (hx : x ∈ wdedup a l) : x ∈ l := by
  classical
  induction l generalizing a with
  | nil => simp [wdedup] at hx
  | cons b l ih =>
    by_cases hb : b = a
    · simp only [wdedup, hb, ↓reduceIte] at hx
      exact List.mem_cons_of_mem b (ih hx)
    · simp only [wdedup, hb, ↓reduceIte, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem b (ih hx)

end Dedup

/-! ### Decompositions -/

/-- The first entry of a list satisfying `P`. -/
theorem List.exists_first {P : V → Prop} {l : List V} (h : ∃ x ∈ l, P x) :
    ∃ l₁ x l₂, l = l₁ ++ x :: l₂ ∧ P x ∧ ∀ y ∈ l₁, ¬P y := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    by_cases hb : P b
    · exact ⟨[], b, l, rfl, hb, by simp⟩
    · obtain ⟨x, hx, hPx⟩ := h
      rcases List.mem_cons.1 hx with rfl | hx
      · exact absurd hPx hb
      · obtain ⟨l₁, y, l₂, rfl, hy, hl₁⟩ := ih ⟨x, hx, hPx⟩
        refine ⟨b :: l₁, y, l₂, rfl, hy, ?_⟩
        intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact hb
        · exact hl₁ z hz

end ConformalDimension.Graph
