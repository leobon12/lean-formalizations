import ThickPoints.StatementBDefs
import Mathlib.Analysis.Complex.Circle

/-!
# Checks of the words of `StatementBDefs.lean`

* `sectionDim_mem`, `le_sectionDim`, `dim_le_sectionDim_iff`: the maximum in (1.4) is a maximum, and (1.4) says `dim ≤ d - j` for every `2 ≤ j < d` with `α_c(j) < α`. The only input is `α_c(2) = 0`.
* `sectionDim_three`: for `d = 3` it is `2` at every level `α > 0`. `sectionDim_top`: on `(α_c(d-1), α_c(d)]` it is `d - 1`, so (1.4) is `1 ≤ dim ≤ 1`: `dim_eq_one` ("in particular the covering dimension is one"). `sectionDim_threshold`: at `α = α_c(j)` the index `j` is not counted (strict inequality), the value is `j - 1`.
* `one_le_dim_of_loop`: a set which contains a simple closed curve has covering dimension at least one, so the loops give the lower bound in (1.4), and the four clauses of `geometry_of_level_sets` agree with each other.
* `graphPoint_fst`, `graphPoint_snd`, `continuous_graphPoint`, `le_dim_of_graph`: `graphPoint v w` is the point `(v,w)`; the graph over a cube is a copy of the cube, so the first clause of Theorem 11.1 gives the second, once the `k`-cube has dimension at least `k`.
* `one_le_dimH_value`: `d - α²/2 ≥ 1` for `0 < α ≤ √(2(d-1))`, so `ofReal` in (1.3) cuts off nothing.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology Set
open PositiveQMetric

namespace ThickPoints.ST2

variable {d : ℕ}

/-! ### The maximum in (1.4) -/

theorem finite_sections (d : ℕ) (α : ℝ) : {j : ℕ | 2 ≤ j ∧ j < d ∧ alphaC j < α}.Finite := (finite_lt_nat d).subset fun _ h => h.2.1

theorem sectionDim_mem (h2 : alphaC 2 = 0) (hd : 3 ≤ d) {α : ℝ} (hα : 0 < α) : 2 ≤ sectionDim d α ∧ sectionDim d α < d ∧ alphaC (sectionDim d α) < α :=
  Nat.sSup_mem (s := {j : ℕ | 2 ≤ j ∧ j < d ∧ alphaC j < α}) ⟨2, le_rfl, hd, h2 ▸ hα⟩ (finite_sections d α).bddAbove

theorem le_sectionDim {α : ℝ} {j : ℕ} (h : 2 ≤ j) (hj : j < d) (hα : alphaC j < α) : j ≤ sectionDim d α :=
  le_csSup (finite_sections d α).bddAbove ⟨h, hj, hα⟩

/-- (1.4) without the maximum. -/
theorem dim_le_sectionDim_iff (h2 : alphaC 2 = 0) (hd : 3 ≤ d) {α : ℝ} (hα : 0 < α) (S : Set (Space d)) :
    coveringDim S ≤ ((d - sectionDim d α : ℕ) : WithBot ℕ∞) ↔ ∀ j, 2 ≤ j → j < d → alphaC j < α → coveringDim S ≤ ((d - j : ℕ) : WithBot ℕ∞) := by
  constructor
  · intro h j h1 h3 h4
    refine h.trans ?_
    have := le_sectionDim h1 h3 h4
    exact_mod_cast (by omega : d - sectionDim d α ≤ d - j)
  · intro h
    obtain ⟨h1, h3, h4⟩ := sectionDim_mem h2 hd hα
    exact h _ h1 h3 h4

theorem sectionDim_three (h2 : alphaC 2 = 0) {α : ℝ} (hα : 0 < α) : sectionDim 3 α = 2 := by
  have := sectionDim_mem h2 le_rfl hα; omega

theorem sectionDim_top (hd : 3 ≤ d) {α : ℝ} (hα : alphaC (d - 1) < α) : sectionDim d α = d - 1 := by
  have h1 : d - 1 ≤ sectionDim d α := le_sectionDim (by omega) (by omega) hα
  have h3 := (Nat.sSup_mem (s := {j : ℕ | 2 ≤ j ∧ j < d ∧ alphaC j < α}) ⟨d - 1, by omega, by omega, hα⟩ (finite_sections d α).bddAbove).2.1
  change sectionDim d α < d at h3
  omega

/-- At the threshold `α = α_c(j)` of a lower dimension the bound is `d - (j - 1)`: the inequality `α_c(j) < α` is strict. -/
theorem sectionDim_threshold (hm : StrictMonoOn alphaC (Ici 2)) {j : ℕ} (hj : 3 ≤ j) (hjd : j ≤ d) : sectionDim d (alphaC j) = j - 1 := by
  have h1 : j - 1 ≤ sectionDim d (alphaC j) := le_sectionDim (by omega) (by omega) (hm (mem_Ici.2 (by omega)) (mem_Ici.2 (by omega)) (by omega))
  have h3 := Nat.sSup_mem (s := {i : ℕ | 2 ≤ i ∧ i < d ∧ alphaC i < alphaC j}) ⟨j - 1, by omega, by omega, hm (mem_Ici.2 (by omega)) (mem_Ici.2 (by omega)) (by omega)⟩ (finite_sections d _).bddAbove
  change 2 ≤ sectionDim d (alphaC j) ∧ _ ∧ alphaC (sectionDim d (alphaC j)) < alphaC j at h3
  have h4 : sectionDim d (alphaC j) < j := by
    by_contra h
    exact absurd h3.2.2 (not_lt.2 (hm.monotoneOn (mem_Ici.2 (by omega)) (mem_Ici.2 h3.1) (not_lt.1 h)))
  omega

/-- "In particular the covering dimension is one": (1.4) gives it for `α ∈ (α_c(d-1), α_c(d)]`. -/
theorem dim_eq_one (hd : 3 ≤ d) {α : ℝ} (hα : alphaC (d - 1) < α) {S : Set (Space d)} (h : 1 ≤ coveringDim S ∧ coveringDim S ≤ ((d - sectionDim d α : ℕ) : WithBot ℕ∞)) : coveringDim S = 1 := by
  rw [sectionDim_top hd hα, show d - (d - 1) = 1 by omega] at h
  exact le_antisymm (by exact_mod_cast h.2) h.1

/-! ### Loops -/

/-- Dimension grows with the set for compact subsets. -/
theorem dim_le_of_embedding {X : Type*} [TopologicalSpace X] [CompactSpace X] {S : Set (Space d)} {f : X → Space d} (hf : Continuous f) (hi : Function.Injective f) (hS : ∀ x, f x ∈ S) : coveringDim X ≤ coveringDim S :=
  coveringDim_le_of_isClosedEmbedding ((hf.codRestrict hS).isClosedEmbedding fun _ _ h => hi (congrArg Subtype.val h))

instance : ConnectedSpace Circle := by
  have h : IsConnected (range Circle.exp) := isConnected_range Circle.exp.continuous
  have h1 : range Circle.exp = univ := eq_univ_of_forall fun z => ⟨Complex.arg z, Circle.exp_arg z⟩
  rw [h1] at h
  exact connectedSpace_iff_univ.2 h

theorem one_le_dim_of_loop {S : Set (Space d)} (γ : C(Circle, Space d)) (hi : Function.Injective γ) (hS : ∀ s, γ s ∈ S) : 1 ≤ coveringDim S := by
  have : Nontrivial Circle := ⟨⟨1, Circle.exp Real.pi, fun h => by
    have h1 := congrArg (fun z : Circle => (z : ℂ).re) h
    simp at h1
    norm_num at h1⟩⟩
  exact one_le_coveringDim_of_connected.trans (dim_le_of_embedding γ.continuous hi hS)

/-! ### Graphs -/

theorem graphPoint_fst {k : ℕ} (hk : k ≤ d) (v : Fin k → ℝ) (w : Fin (d - k) → ℝ) (i : Fin k) : graphPoint v w (Fin.castLE hk i) = v i := by
  simp [graphPoint]

theorem graphPoint_snd {k : ℕ} (hk : k ≤ d) (v : Fin k → ℝ) (w : Fin (d - k) → ℝ) (i : Fin (d - k)) : graphPoint v w (⟨k + i.1, by omega⟩ : Fin d) = w i := by
  simp [graphPoint]

theorem continuous_graphPoint {k : ℕ} : Continuous fun p : (Fin k → ℝ) × (Fin (d - k) → ℝ) => (graphPoint p.1 p.2 : Space d) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  by_cases h : i.1 < k
  · simp only [h, dite_true]; fun_prop
  · simp only [h, dite_false]; fun_prop

/-- The graph over a closed cube is a copy of the cube: from the first clause of Theorem 11.1 to the second. -/
theorem le_dim_of_graph {k : ℕ} (hk : k ≤ d) {a b : Fin k → ℝ} {f : (Fin k → ℝ) → Fin (d - k) → ℝ} (hf : ContinuousOn f (Icc a b)) {S : Set (Space d)} (hS : ∀ v ∈ Icc a b, graphPoint v (f v) ∈ S) :
    coveringDim (Icc a b) ≤ coveringDim S := by
  have : CompactSpace (Icc a b) := isCompact_iff_compactSpace.1 isCompact_Icc
  refine dim_le_of_embedding (f := fun v : Icc a b => graphPoint v.1 (f v.1)) (continuous_graphPoint.comp (continuous_subtype_val.prodMk (continuousOn_iff_continuous_domRestrict.1 hf))) (fun v v' h => ?_) fun v => hS _ v.2
  refine Subtype.ext (funext fun i => ?_)
  have h1 := congrArg (fun z : Space d => z (Fin.castLE hk i)) h
  simpa only [graphPoint_fst] using h1

/-! ### The Hausdorff dimension -/

theorem one_le_dimH_value {α : ℝ} (hd : 1 ≤ d) (h0 : 0 < α) (h : α ≤ √(2 * ((d : ℝ) - 1))) : 1 ≤ (d : ℝ) - α ^ 2 / 2 := by
  have h1 : (0 : ℝ) ≤ 2 * ((d : ℝ) - 1) := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h2 := (Real.le_sqrt h0.le h1).1 h
  linarith

end ThickPoints.ST2
