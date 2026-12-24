import ChargeContinuity.C3Meas
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# `StC3`, part 3: a path through finitely many pieces with connected union

`exists_chain_path`: two points of a component of finitely many paths (joined if their images meet) are joined by one path in the union, whose weighted length measure is at most the sum of those of the pieces.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory PositiveQMetric StrongConfluence
open StrongConfluence.Tkt (Reg)
open ChargeContinuity.Skel (IsPath)
open ChargeContinuity.Skel.Sec3 (pathMeas)
open scoped ENNReal

namespace ChargeContinuity.C3
variable {d : ℕ} {D : ExtMetric (Space d)} {w : Space d → ℝ} {P Q : ℝ → Space d} {u v u' v' : ℝ} {x y : Space d}

/-- two paths, one after the other -/
theorem exists_glue (hD : Reg D) (w : Space d → ℝ) (hP : IsPath D P u v) (hQ : IsPath D Q u' v') (hj : P v = Q u') :
    ∃ (R : ℝ → Space d) (e e' : ℝ), IsPath D R e e' ∧ R e = P u ∧ R e' = Q v' ∧ R '' Icc e e' ⊆ P '' Icc u v ∪ Q '' Icc u' v' ∧
      ∀ A, MeasurableSet A → pathMeas D w R e e' A = pathMeas D w P u v A + pathMeas D w Q u' v' A := by
  classical
  set c := u' - v with hc
  have hQ' := isPath_shift hQ c
  have h0 : u' - c = v := by rw [hc]; ring
  rw [h0] at hQ'
  set e' := v' - c with he'
  have hve : v ≤ e' := hQ'.curve.1
  set R : ℝ → Space d := fun r => if r ≤ v then P r else Q (r + c) with hR
  have h1 : EqOn P R (Icc u v) := fun r hr => (ite_eq_left hr.2).symm
  have h2 : EqOn (fun r => Q (r + c)) R (Icc v e') := fun r hr => by
    rcases hr.1.eq_or_lt with h3 | h3
    · subst h3
      rw [hR]; dsimp only
      rw [ite_eq_left le_rfl, hj]; congr 1; rw [hc]; ring
    · exact (ite_eq_right (not_le.2 h3)).symm
  have p1 := isPath_congr hP h1
  have p2 := isPath_congr hQ' h2
  have hpath : IsPath D R u e' := by
    refine ⟨⟨hP.curve.1.trans hve, ?_⟩, ?_⟩
    · rw [← Icc_union_Icc_eq_Icc hP.curve.1 hve]
      exact p1.curve.2.union_of_isClosed p2.curve.2 isClosed_Icc isClosed_Icc
    · rw [← D.len_add R hP.curve.1 hve]; exact ENNReal.add_ne_top.2 ⟨p1.finite, p2.finite⟩
  refine ⟨R, u, e', hpath, (h1 (left_mem_Icc.2 hP.curve.1)).symm, ?_, ?_, fun A hA => ?_⟩
  · rw [← h2 (right_mem_Icc.2 hve)]; dsimp only; rw [he', sub_add_cancel]
  · rintro _ ⟨r, hr, rfl⟩
    rcases le_total r v with h3 | h3
    · exact Or.inl ⟨r, ⟨hr.1, h3⟩, h1 ⟨hr.1, h3⟩⟩
    · refine Or.inr ⟨r + c, ⟨by linarith, by linarith [hr.2]⟩, h2 ⟨h3, hr.2⟩⟩
  · rw [pathMeas_split hD hpath hP.curve.1 hve hA, pathMeas_congr hD hP h1 hA, pathMeas_congr hD hQ' h2 hA]
    have h4 := pathMeas_shift (w := w) hD hQ c hA
    rw [h0] at h4
    rw [h4]

/-- two points of one path -/
theorem exists_within (hD : Reg D) (w : Space d → ℝ) (hP : IsPath D P u v) (hx : x ∈ P '' Icc u v) (hy : y ∈ P '' Icc u v) :
    ∃ (R : ℝ → Space d) (e e' : ℝ), IsPath D R e e' ∧ R e = x ∧ R e' = y ∧ R '' Icc e e' ⊆ P '' Icc u v ∧ ∀ A, MeasurableSet A → pathMeas D w R e e' A ≤ pathMeas D w P u v A := by
  obtain ⟨s, hs, rfl⟩ := hx
  obtain ⟨t, ht, rfl⟩ := hy
  rcases le_total s t with h | h
  · exact ⟨P, s, t, A7.isPath_sub hP hs.1 h ht.2, rfl, rfl, image_mono (Icc_subset_Icc hs.1 ht.2), fun A hA => pathMeas_sub_le hD hP hs.1 h ht.2 hA⟩
  · have h1 := A7.isPath_sub hP ht.1 h hs.2
    refine ⟨fun r => P (-r), -s, -t, isPath_neg h1, by dsimp only; rw [neg_neg], by dsimp only; rw [neg_neg], ?_, fun A hA => ?_⟩
    · rintro _ ⟨r, hr, rfl⟩
      exact ⟨-r, ⟨by linarith [hr.2, ht.1], by linarith [hr.1, hs.2]⟩, rfl⟩
    · rw [pathMeas_neg hD h1 hA]; exact pathMeas_sub_le hD hP ht.1 h hs.2 hA

section Fam
variable {ι : Type*} {R : ι → ℝ → Space d} {a b : ι → ℝ}

/-- `i`, `j` are joined if the images of the two paths meet -/
def meetG (R : ι → ℝ → Space d) (a b : ι → ℝ) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ (R i '' Icc (a i) (b i) ∩ R j '' Icc (a j) (b j)).Nonempty
  symm := ⟨fun i j h => ⟨h.1.symm, by rw [inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

theorem reachable_of_meet {i j : ι} (h : (R i '' Icc (a i) (b i) ∩ R j '' Icc (a j) (b j)).Nonempty) : (meetG R a b).Reachable i j := by
  by_cases hij : i = j
  · subst hij; exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable (show (meetG R a b).Adj i j from ⟨hij, h⟩)

open Classical in
theorem exists_walk_path (hD : Reg D) (w : Space d → ℝ) (hR : ∀ i, IsPath D (R i) (a i) (b i)) {i j : ι} (W : (meetG R a b).Walk i j) : W.IsPath → ∀ x ∈ R i '' Icc (a i) (b i), ∀ y ∈ R j '' Icc (a j) (b j),
    ∃ (S : ℝ → Space d) (e e' : ℝ), IsPath D S e e' ∧ S e = x ∧ S e' = y ∧ S '' Icc e e' ⊆ ⋃ k ∈ W.support, R k '' Icc (a k) (b k) ∧
      ∀ A, MeasurableSet A → pathMeas D w S e e' A ≤ ∑ k ∈ W.support.toFinset, pathMeas D w (R k) (a k) (b k) A := by
  induction W with
  | nil =>
    intro _ x hx y hy
    obtain ⟨S, e, e', h1, h2, h3, h4, h5⟩ := exists_within hD w (hR _) hx hy
    exact ⟨S, e, e', h1, h2, h3, by simpa using h4, by simpa using h5⟩
  | @cons i k j hadj W ih =>
    intro hW x hx y hy
    obtain ⟨hW', hi⟩ := (SimpleGraph.Walk.cons_isPath_iff _ _).1 hW
    obtain ⟨z, hz, hz'⟩ := hadj.2
    obtain ⟨S, e, e', h1, h2, h3, h4, h5⟩ := ih hW' z hz' y hy
    obtain ⟨T, r, r', k1, k2, k3, k4, k5⟩ := exists_within hD w (hR i) hx hz
    obtain ⟨U, t, t', m1, m2, m3, m4, m5⟩ := exists_glue hD w k1 h1 (k3.trans h2.symm)
    refine ⟨U, t, t', m1, m2.trans k2, m3.trans h3, m4.trans ?_, fun A hA => ?_⟩
    · refine union_subset (k4.trans ?_) (h4.trans ?_)
      · exact subset_biUnion_of_mem (u := fun k => R k '' Icc (a k) (b k)) (show i ∈ (SimpleGraph.Walk.cons hadj W).support by simp)
      · exact biUnion_subset_biUnion_left fun l (hl : l ∈ W.support) => show l ∈ (SimpleGraph.Walk.cons hadj W).support by
          rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hl
    · rw [m5 A hA, SimpleGraph.Walk.support_cons, List.toFinset_cons, Finset.sum_insert (by simpa using hi)]
      exact add_le_add (k5 A hA) (h5 A hA)

open Classical in
/-- **One path in a component of finitely many pieces.** -/
theorem exists_chain_path [Fintype ι] (hD : Reg D) (w : Space d → ℝ) (hR : ∀ i, IsPath D (R i) (a i) (b i)) {i j : ι} (hij : (meetG R a b).Reachable i j)
    (hx : x ∈ R i '' Icc (a i) (b i)) (hy : y ∈ R j '' Icc (a j) (b j)) :
    ∃ (S : ℝ → Space d) (e e' : ℝ), IsPath D S e e' ∧ S e = x ∧ S e' = y ∧ (∀ z ∈ S '' Icc e e', ∃ k, (meetG R a b).Reachable i k ∧ z ∈ R k '' Icc (a k) (b k)) ∧
      ∀ A, MeasurableSet A → pathMeas D w S e e' A ≤ ∑ k ∈ Finset.univ.filter fun k => (meetG R a b).Reachable i k, pathMeas D w (R k) (a k) (b k) A := by
  obtain ⟨W, hW⟩ := hij.exists_isPath
  obtain ⟨S, e, e', h1, h2, h3, h4, h5⟩ := exists_walk_path hD w hR W hW x hx y hy
  refine ⟨S, e, e', h1, h2, h3, fun z hz => ?_, fun A hA => (h5 A hA).trans (Finset.sum_le_sum_of_subset fun k hk => ?_)⟩
  · obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.1 (h4 hz)
    exact ⟨k, ⟨W.takeUntil k hk⟩, hzk⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨W.takeUntil k (List.mem_toFinset.1 hk)⟩⟩

end Fam
end ChargeContinuity.C3
