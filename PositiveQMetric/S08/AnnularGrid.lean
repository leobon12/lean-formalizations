import HigherDimLQGMetric.DGZ.Shell
import HigherDimLFPP.Perc.Clusters
import Mathlib.Tactic

/-!+# Connected finite annular lattices, including clipped coordinates

SV-08.9 and SV-08.11, the smooth fallback in (8.4), paper text lines
1720–1754. The held-coordinate construction stays in the actual finite
annulus. Rectangular coordinate bounds allow every signed orthant to use
the same argument. This is a deterministic lattice lemma, with no field input.
-/

noncomputable section
open Set Relation HigherDimLFPP.Perc HigherDimLQGMetric.DGZ

namespace PositiveQMetric

/-- A rectangular lattice box with the open inner coordinate cube removed. -/
def armAnnularGrid {d : ℕ} (lower upper : Zd d) (inner : ℤ) : Set (Zd d) :=
  {z | (∀ i, lower i ≤ z i ∧ z i ≤ upper i) ∧ ∃ i, inner ≤ |z i|}

/-- From any vertex, hold one exterior coordinate while setting a second to its
anchor value, then hold that second coordinate while setting the others. -/
theorem armAnnularGrid_route_to_anchor {d : ℕ} (hd : 2 ≤ d)
    (lower upper anchor : Zd d) (inner : ℤ)
    (hanchor : ∀ i, lower i ≤ anchor i ∧ anchor i ≤ upper i)
    (houter : ∀ i, inner ≤ |anchor i|) {x : Zd d}
    (hx : x ∈ armAnnularGrid lower upper inner) :
    ReflTransGen (StepIn (armAnnularGrid lower upper inner) LAdj) x anchor := by
  classical
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by intro h; have := congrArg Fin.val h; simp [i₀, i₁] at this
  let _ : Nontrivial (Fin d) := ⟨⟨i₀, i₁, hne⟩⟩
  obtain ⟨i, hi⟩ := hx.2
  obtain ⟨j, hji⟩ := exists_ne i
  let y := Function.update x j (anchor j)
  have hybox : ∀ k, lower k ≤ y k ∧ y k ≤ upper k := by
    intro k
    by_cases hk : k = j
    · subst k; simpa [y] using hanchor j
    · simpa [y, Function.update_of_ne hk] using hx.1 k
  have hyi : y i = x i := by exact Function.update_of_ne (Ne.symm hji) _ _
  have hyj : y j = anchor j := Function.update_self _ _ _
  have hxy : ReflTransGen (StepIn (armAnnularGrid lower upper inner) LAdj) x y := by
    apply reflTransGen_of_forall_between
    intro z hz
    refine ⟨fun k => ?_, i, ?_⟩
    · have hxk := hx.1 k
      have hyk := hybox k
      have hzk := hz k
      omega
    · have hzi := hz i
      rw [hyi, min_self, max_self] at hzi
      have heq : z i = x i := by omega
      simpa [heq] using hi
  have hya : ReflTransGen (StepIn (armAnnularGrid lower upper inner) LAdj) y anchor := by
    apply reflTransGen_of_forall_between
    intro z hz
    refine ⟨fun k => ?_, j, ?_⟩
    · have hyk := hybox k
      have hak := hanchor k
      have hzk := hz k
      omega
    · have hzj := hz j
      rw [hyj, min_self, max_self] at hzj
      have heq : z j = anchor j := by omega
      simpa [heq] using houter j
  exact hxy.trans hya

/-- All vertices of the finite annular grid are connected inside that grid. -/
theorem armAnnularGrid_connected {d : ℕ} (hd : 2 ≤ d)
    (lower upper anchor : Zd d) (inner : ℤ)
    (hanchor : ∀ i, lower i ≤ anchor i ∧ anchor i ≤ upper i)
    (houter : ∀ i, inner ≤ |anchor i|) :
    ConnIn (armAnnularGrid lower upper inner) LAdj := by
  intro x hx y hy
  have hxa := armAnnularGrid_route_to_anchor hd lower upper anchor inner hanchor houter hx
  have hya := armAnnularGrid_route_to_anchor hd lower upper anchor inner hanchor houter hy
  exact hxa.trans (reflTransGen_lAdj_symm hya)

/-- Finiteness is obtained from the existing product-box conventions. -/
theorem armAnnularGrid_finite {d : ℕ} (lower upper : Zd d) (inner : ℤ) :
    (armAnnularGrid lower upper inner).Finite := by
  classical
  let S := Fintype.piFinset (fun i => Finset.Icc (lower i) (upper i))
  apply S.finite_toSet.subset
  intro z hz
  exact Fintype.mem_piFinset.mpr (fun i => Finset.mem_Icc.mpr (hz.1 i))

/-- The exact containing-box count; clipping and removing the inner cube
can only reduce the number of vertices. -/
theorem armAnnularGrid_card_le {d : ℕ} (lower upper : Zd d) (inner : ℤ) (R : ℕ)
    (hbound : ∀ i, -(R : ℤ) ≤ lower i ∧ upper i ≤ R) :
    (armAnnularGrid_finite lower upper inner).toFinset.card ≤ (2 * R + 1) ^ d := by
  classical
  rw [← card_boxF (0 : Zd d) R]
  apply Finset.card_le_card
  intro z hz
  have hz' := (armAnnularGrid_finite lower upper inner).mem_toFinset.mp hz
  apply mem_boxF.mpr
  intro i
  simp only [Pi.zero_apply, sub_zero, abs_le]
  exact ⟨(hbound i).1.trans (hz'.1 i).1, (hz'.1 i).2.trans (hbound i).2⟩

end PositiveQMetric

#print axioms PositiveQMetric.armAnnularGrid_connected
#print axioms PositiveQMetric.armAnnularGrid_card_le
