import PositiveQMetric.S18.AssemblyEndpointCost

/-!
# Nesting of shortcuts in restoration windows from a region dichotomy

`hybridLedgerData_of_obligations` asks for **nesting**: every active shortcut of a label outside
`Z` misses all restoration windows of `Z` or lies inside one. Take the window of `i ∈ Z` to run
from the first to the last time the common path is in a region `B_i` (its endpoints in `B_i`, no
visit of `B_i` outside it). If each activity region is either inside `B_i` or disjoint from it,
nesting holds (`nest_of_region`, `hnest_of_regions`).
-/

set_option autoImplicit false
noncomputable section
open Set

namespace PositiveQMetric

/-- **One window**: a shortcut inside an activity region that is inside or disjoint from the
window's region lies inside the window or misses it. -/
theorem nest_of_region {X : Type*} (P : ℝ → X) {L ra rb sa sb : ℝ} (B U : Set X)
    (hsab : sa ≤ sb) (hra : P ra ∈ B) (hrb : P rb ∈ B)
    (hout : ∀ τ ∈ Icc 0 L, P τ ∈ B → τ ∈ Icc ra rb) (hsub : 0 ≤ sa ∧ sb ≤ L)
    (hmaps : MapsTo P (Icc sa sb) U) (hdich : U ⊆ B ∨ Disjoint U B) :
    Disjoint (Icc sa sb) (Icc ra rb) ∨ (ra ≤ sa ∧ sb ≤ rb) := by
  rcases hdich with hUB | hUB
  · right
    have h1 := hout sa ⟨hsub.1, hsab.trans hsub.2⟩ (hUB (hmaps ⟨le_rfl, hsab⟩))
    have h2 := hout sb ⟨hsub.1.trans hsab, hsub.2⟩ (hUB (hmaps ⟨hsab, le_rfl⟩))
    exact ⟨h1.1, h2.2⟩
  · have hra' : ra ∉ Icc sa sb := fun h => Set.disjoint_left.mp hUB (hmaps h) hra
    have hrb' : rb ∉ Icc sa sb := fun h => Set.disjoint_left.mp hUB (hmaps h) hrb
    simp only [mem_Icc, not_and_or, not_le] at hra' hrb'
    by_cases h1 : sb < ra
    · left
      exact Set.disjoint_left.mpr fun τ hτ hτ' => by linarith [hτ.2, hτ'.1]
    · rw [not_lt] at h1
      -- `ra < sa`
      have hrasa : ra < sa := by
        rcases hra' with h | h
        · exact h
        · linarith
      by_cases h2 : rb < sa
      · left
        exact Set.disjoint_left.mpr fun τ hτ hτ' => by linarith [hτ.1, hτ'.2]
      · rw [not_lt] at h2
        have hsbrb : sb < rb := by
          rcases hrb' with h | h
          · linarith
          · exact h
        right; exact ⟨hrasa.le, hsbrb.le⟩

/-- **Nesting for an output family** from the regions of its labels' windows. -/
theorem hnest_of_regions {X α : Type*} [DecidableEq α] (P : ℝ → X) {L : ℝ}
    (fam : Finset (Finset α)) (activeOf : Finset α → Finset α) (sa sb : α → ℝ) (U : α → Set X)
    (hsab : ∀ j ∈ fam.biUnion activeOf, sa j ≤ sb j)
    (hsub : ∀ j ∈ fam.biUnion activeOf, 0 ≤ sa j ∧ sb j ≤ L)
    (hmaps : ∀ j ∈ fam.biUnion activeOf, MapsTo P (Icc (sa j) (sb j)) (U j))
    (B : α → Set X) (ra rb : Finset α → α → ℝ)
    (hra : ∀ Z ∈ fam, ∀ i ∈ Z, P (ra Z i) ∈ B i) (hrb : ∀ Z ∈ fam, ∀ i ∈ Z, P (rb Z i) ∈ B i)
    (hout : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ τ ∈ Icc 0 L, P τ ∈ B i → τ ∈ Icc (ra Z i) (rb Z i))
    (hdich : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ j ∈ fam.biUnion activeOf \ Z, U j ⊆ B i ∨ Disjoint (U j) (B i)) :
    ∀ Z ∈ fam, ∀ j ∈ fam.biUnion activeOf \ Z,
      (∀ i ∈ Z, Disjoint (Icc (sa j) (sb j)) (Icc (ra Z i) (rb Z i))) ∨
        ∃ i ∈ Z, ra Z i ≤ sa j ∧ sb j ≤ rb Z i := by
  intro Z hZ j hj
  have hjA := (Finset.mem_sdiff.mp hj).1
  by_cases hin : ∃ i ∈ Z, ra Z i ≤ sa j ∧ sb j ≤ rb Z i
  · exact Or.inr hin
  · left
    intro i hi
    rcases nest_of_region P (B i) (U j) (hsab j hjA) (hra Z hZ i hi) (hrb Z hZ i hi)
      (hout Z hZ i hi) (hsub j hjA) (hmaps j hjA) (hdich Z hZ i hi j hj) with h | h
    · exact h
    · exact absurd ⟨i, hi, h⟩ hin

end PositiveQMetric

#print axioms PositiveQMetric.nest_of_region
#print axioms PositiveQMetric.hnest_of_regions
