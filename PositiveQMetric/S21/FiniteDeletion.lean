import Mathlib.Data.Finset.Card

/-!
# SV-21.10: exact finite deletion

Theorem 13.46, paper p. 96, text lines 5082–5086. This is the finite
termination argument once equality of the two actual minima for an avoided
profile is proved. It preserves the full original gain, rather than replacing
it by a gain proportional to the final size. No equality of selected curves
is asserted.
-/

set_option autoImplicit false
namespace PositiveQMetric

/-- A finite deletion process with exact preservation of its value has a
stable output. `visits Z i` tests the selector recomputed for the set `Z`. -/
theorem s21_exists_stable_discount_output {ι V : Type*} (value : Finset ι → V)
    (visits : Finset ι → ι → Prop)
    (herase : ∀ (Z : Finset ι) (i : ι), i ∈ Z → ¬ visits Z i →
      ∃ W : Finset ι, W ⊂ Z ∧ value W = value Z)
    (I : Finset ι) :
    ∃ Z : Finset ι, Z ⊆ I ∧ value Z = value I ∧ ∀ i ∈ Z, visits Z i := by
  classical
  induction I using Finset.strongInduction with
  | H I ih =>
    by_cases hstable : ∀ i ∈ I, visits I i
    · exact ⟨I, Finset.Subset.refl I, rfl, hstable⟩
    · push Not at hstable
      obtain ⟨i, hi, hnot⟩ := hstable
      obtain ⟨W, hWI, hval⟩ := herase I i hi hnot
      obtain ⟨Z, hZW, hZval, hZstable⟩ := ih W hWI
      exact ⟨Z, hZW.trans hWI.subset, hZval.trans hval, hZstable⟩

end PositiveQMetric

#print axioms PositiveQMetric.s21_exists_stable_discount_output
