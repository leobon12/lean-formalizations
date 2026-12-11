import SupercriticalLQGUniqueness.Uniqueness.BiLipschitz.Barrier.Barrier
import Mathlib.Logic.Encodable.Lattice

/-!
# Sierpiński's closed interval partition theorem

Lemma B.1 of `source/positive-q-metric-2026-11-16.pdf`, pages 104–105
(text lines 5518–5545). The closed-cover form is used on page 53
(text lines 2803–2804) to put a curve in one bounded radial band.

The nested-interval proof is reused from the proved planar uniqueness library;
the result itself involves only the topology of a real compact interval.
-/

set_option autoImplicit false

open Set
open scoped Function

namespace PositiveQMetric.Appendix

/-- Lemma B.1 (closed-cover form), paper pages 104–105: a compact real interval
covered by countably many pairwise disjoint closed sets lies in one member.
Empty members and degenerate intervals are allowed. -/
theorem sierpinski_Icc {a b : ℝ} (F : ℕ → Set ℝ)
    (hclosed : ∀ n, IsClosed (F n)) (hdisjoint : Pairwise (Disjoint on F))
    (hcover : Icc a b ⊆ ⋃ n, F n) : ∃ n, Icc a b ⊆ F n := by
  exact SupercriticalLQGUniqueness.Uniqueness.BiLipschitz.Barrier.sierpinski_Icc
    F hclosed hdisjoint hcover

/-- Lemma B.1 (relative closed-cover form), paper pages 104–105: a countable
pairwise disjoint relatively closed cover of a nonempty compact real interval
has a member equal to the interval. The index type is arbitrary and countable;
individual members may be empty. -/
theorem sierpinski_Icc_relative {ι : Type*} [Countable ι] {a b : ℝ} (hab : a ≤ b)
    (F : ι → Set (Icc a b)) (hclosed : ∀ i, IsClosed (F i))
    (hdisjoint : Pairwise (Disjoint on F)) (hcover : ⋃ i, F i = univ) :
    ∃ i, F i = univ := by
  classical
  let : Encodable ι := Encodable.ofCountable ι
  let E : ι → Set ℝ := fun i => Subtype.val '' F i
  have hEclosed : ∀ i, IsClosed (E i) := fun i =>
    isClosed_Icc.isClosedMap_subtype_val _ (hclosed i)
  have hEdisjoint : Pairwise (Disjoint on E) := fun i j hij =>
    disjoint_image_of_injective Subtype.val_injective (hdisjoint hij)
  have hEcover : Icc a b ⊆ ⋃ i, E i := by
    intro x hx
    have hmem : (⟨x, hx⟩ : Icc a b) ∈ ⋃ i, F i := by rw [hcover]; trivial
    obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
    exact mem_iUnion.mpr ⟨i, ⟨⟨x, hx⟩, hi, rfl⟩⟩
  let G : ℕ → Set ℝ := fun n => ⋃ i ∈ Encodable.decode₂ ι n, E i
  have hGclosed : ∀ n, IsClosed (G n) := fun n =>
    Encodable.iUnion_decode₂_cases (f := E) (C := IsClosed) (n := n)
      isClosed_empty hEclosed
  have hGdisjoint : Pairwise (Disjoint on G) :=
    Encodable.iUnion_decode₂_disjoint_on hEdisjoint
  have hGcover : Icc a b ⊆ ⋃ n, G n := by
    simpa only [G, Encodable.iUnion_decode₂] using hEcover
  obtain ⟨n, hn⟩ := sierpinski_Icc G hGclosed hGdisjoint hGcover
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hn ⟨le_rfl, hab⟩)
  obtain ⟨hdecode, _⟩ := mem_iUnion.mp hi
  have hGi : G n = E i := by
    rw [← Encodable.mem_decode₂.mp hdecode]
    simp [G, Encodable.decode₂_encode]
  rw [hGi] at hn
  refine ⟨i, eq_univ_of_forall fun x => ?_⟩
  obtain ⟨y, hy, hyx⟩ := hn x.property
  exact (Subtype.ext hyx : y = x) ▸ hy

/-- Lemma B.1, paper pages 104–105: a partition of a nonempty compact real
interval into countably many pairwise disjoint nonempty relatively closed sets
has exactly one member. That member is the whole interval. -/
theorem countable_closed_partition_Icc_unique {ι : Type*} [Countable ι]
    {a b : ℝ} (hab : a ≤ b) (F : ι → Set (Icc a b))
    (hclosed : ∀ i, IsClosed (F i)) (hdisjoint : Pairwise (Disjoint on F))
    (hnonempty : ∀ i, (F i).Nonempty) (hcover : ⋃ i, F i = univ) :
    ∃ i, F i = univ ∧ ∀ j, j = i := by
  obtain ⟨i, hi⟩ := sierpinski_Icc_relative hab F hclosed hdisjoint hcover
  refine ⟨i, hi, fun j => ?_⟩
  by_contra hji
  obtain ⟨x, hx⟩ := hnonempty j
  have hxi : x ∈ F i := by rw [hi]; trivial
  exact disjoint_left.mp (hdisjoint hji) hx hxi

end PositiveQMetric.Appendix

#print axioms PositiveQMetric.Appendix.sierpinski_Icc
#print axioms PositiveQMetric.Appendix.sierpinski_Icc_relative
#print axioms PositiveQMetric.Appendix.countable_closed_partition_Icc_unique
