import PositiveQMetric.S06.SegmentRefinement
import Mathlib.Topology.Separation.Connected

/-!
# Removing constant edges from a finite connected segment presentation

Polygonal interpolation can produce constant chords. A nontrivial connected
finite segment union is nevertheless exactly the union of its nonconstant
segments: a remaining isolated vertex would separate the union. The existing
`SegmentRefinement.ofEdges` then supplies the required nondegenerate presentation.
-/

noncomputable section

open Set

namespace PositiveQMetric

/-- A preconnected set meeting a closed set cannot acquire additional points
from a finite set. -/
private theorem preconnected_subset_closed_of_finite_remainder
    {E : Type*} [TopologicalSpace E] [T1Space E] {S K B : Set E}
    (hS : IsPreconnected S) (hK : IsClosed K) (hB : B.Finite)
    (hsub : S ⊆ K ∪ B) (hSK : (S ∩ K).Nonempty) : S ⊆ K := by
  intro x hx
  by_contra hxK
  let R : Set E := K ∪ (B \ {x})
  have hR : IsClosed R := hK.union ((hB.subset sdiff_subset).isClosed)
  have hcov : S ⊆ {x} ∪ R := by
    intro y hy
    by_cases hyx : y = x
    · exact Or.inl hyx
    · rcases hsub hy with hyK | hyB
      · exact Or.inr (Or.inl hyK)
      · exact Or.inr (Or.inr ⟨hyB, hyx⟩)
  obtain ⟨y, hyS, hyK⟩ := hSK
  obtain ⟨z, hzS, hzx, hzR⟩ := isPreconnected_closed_iff.mp hS
    {x} R isClosed_singleton hR hcov ⟨x, hx, rfl⟩ ⟨y, hyS, Or.inl hyK⟩
  have hzx' : z = x := hzx
  subst z
  exact hzR.elim hxK (fun hz => hz.2 rfl)

/-- A finite connected segment union with at least one nonconstant segment
has exactly the same trace after constant segments are deleted. -/
theorem iUnion_segment_eq_nondegenerate {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (a b : ι → E) (hconn : IsConnected (⋃ i, segment ℝ (a i) (b i)))
    (hnonconstant : ∃ i, a i ≠ b i) :
    (⋃ i, segment ℝ (a i) (b i)) =
      ⋃ i : {i // a i ≠ b i}, segment ℝ (a i.val) (b i.val) := by
  classical
  let K : Set E := ⋃ i : {i // a i ≠ b i}, segment ℝ (a i.val) (b i.val)
  have hK : IsCompact K := isCompact_iUnion fun i => by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  have hsub : (⋃ i, segment ℝ (a i) (b i)) ⊆ K ∪ range a := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    by_cases hab : a i = b i
    · right
      have hxi : x = a i := by simpa only [hab, segment_same, mem_singleton_iff] using hi
      exact ⟨i, hxi.symm⟩
    · left
      exact mem_iUnion.mpr ⟨⟨i, hab⟩, hi⟩
  have hSK : ((⋃ i, segment ℝ (a i) (b i)) ∩ K).Nonempty := by
    obtain ⟨i, hi⟩ := hnonconstant
    exact ⟨a i, mem_iUnion.mpr ⟨i, left_mem_segment ℝ _ _⟩,
      mem_iUnion.mpr ⟨⟨i, hi⟩, left_mem_segment ℝ _ _⟩⟩
  apply Subset.antisymm
  · exact preconnected_subset_closed_of_finite_remainder hconn.isPreconnected
      hK.isClosed (finite_range a) hsub hSK
  · rintro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i.val, hi⟩

/-- Convert an arbitrary finite connected nontrivial segment presentation into
the project's nondegenerate polygonal-trace carrier, with exact trace equality. -/
theorem exists_polygonalTrace_eq_iUnion_segment {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (a b : ι → E) (hconn : IsConnected (⋃ i, segment ℝ (a i) (b i)))
    (hnonconstant : ∃ i, a i ≠ b i) :
    ∃ A : PolygonalTrace E, A.trace = ⋃ i, segment ℝ (a i) (b i) := by
  classical
  let F : Finset (E × E) := (Finset.univ.filter (fun i => a i ≠ b i)).image
    (fun i => (a i, b i))
  have hF : ∀ e ∈ F, e.1 ≠ e.2 := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_filter.mp hi).2
  refine ⟨SegmentRefinement.ofEdges F hF, ?_⟩
  rw [SegmentRefinement.ofEdges_trace,
    iUnion_segment_eq_nondegenerate a b hconn hnonconstant]
  ext x
  constructor
  · intro hx
    obtain ⟨e, he, hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
    exact mem_iUnion.mpr ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, hx⟩
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    apply mem_iUnion₂.mpr
    refine ⟨(a i.val, b i.val), Finset.mem_image.mpr ⟨i.val, ?_, rfl⟩, hi⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.property⟩

/-- Source interval coverage gives a nontrivial trace, which suffices for the
same exact polygonal-presentation conversion. -/
theorem exists_polygonalTrace_eq_iUnion_segment_of_nontrivial {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (a b : ι → E) (hconn : IsConnected (⋃ i, segment ℝ (a i) (b i)))
    (hnontrivial : (⋃ i, segment ℝ (a i) (b i)).Nontrivial) :
    ∃ A : PolygonalTrace E, A.trace = ⋃ i, segment ℝ (a i) (b i) := by
  apply exists_polygonalTrace_eq_iUnion_segment a b hconn
  by_contra! hab
  have hsub : (⋃ i, segment ℝ (a i) (b i)) ⊆ range a := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    have hxi : x = a i := by simpa only [hab i, segment_same, mem_singleton_iff] using hi
    exact ⟨i, hxi.symm⟩
  exact (hconn.isPreconnected.infinite_of_nontrivial hnontrivial)
    ((finite_range a).subset hsub)

end PositiveQMetric
