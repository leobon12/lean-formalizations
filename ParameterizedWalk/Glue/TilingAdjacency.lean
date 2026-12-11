import ParameterizedWalk.Tiling.Poincare

/-!
# Glue: adjacency of the tiling graph is positivity of the contact area (PW-GLUE1, request Q60)

The paper's Definition 1.0 declares `v ∼ w` when `vol_{d-1}(P_v ∩ P_w) > 0`; the frozen surface uses BRG's `TilingData.adj` (`v ≠ w` and
`P_v ∩ P_w` nonempty of affine dimension `d - 1`). This file proves that the two agree, in both directions:
`adj_iff_facetVolume_pos`.
-/

open MeasureTheory Set Module
open scoped ENNReal

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ} (T : OrthogonalTiling d)

/-- Two distinct cells have a contact with empty interior. -/
lemma interior_facet_eq_empty {v w : T.V} (hvw : v ≠ w) : interior (T.facet v w) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro y hy
  have hy' : y ∈ interior (T.cell v).carrier ∩ interior (T.cell w).carrier := by
    rwa [← interior_inter]
  exact (Set.disjoint_left.1 (T.interiors_pairwise_disjoint hvw)) hy'.1 hy'.2

/-- The contact of two distinct cells has affine dimension less than `d`. -/
lemma finrank_direction_facet_ne {v w : T.V} (hvw : v ≠ w) (hne : (T.facet v w).Nonempty) :
    finrank ℝ (affineSpan ℝ (T.facet v w)).direction ≠ d := by
  intro h
  have hconv : Convex ℝ (T.facet v w) := (T.cell v).convex.inter (T.cell w).convex
  have htop : (affineSpan ℝ (T.facet v w)).direction = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [h, finrank_euclideanSpace_fin])
  have hspan : affineSpan ℝ (T.facet v w) = ⊤ :=
    (AffineSubspace.direction_eq_top_iff_of_nonempty (hne.affineSpan ℝ)).1 htop
  have hint := hconv.interior_nonempty_iff_affineSpan_eq_top.2 hspan
  rw [interior_facet_eq_empty T hvw] at hint
  exact hint.ne_empty rfl

/-- A contact of affine dimension less than `d - 1` is `H^{d-1}`-null. -/
lemma facetVolume_eq_zero_of_finrank_lt {v w : T.V}
    (hlt : finrank ℝ (affineSpan ℝ (T.facet v w)).direction < d - 1) : T.facetVolume v w = 0 := by
  have hnull : μH[((d - 1 : ℕ) : ℝ)] (T.facet v w) = 0 :=
    hausdorffMeasure_eq_zero_of_sub_mem (K := (affineSpan ℝ (T.facet v w)).direction)
      (fun x hx y hy => AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hx) (subset_affineSpan ℝ _ hy))
      (by exact_mod_cast hlt)
  change μHE[d - 1] (T.facet v w) = 0
  rw [Measure.euclideanHausdorffMeasure_def]
  simp [hnull]

/-- **Paper Definition 1.0** (request Q60): for distinct cells, the BRG adjacency (contact of affine dimension
`d - 1`) is the paper's `vol_{d-1}(P_v ∩ P_w) > 0`. The direction from left to right is BRG's
`TilingData.facetVolume_pos_lt_top`. -/
theorem adj_iff_facetVolume_pos {v w : T.V} (hvw : v ≠ w) : T.adj v w ↔ 0 < T.facetVolume v w := by
  refine ⟨fun h => (T.toTilingData.facetVolume_pos_lt_top h).1, fun hpos => ⟨hvw, ?_⟩⟩
  have hne : (T.facet v w).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have h0 : T.facetVolume v w = 0 := by
      change μHE[d - 1] (T.facet v w) = 0
      rw [hemp, measure_empty]
    rw [h0] at hpos
    exact lt_irrefl 0 hpos
  refine ⟨hne, ?_⟩
  have hle : finrank ℝ (affineSpan ℝ (T.facet v w)).direction ≤ d := by
    simpa using Submodule.finrank_le (affineSpan ℝ (T.facet v w)).direction
  have hne' := finrank_direction_facet_ne T hvw hne
  by_contra hcon
  have hlt : finrank ℝ (affineSpan ℝ (T.facet v w)).direction < d - 1 := by
    change finrank ℝ (affineSpan ℝ (T.facet v w)).direction ≠ d - 1 at hcon
    omega
  rw [facetVolume_eq_zero_of_finrank_lt T hlt] at hpos
  exact lt_irrefl 0 hpos

end ParameterizedWalk
