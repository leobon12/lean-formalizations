import ParameterizedWalk.Frozen.StarCell

/-!
# Lemma 8.8: star cells of Voronoi tessellations (packet PW2-W)

Revised paper (7 Dec 2026), Lemma 8.8, PDF p. 52: "For a Voronoi tessellation formed from a set of points `V`,
`diam(Q_v) ≤ 4 diam(P_v)` for any `v ∈ V`."

The proof uses only the bisector property of the contacts: `‖y - v‖ = ‖y - w‖` for `y ∈ P_v ∩ P_w`, `w ∼ v`
(`HasBisectorContacts`). A point `x = (1 - t) w + t y` of the pyramid `Conv(w, P_v ∩ P_w)` satisfies
`‖x - y‖ = (1 - t)‖w - y‖ ≤ ‖w - y‖ = ‖v - y‖ ≤ diam P_v` (8.17), so `‖x - v‖ ≤ 2 diam P_v` on all of `Q_v`
(`norm_sub_pos_le_of_mem_starCell`) and `diam Q_v ≤ 4 diam P_v` (`ediam_starCell_le`). Every tiling whose cells are the
Voronoi cells of a common point set (`IsVoronoiTilingOf`, also for sub-collections of a Voronoi tessellation) has
bisector contacts.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace ParameterizedWalk.Whitney

open BouRabeeGwynne

variable {d : ℕ}

/-- The contacts of `T` are on bisectors: `‖y - v‖ = ‖y - w‖` for `y ∈ P_v ∩ P_w` and `w ∼ v`. -/
def HasBisectorContacts (T : OrthogonalTiling d) : Prop :=
  ∀ v, ∀ w ∈ T.neighbors v, ∀ y ∈ T.facet v w, ‖y - T.pos v‖ = ‖y - T.pos w‖

/-- The cells of `T` are the Voronoi cells, in the point set `S`, of the vertices: `P_v = {x : ‖x - v‖ ≤ ‖x - q‖ ∀ q ∈ S}`,
with every vertex in `S` (`S` = the vertex set for a Voronoi tessellation; a larger `S` for a sub-collection of one). -/
def IsVoronoiTilingOf (T : OrthogonalTiling d) (S : Set (Euc d)) : Prop :=
  (∀ v, T.pos v ∈ S) ∧ ∀ v, (T.cell v).carrier = {x | ∀ q ∈ S, ‖x - T.pos v‖ ≤ ‖x - q‖}

lemma IsVoronoiTilingOf.hasBisectorContacts {T : OrthogonalTiling d} {S : Set (Euc d)} (h : IsVoronoiTilingOf T S) :
    HasBisectorContacts T := by
  intro v w _ y hy
  have hv : y ∈ (T.cell v).carrier := hy.1
  have hw : y ∈ (T.cell w).carrier := hy.2
  rw [h.2 v] at hv
  rw [h.2 w] at hw
  exact le_antisymm (hv _ (h.1 w)) (hw _ (h.1 v))

/-- **(8.17)**: every point of `Q_v` is within `2 diam(P_v)` of `v`. -/
theorem norm_sub_pos_le_of_mem_starCell {T : OrthogonalTiling d} (hT : HasBisectorContacts T) (v : T.V)
    {x : Euc d} (hx : x ∈ starCell T v) : ‖x - T.pos v‖ ≤ 2 * Metric.diam (T.cell v).carrier := by
  have hb : Bornology.IsBounded (T.cell v).carrier := (T.cell v).compact.isBounded
  have hpv : T.pos v ∈ (T.cell v).carrier := interior_subset (T.pos_mem_interior v)
  have hself : ∀ z ∈ (T.cell v).carrier, ‖z - T.pos v‖ ≤ Metric.diam (T.cell v).carrier := fun z hz => by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hb hz hpv
  have hD : 0 ≤ Metric.diam (T.cell v).carrier := Metric.diam_nonneg
  rcases hx with hx | hx
  · linarith [hself x hx]
  obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 hx
  rcases hxw with hxw | hxw
  · linarith [hself x (T.toTilingData.cellPyramid_subset_cell v w hxw)]
  -- `x` lies in the pyramid `Conv(w, P_w ∩ P_v)`
  have hne : (T.toTilingData.facet w v).Nonempty := by
    obtain ⟨-, hfac, -⟩ := hw
    rw [T.toTilingData.facet_symm]
    exact hfac
  have hxw' : x ∈ convexHull ℝ (insert (T.pos w) (T.toTilingData.facet w v)) := hxw
  rw [convexHull_insert_eq_segment_image (T.pos w) (T.toTilingData.facet_convex w v) hne] at hxw'
  obtain ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩ := hxw'
  have hyv : y ∈ (T.cell v).carrier := hy.2
  have hbis : ‖y - T.pos v‖ = ‖y - T.pos w‖ := hT v w hw y ⟨hy.2, hy.1⟩
  have h1 : ‖(1 - t) • T.pos w + t • y - y‖ ≤ ‖y - T.pos w‖ := by
    have e : (1 - t) • T.pos w + t • y - y = (1 - t) • (T.pos w - y) := by
      rw [smul_sub, sub_smul, sub_smul, one_smul, one_smul]
      abel
    rw [e, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]), norm_sub_rev]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])
  have h2 : ‖(1 - t) • T.pos w + t • y - T.pos v‖ ≤
      ‖(1 - t) • T.pos w + t • y - y‖ + ‖y - T.pos v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  have h3 := hself y hyv
  linarith

/-- The star cell lies in the closed ball of radius `2 diam(P_v)` about `v`. -/
lemma starCell_subset_closedBall {T : OrthogonalTiling d} (hT : HasBisectorContacts T) (v : T.V) :
    starCell T v ⊆ closedBall (T.pos v) (2 * Metric.diam (T.cell v).carrier) := fun x hx => by
  rw [mem_closedBall, dist_eq_norm]
  exact norm_sub_pos_le_of_mem_starCell hT v hx

/-- **`diam(Q_v) ≤ 4 diam(P_v)`** (in `ℝ≥0∞`) for tilings with bisector contacts. -/
theorem ediam_starCell_le {T : OrthogonalTiling d} (hT : HasBisectorContacts T) (v : T.V) :
    Metric.ediam (starCell T v) ≤ 4 * Metric.ediam (T.cell v).carrier := by
  have hb : Bornology.IsBounded (T.cell v).carrier := (T.cell v).compact.isBounded
  rw [← ENNReal.ofReal_toReal ((Metric.isBounded_iff_ediam_ne_top).1 hb), ← ENNReal.ofReal_ofNat 4,
    ← ENNReal.ofReal_mul (by norm_num)]
  refine Metric.ediam_le fun x hx y hy => ?_
  rw [edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := norm_sub_pos_le_of_mem_starCell hT v hx
  have h2 := norm_sub_pos_le_of_mem_starCell hT v hy
  rw [dist_eq_norm]
  have h3 : ‖x - y‖ ≤ ‖x - T.pos v‖ + ‖y - T.pos v‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, dist_comm y]
    exact dist_triangle _ _ _
  change ‖x - y‖ ≤ 4 * Metric.diam (T.cell v).carrier
  linarith

/-- `diam(Q_v) ≤ 4 diam(P_v)` in `ℝ`, the star cell being bounded. -/
theorem diam_starCell_le {T : OrthogonalTiling d} (hT : HasBisectorContacts T) (v : T.V) :
    Metric.diam (starCell T v) ≤ 4 * Metric.diam (T.cell v).carrier := by
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy => ?_
  have h1 := norm_sub_pos_le_of_mem_starCell hT v hx
  have h2 := norm_sub_pos_le_of_mem_starCell hT v hy
  have h3 : dist x y ≤ ‖x - T.pos v‖ + ‖y - T.pos v‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, dist_comm y]
    exact dist_triangle _ _ _
  linarith

end ParameterizedWalk.Whitney
