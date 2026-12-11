import ParameterizedWalk.LInfty.FluxGeometry
import ParameterizedWalk.Path.TilingCrossings

/-!
# Glue: the mesh assumption (M) in thickening form (PW-GLUE1, request Q63)

Blueprint W3 states the mesh assumption as `ε < ½ d(∂U, ∂V)`; PW-WP7A's `MeshCondition` asks for
`Metric.cthickening (2 * ε) U ⊆ V`. This file proves the implication, which is the first clause of Lemma 4.A(a):

* `mem_of_infDist_le`: `dist(x, U) ≤ r < d(∂U, ∂V)` implies `x ∈ V`;
* `cthickening_subset_of_forall_lt_dist`, `cthickening_subset_of_lt_iInf_edist`: the thickening form;
* `MeshCondition.of_forall_lt_dist`, `MeshCondition.of_lt_iInf_edist`: PW-WP7A's `MeshCondition`.

The distance `d(∂U, ∂V)` is unfolded (`r < dist x y` for all `x ∈ ∂U`, `y ∈ ∂V`), or written in `ℝ≥0∞`, where it is `⊤` for an
empty frontier, without junk. Neither boundedness of `U` nor `closure U ⊆ V` is needed, only `U ⊆ V`.
-/

open Set Metric
open scoped ENNReal

namespace ParameterizedWalk

open BouRabeeGwynne

section Normed

variable {E : Type*} [NormedAddCommGroup E]

/-- A point of `∂U` that lies outside the open set `V ⊇ U` lies on `∂V`. -/
lemma mem_frontier_of_mem_closure_of_notMem {U V : Set E} (hV : IsOpen V) (hUV : U ⊆ V) {x : E}
    (hx : x ∈ closure U) (hxV : x ∉ V) : x ∈ frontier U ∧ x ∈ frontier V := by
  refine ⟨⟨hx, fun hi => hxV (hUV (interior_subset hi))⟩, ?_⟩
  rw [hV.frontier_eq]
  exact ⟨closure_mono hUV hx, hxV⟩

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Blueprint W3 Lemma 4.A(a), first clause**: if `U ⊆ V`, `V` is open and `r < d(∂U, ∂V)` (`r ≥ 0`), then every
point at distance at most `r` from `U` lies in `V`. A closest point `u ∈ ∂U` and a point of `∂V` on the segment from `u` to
`x ∉ V` would be at distance at most `r`. -/
theorem mem_of_infDist_le {U V : Set E} (hUne : U.Nonempty) (hV : IsOpen V) (hUV : U ⊆ V) {r : ℝ} (hr : 0 ≤ r)
    (hdist : ∀ x ∈ frontier U, ∀ y ∈ frontier V, r < dist x y) {x : E} (hx : infDist x U ≤ r) : x ∈ V := by
  by_contra hxV
  by_cases hxU : x ∈ closure U
  · obtain ⟨h₁, h₂⟩ := mem_frontier_of_mem_closure_of_notMem hV hUV hxU hxV
    exact absurd (hdist x h₁ x h₂) (by simpa using hr)
  have hne : (closure U)ᶜ ≠ univ := by
    intro h
    obtain ⟨u, hu⟩ := hUne
    exact (show u ∈ (closure U)ᶜ from h ▸ mem_univ u) (subset_closure hu)
  obtain ⟨u, huF, hu⟩ := exists_mem_frontier_infDist_compl_eq_dist (mem_compl hxU) hne
  rw [compl_compl, infDist_closure] at hu
  have huC : u ∈ closure U := by
    rw [frontier_compl] at huF
    exact isClosed_closure.frontier_subset huF
  have huF' : u ∈ frontier U := by
    rw [frontier_compl] at huF
    exact frontier_closure_subset huF
  have hxu : dist x u ≤ r := hu ▸ hx
  by_cases huV : u ∈ V
  · obtain ⟨p, hp, hpF⟩ := inter_frontier_nonempty_of_isPreconnected (convex_segment u x).isPreconnected hV
      ⟨u, left_mem_segment ℝ u x, huV⟩ ⟨x, right_mem_segment ℝ u x, hxV⟩
    have hle : dist u p ≤ dist u x := by
      have := (convex_closedBall u (dist u x)).segment_subset (mem_closedBall_self dist_nonneg)
        (mem_closedBall'.2 le_rfl) hp
      rwa [mem_closedBall'] at this
    exact absurd (hdist u huF' p hpF) (not_lt.2 (hle.trans ((dist_comm u x).le.trans hxu)))
  · obtain ⟨-, h₂⟩ := mem_frontier_of_mem_closure_of_notMem hV hUV huC huV
    exact absurd (hdist u huF' u h₂) (by simpa using hr)

/-- `r < d(∂U, ∂V)` implies `cthickening r U ⊆ V`, for `U ⊆ V` and `V` open (request Q63). -/
theorem cthickening_subset_of_forall_lt_dist {U V : Set E} (hV : IsOpen V) (hUV : U ⊆ V) {r : ℝ} (hr : 0 ≤ r)
    (hdist : ∀ x ∈ frontier U, ∀ y ∈ frontier V, r < dist x y) : cthickening r U ⊆ V := by
  intro x hx
  rcases U.eq_empty_or_nonempty with rfl | hUne
  · rw [cthickening_empty] at hx
    exact hx.elim
  · refine mem_of_infDist_le hUne hV hUV hr hdist ?_
    exact ENNReal.toReal_le_of_le_ofReal hr (mem_cthickening_iff.1 hx)

/-- The same with `d(∂U, ∂V)` written in `ℝ≥0∞` (`⊤` for an empty frontier). -/
theorem cthickening_subset_of_lt_iInf_edist {U V : Set E} (hV : IsOpen V) (hUV : U ⊆ V) {r : ℝ} (hr : 0 ≤ r)
    (hdist : ENNReal.ofReal r < ⨅ x ∈ frontier U, ⨅ y ∈ frontier V, edist x y) : cthickening r U ⊆ V := by
  refine cthickening_subset_of_forall_lt_dist hV hUV hr fun x hx y hy => ?_
  have hle : ⨅ x ∈ frontier U, ⨅ y ∈ frontier V, edist x y ≤ edist x y :=
    (biInf_le _ hx).trans (biInf_le _ hy)
  have := hdist.trans_le hle
  rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr] at this

end Normed

variable {d : ℕ} {T : OrthogonalTiling d} {U V : Set (Euc d)} {ε : ℝ}

/-- **Request Q63**: the mesh assumption (M) of blueprint W3 (`ε < ½ d(∂U, ∂V)`, `U ⊆ V` open, cells of `\overline{V[U]}` of
diameter at most `ε`) gives PW-WP7A's `MeshCondition`. -/
theorem MeshCondition.of_forall_lt_dist (hV : IsOpen V) (hUV : U ⊆ V) (hε : 0 ≤ ε)
    (hcell : ∀ v ∈ closedCellsMeeting T U, ∀ x ∈ (T.cell v).carrier, ∀ y ∈ (T.cell v).carrier, dist x y ≤ ε)
    (hdist : ∀ x ∈ frontier U, ∀ y ∈ frontier V, 2 * ε < dist x y) : MeshCondition T U V ε :=
  ⟨hcell, cthickening_subset_of_forall_lt_dist hV hUV (by positivity) hdist⟩

/-- The same with `d(∂U, ∂V)` written in `ℝ≥0∞`. -/
theorem MeshCondition.of_lt_iInf_edist (hV : IsOpen V) (hUV : U ⊆ V) (hε : 0 ≤ ε)
    (hcell : ∀ v ∈ closedCellsMeeting T U, ∀ x ∈ (T.cell v).carrier, ∀ y ∈ (T.cell v).carrier, dist x y ≤ ε)
    (hdist : ENNReal.ofReal (2 * ε) < ⨅ x ∈ frontier U, ⨅ y ∈ frontier V, edist x y) :
    MeshCondition T U V ε :=
  ⟨hcell, cthickening_subset_of_lt_iInf_edist hV hUV (by positivity) hdist⟩

end ParameterizedWalk
