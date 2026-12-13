import SmallParameterAllDim.R2.Topology.Lemma41Two

/-!
# Outer part and fill of a compact planar set (packet RB-LEAD2, route R2)

For a reference point `F` and a set `K ⊆ ℝ²`, `outSet F K` is the set of points joined to `F` in `Kᶜ` (for compact `K`
and `F` far away: the unbounded component of `Kᶜ`); its complement is the *fill* of `K` (`K` with its holes). These are
the bookkeeping devices of the planar two-leads construction (`planning/reports/RB-LEAD2.md` §2.1):

* `outSet_antitone` — `K ⊆ K'` gives `outSet F K' ⊆ outSet F K`;
* `mem_outSet_union` (**fill splitting**, (J3)) — if `K₀ ∩ K₁` is preconnected, a point outside the fills of `K₀` and of
  `K₁` is outside the fill of `K₀ ∪ K₁` (Janiszewski, `janiszewski_two`);
* `le_dist_of_mem_outSet` (**quantitative collar**, (J4)) — if `cthickening δ K ⊆ K'`, points of `outSet F K'` are at
  distance `≥ δ` from the fill of `K`; `mem_outSet_of_dist_lt` — points within `δ` of `outSet F K'` lie in `outSet F K`;
* `mem_outSet_of_not_mem_closedBall` — points outside a closed ball containing `K` (with `F` outside it) are outer;
* `isOpen_outSet` — for closed `K` the outer part is open.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Metric
open HigherDimLFPP (Rd)

namespace SmallParameterAllDim.R2.Routing

open SmallParameterAllDim.R2.Topology

/-- The points joined to the reference point `F` in the complement of `K`. -/
def outSet (F : Rd 2) (K : Set (Rd 2)) : Set (Rd 2) := {x | JoinedIn Kᶜ x F}

lemma not_mem_of_mem_outSet {F : Rd 2} {K : Set (Rd 2)} {x : Rd 2} (hx : x ∈ outSet F K) : x ∉ K :=
  hx.source_mem

lemma outSet_antitone {F : Rd 2} {K K' : Set (Rd 2)} (h : K ⊆ K') : outSet F K' ⊆ outSet F K :=
  fun _ hx => JoinedIn.mono hx (compl_subset_compl.2 h)

/-- A point joined in `Kᶜ` to an outer point is outer. -/
lemma mem_outSet_of_joinedIn {F : Rd 2} {K : Set (Rd 2)} {x y : Rd 2} (hy : y ∈ outSet F K)
    (hxy : JoinedIn Kᶜ x y) : x ∈ outSet F K :=
  hxy.trans hy

/-- The segment `[x, y]` as a path in a set containing it. -/
lemma joinedIn_of_segment_subset {S : Set (Rd 2)} {x y : Rd 2} (h : segment ℝ x y ⊆ S) :
    JoinedIn S x y := by
  have hc : IsPathConnected (segment ℝ x y) := (convex_segment x y).isPathConnected
    ⟨x, left_mem_segment ℝ x y⟩
  exact (hc.joinedIn x (left_mem_segment ℝ x y) y (right_mem_segment ℝ x y)).mono h

/-- **Fill splitting** (Janiszewski): for compact `K₀, K₁` with `K₀ ∩ K₁` preconnected, a point outer for `K₀` and
for `K₁` is outer for `K₀ ∪ K₁`. -/
theorem mem_outSet_union {F : Rd 2} {K₀ K₁ : Set (Rd 2)} (h₀ : IsCompact K₀) (h₁ : IsCompact K₁)
    (h01 : IsPreconnected (K₀ ∩ K₁)) {x : Rd 2} (hx₀ : x ∈ outSet F K₀) (hx₁ : x ∈ outSet F K₁) :
    x ∈ outSet F (K₀ ∪ K₁) :=
  janiszewski_two h₀ h₁ h01 hx₀ hx₁

/-- **Quantitative collar.** If `cthickening δ K ⊆ K'`, a point outer for `K'` is at distance `≥ δ` from every point
that is not outer for `K`. -/
theorem le_dist_of_mem_outSet {F : Rd 2} {K K' : Set (Rd 2)} {δ : ℝ}
    (hKK' : cthickening δ K ⊆ K') {x y : Rd 2} (hx : x ∈ outSet F K') (hy : y ∉ outSet F K) :
    δ ≤ dist x y := by
  by_contra hlt
  push Not at hlt
  have hK : K ⊆ K' := (self_subset_cthickening K).trans hKK'
  by_cases hseg : ∃ z ∈ segment ℝ y x, z ∈ K
  · obtain ⟨z, hz, hzK⟩ := hseg
    have hxz : dist x z ≤ dist x y := by
      rw [dist_comm x z, dist_comm x y]
      have h := (convex_closedBall x (dist y x)).segment_subset (mem_closedBall.2 le_rfl)
        (mem_closedBall_self dist_nonneg) hz
      exact mem_closedBall.1 h
    have hxK : x ∈ cthickening δ K :=
      mem_cthickening_of_dist_le x z δ K hzK (hxz.trans hlt.le)
    exact not_mem_of_mem_outSet hx (hKK' hxK)
  · push Not at hseg
    apply hy
    have hjoin : JoinedIn Kᶜ y x := joinedIn_of_segment_subset fun z hz => hseg z hz
    exact mem_outSet_of_joinedIn (outSet_antitone hK hx) hjoin

/-- Points within `δ` of a point outer for `K' ⊇ cthickening δ K` are outer for `K`. -/
theorem mem_outSet_of_dist_lt {F : Rd 2} {K K' : Set (Rd 2)} {δ : ℝ}
    (hKK' : cthickening δ K ⊆ K') {x p : Rd 2} (hp : p ∈ outSet F K') (hxp : dist p x < δ) :
    x ∈ outSet F K := by
  by_contra hx
  exact absurd (le_dist_of_mem_outSet hKK' hp hx) (not_le.2 hxp)

/-- Points outside a closed ball containing `K` are outer, if `F` is outside the ball too. -/
theorem mem_outSet_of_not_mem_closedBall {F : Rd 2} {K : Set (Rd 2)} {c : Rd 2} {R : ℝ}
    (hK : K ⊆ closedBall c R) (hF : F ∉ closedBall c R) {x : Rd 2} (hx : x ∉ closedBall c R) :
    x ∈ outSet F K := by
  have h := HigherDimLQGContinuity.Topology.joinedIn_convex_diff_closedBall le_rfl isOpen_univ
    convex_univ (subset_univ _) ⟨mem_univ x, hx⟩ ⟨mem_univ F, hF⟩
  exact h.mono fun w hw hwK => hw.2 (hK hwK)

/-- The fill of `K` lies in every closed ball containing `K` and avoiding `F`. -/
theorem compl_outSet_subset_closedBall {F : Rd 2} {K : Set (Rd 2)} {c : Rd 2} {R : ℝ}
    (hK : K ⊆ closedBall c R) (hF : F ∉ closedBall c R) : (outSet F K)ᶜ ⊆ closedBall c R := by
  intro x hx
  by_contra h
  exact hx (mem_outSet_of_not_mem_closedBall hK hF h)

/-- For closed `K`, the outer part is open. -/
theorem isOpen_outSet {F : Rd 2} {K : Set (Rd 2)} (hK : IsClosed K) : IsOpen (outSet F K) := by
  rw [Metric.isOpen_iff]
  intro x hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hK.isOpen_compl x (not_mem_of_mem_outSet hx)
  refine ⟨ε, hε, fun y hy => ?_⟩
  have hseg : segment ℝ y x ⊆ Kᶜ := by
    refine ((convex_ball x ε).segment_subset hy (mem_ball_self hε)).trans hball
  exact mem_outSet_of_joinedIn hx (joinedIn_of_segment_subset hseg)

/-- For compact `K` (and `F` outside a ball containing it), the fill `(outSet F K)ᶜ` is compact. -/
theorem isCompact_compl_outSet {F : Rd 2} {K : Set (Rd 2)} (hKc : IsClosed K) {c : Rd 2} {R : ℝ}
    (hK : K ⊆ closedBall c R) (hF : F ∉ closedBall c R) : IsCompact (outSet F K)ᶜ :=
  (isCompact_closedBall c R).of_isClosed_subset (isOpen_outSet hKc).isClosed_compl
    (compl_outSet_subset_closedBall hK hF)

/-- A set contained in the fill of `K'` does not reduce the outer part beyond that of `K'`: if `X ⊆ (outSet F K')ᶜ`
then `outSet F K' ⊆ outSet F X`. -/
theorem outSet_subset_outSet_of_subset_fill {F : Rd 2} {X K' : Set (Rd 2)}
    (hX : X ⊆ (outSet F K')ᶜ) : outSet F K' ⊆ outSet F X := by
  intro x hx
  obtain ⟨γ, hγ⟩ := hx
  refine ⟨γ, fun t ht => ?_⟩
  -- every point of the joining path is itself outer for `K'`
  have hout : γ t ∈ outSet F K' := by
    have e1 : γ t = γ.extend (min (t : ℝ) 1) := by
      rw [min_eq_left t.2.2, Path.extend_extends']
    have e2 : F = γ.extend 1 := by rw [Path.extend_one]
    refine ⟨(γ.truncate (t : ℝ) 1).cast e1 e2, fun s => ?_⟩
    have hs : (γ.truncate (t : ℝ) 1) s ∈ range γ := Path.truncate_range γ ⟨s, rfl⟩
    obtain ⟨s', hs'⟩ := hs
    rw [Path.cast_coe]
    rw [← hs']
    exact hγ s'
  exact hX ht hout

end SmallParameterAllDim.R2.Routing
