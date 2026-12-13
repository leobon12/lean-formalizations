import SmallParameterAllDim.R2.Routing.PlanarFill

/-!
# Convex sets and thin tubes of polygonal paths do not separate the plane (packet RB-LEAD2, (T2), (T3))

`planning/reports/RB-LEAD2.md` §2.3:

* `joinedIn_compl_of_convex_compact` — **(T2)** the complement of a compact convex set in `ℝ²` is path connected (a
  separating functional gives a ray to infinity; outside a big ball everything is joined);
* `polyTube δ y n` — the closed `δ`-tube of the polygonal path `y 0, …, y n`;
* `joinedIn_compl_polyTube` — **(T3)** if non-consecutive edges are more than `2δ` apart, the tube does not separate
  points outside it (Janiszewski along the edges: the union of the first tubes meets the next stadium only in the
  previous stadium, a convex set).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Metric
open HigherDimLFPP (Rd)

namespace SmallParameterAllDim.R2.Routing

open SmallParameterAllDim.R2.Topology

/-- A point outside a compact convex set is joined, outside the set, to a point outside any given ball. -/
lemma exists_joinedIn_compl_far {K : Set (Rd 2)} (hKc : Convex ℝ K) (hK : IsCompact K) {z : Rd 2}
    (hz : z ∉ K) (R : ℝ) : ∃ w : Rd 2, w ∉ closedBall (0 : Rd 2) R ∧ JoinedIn Kᶜ z w := by
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · -- no obstacle: walk along a fixed direction
    set v : Rd 2 := EuclideanSpace.single 0 1 with hv
    have hvn : ‖v‖ = 1 := by simp [hv]
    set T := |R| + ‖z‖ + 1 with hT
    refine ⟨z + T • v, ?_, joinedIn_of_segment_subset (by rw [hKe, compl_empty]; exact subset_univ _)⟩
    rw [mem_closedBall, dist_zero_right, not_le]
    have h1 : T ≤ ‖z + T • v‖ + ‖z‖ := by
      have := norm_sub_le (z + T • v) z
      rw [add_sub_cancel_left, norm_smul, hvn, mul_one, Real.norm_of_nonneg (by positivity)] at this
      linarith
    linarith [le_abs_self R]
  obtain ⟨f, u, hfz, hfK⟩ := geometric_hahn_banach_point_closed hKc hK.isClosed hz
  have hf0 : f ≠ 0 := by
    intro h
    obtain ⟨b, hb⟩ := hKne
    have h1 := hfK b hb
    simp only [h, ContinuousLinearMap.zero_apply] at hfz h1
    linarith
  obtain ⟨v₀, hv₀⟩ := ContinuousLinearMap.exists_ne_zero hf0
  -- a direction `v` with `f v < 0`
  obtain ⟨v, hv⟩ : ∃ v : Rd 2, f v < 0 := by
    rcases lt_or_gt_of_ne hv₀ with h | h
    · exact ⟨v₀, h⟩
    · exact ⟨-v₀, by rw [map_neg]; linarith⟩
  have hvne : v ≠ 0 := by
    intro h
    rw [h, map_zero] at hv
    exact lt_irrefl 0 hv
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hvne
  set T := (|R| + ‖z‖ + 1) / ‖v‖ with hT
  have hT0 : 0 ≤ T := by positivity
  refine ⟨z + T • v, ?_, joinedIn_of_segment_subset ?_⟩
  · rw [mem_closedBall, dist_zero_right, not_le]
    have h1 : T * ‖v‖ ≤ ‖z + T • v‖ + ‖z‖ := by
      have := norm_sub_le (z + T • v) z
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hT0] at this
      linarith
    have h2 : T * ‖v‖ = |R| + ‖z‖ + 1 := by rw [hT]; field_simp
    linarith [le_abs_self R]
  · -- the segment stays in the open half-plane `{f < u}`, which misses `K`
    have hhalf : segment ℝ z (z + T • v) ⊆ {p | f p < u} := by
      apply (convex_halfSpace_lt f.isLinear u).segment_subset hfz
      show f (z + T • v) < u
      rw [map_add, map_smul, smul_eq_mul]
      nlinarith
    intro p hp hpK
    exact lt_irrefl _ ((hhalf hp).trans (hfK p hpK))

/-- **(T2)** The complement of a compact convex set in the plane is path connected. -/
theorem joinedIn_compl_of_convex_compact {K : Set (Rd 2)} (hKc : Convex ℝ K) (hK : IsCompact K)
    {x y : Rd 2} (hx : x ∉ K) (hy : y ∉ K) : JoinedIn Kᶜ x y := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Rd 2)
  obtain ⟨wx, hwx, hjx⟩ := exists_joinedIn_compl_far hKc hK hx R
  obtain ⟨wy, hwy, hjy⟩ := exists_joinedIn_compl_far hKc hK hy R
  have hmid : JoinedIn Kᶜ wx wy :=
    (HigherDimLQGContinuity.Topology.joinedIn_convex_diff_closedBall le_rfl isOpen_univ convex_univ
      (subset_univ _) ⟨mem_univ wx, hwx⟩ ⟨mem_univ wy, hwy⟩).mono fun w hw hwK => hw.2 (hR hwK)
  exact (hjx.trans hmid).trans hjy.symm

/-- The closed `δ`-tube of the polygonal path `y 0, …, y n`. -/
def polyTube (δ : ℝ) (y : ℕ → Rd 2) (n : ℕ) : Set (Rd 2) :=
  ⋃ j ∈ Finset.range n, cthickening δ (segment ℝ (y j) (y (j + 1)))

lemma polyTube_succ (δ : ℝ) (y : ℕ → Rd 2) (n : ℕ) :
    polyTube δ y (n + 1) = polyTube δ y n ∪ cthickening δ (segment ℝ (y n) (y (n + 1))) := by
  simp only [polyTube, Finset.range_add_one, Finset.set_biUnion_insert]
  exact union_comm _ _

lemma isCompact_segment' (a b : Rd 2) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image_lineMap]
  exact isCompact_Icc.image AffineMap.lineMap_continuous

lemma isCompact_stadium (δ : ℝ) (a b : Rd 2) : IsCompact (cthickening δ (segment ℝ a b)) :=
  (isCompact_segment' a b).cthickening

lemma isCompact_polyTube (δ : ℝ) (y : ℕ → Rd 2) (n : ℕ) : IsCompact (polyTube δ y n) :=
  (Finset.range n).isCompact_biUnion fun _ _ => isCompact_stadium δ _ _

/-- A point of a stadium is within `δ` of the segment. -/
lemma exists_dist_le_of_mem_stadium {δ : ℝ} (hδ : 0 ≤ δ) {a b z : Rd 2}
    (hz : z ∈ cthickening δ (segment ℝ a b)) : ∃ x ∈ segment ℝ a b, dist z x ≤ δ := by
  rw [(isCompact_segment' a b).cthickening_eq_biUnion_closedBall hδ] at hz
  simp only [mem_iUnion, mem_closedBall, exists_prop] at hz
  exact hz

/-- **(T3)** Thin tubes of polygonal paths do not separate: if non-consecutive edges are more than `2δ` apart, two
points outside the `δ`-tube are joined outside it. -/
theorem joinedIn_compl_polyTube {δ : ℝ} (hδ : 0 ≤ δ) (y : ℕ → Rd 2) (n : ℕ)
    (hsep : ∀ j j', j + 2 ≤ j' → j' < n → ∀ x ∈ segment ℝ (y j) (y (j + 1)),
      ∀ x' ∈ segment ℝ (y j') (y (j' + 1)), 2 * δ < dist x x')
    {a b : Rd 2} (ha : a ∉ polyTube δ y n) (hb : b ∉ polyTube δ y n) :
    JoinedIn (polyTube δ y n)ᶜ a b := by
  induction n with
  | zero =>
    have : polyTube δ y 0 = ∅ := by simp [polyTube]
    rw [this, compl_empty]
    exact joinedIn_of_segment_subset (subset_univ _)
  | succ n ih =>
    rw [polyTube_succ] at ha hb ⊢
    have ih' := ih (fun j j' h1 h2 => hsep j j' h1 (by omega)) (fun h => ha (Or.inl h))
      (fun h => hb (Or.inl h))
    have hst := joinedIn_compl_of_convex_compact ((convex_segment _ _).cthickening δ)
      (isCompact_stadium δ (y n) (y (n + 1))) (fun h => ha (Or.inr h)) (fun h => hb (Or.inr h))
    -- the intersection is the intersection of two consecutive stadiums (or empty)
    have hpc : IsPreconnected (polyTube δ y n ∩ cthickening δ (segment ℝ (y n) (y (n + 1)))) := by
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0
        simp only [polyTube, Finset.range_zero, Finset.notMem_empty, iUnion_of_empty, iUnion_empty,
          empty_inter]
        exact isPreconnected_empty
      · have heq : polyTube δ y n ∩ cthickening δ (segment ℝ (y n) (y (n + 1))) =
            cthickening δ (segment ℝ (y (n - 1)) (y (n - 1 + 1))) ∩
              cthickening δ (segment ℝ (y n) (y (n + 1))) := by
          apply Subset.antisymm
          · rintro z ⟨hz1, hz2⟩
            simp only [polyTube, mem_iUnion, Finset.mem_range, exists_prop] at hz1
            obtain ⟨j, hj, hzj⟩ := hz1
            rcases Nat.lt_or_ge (j + 1) n with hlt | hge
            · exfalso
              obtain ⟨x, hx, hzx⟩ := exists_dist_le_of_mem_stadium hδ hzj
              obtain ⟨x', hx', hzx'⟩ := exists_dist_le_of_mem_stadium hδ hz2
              have := hsep j n (by omega) (by omega) x hx x' hx'
              have := dist_triangle_left x x' z
              linarith
            · have hjn : j = n - 1 := by omega
              subst hjn
              exact ⟨hzj, hz2⟩
          · rintro z ⟨hz1, hz2⟩
            refine ⟨?_, hz2⟩
            simp only [polyTube, mem_iUnion, Finset.mem_range, exists_prop]
            exact ⟨n - 1, by omega, hz1⟩
        rw [heq]
        exact (((convex_segment _ _).cthickening δ).inter
          ((convex_segment _ _).cthickening δ)).isPreconnected
    exact janiszewski_two (isCompact_polyTube δ y n) (isCompact_stadium δ _ _) hpc ih' hst

end SmallParameterAllDim.R2.Routing
