import GMCTilings.Prototype.PWBridge
import ParameterizedWalk.Glue.VoronoiCells

/-!
# Voronoi cells of a locally finite set; bridge 1 of ruling G9

For a locally finite set `S`:

* `exists_mem_voronoiCell`: the closed cells cover the space; `exists_separation`: nuclei are isolated;
* `mem_voronoiCell_of_relevant`, `voronoiCell_eq_halfspaces`: **a bounded cell is cut out by finitely many bisectors** (T1 Lemma 3.C(b), with
  the only input that the cell is bounded);
* `cellPolytope`: a bounded cell as a BRG `ConvexPolytope`;
* `disjoint_interior_voronoiCell`, `inner_sub_eq_zero_of_mem`: disjoint interiors and orthogonality;
* `patchTiling`: **bridge 1**, an `OrthogonalTiling` from any finite family of bounded cells, with `isVoronoiPatch_patchTiling`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace GMCTilings.Voronoi

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ} {S : Set (Euc d)} {v w : Euc d}

/-- `S` is locally finite. -/
def LocFin (S : Set (Euc d)) : Prop := ∀ R : ℝ, (S ∩ closedBall 0 R).Finite

lemma LocFin.mono {T : Set (Euc d)} (hS : LocFin S) (hT : T ⊆ S) : LocFin T := fun R =>
  (hS R).subset (inter_subset_inter_left _ hT)

lemma mem_voronoiCell_iff {x : Euc d} : x ∈ voronoiCell S v ↔ ∀ w ∈ S, ‖x - v‖ ≤ ‖x - w‖ := Iff.rfl

lemma self_mem_voronoiCell (S : Set (Euc d)) (v : Euc d) : v ∈ voronoiCell S v := by
  intro w _
  simp

lemma finite_ball_inter (hS : LocFin S) (c : Euc d) (r : ℝ) : (S ∩ closedBall c r).Finite := by
  refine (hS (‖c‖ + r)).subset fun q hq => ⟨hq.1, ?_⟩
  have h1 : ‖q - c‖ ≤ r := by simpa [dist_eq_norm] using mem_closedBall.1 hq.2
  have h2 : ‖q‖ ≤ ‖c‖ + ‖q - c‖ := by simpa using norm_add_le c (q - c)
  simp only [mem_closedBall, dist_zero_right]
  linarith

/-- **The closed cells cover the space.** -/
theorem exists_mem_voronoiCell (hS : LocFin S) (hne : S.Nonempty) (x : Euc d) : ∃ v ∈ S, x ∈ voronoiCell S v := by
  obtain ⟨p, hp⟩ := hne
  have hfin := finite_ball_inter hS x ‖x - p‖
  have hpmem : p ∈ S ∩ closedBall x ‖x - p‖ := ⟨hp, by simp [dist_eq_norm, norm_sub_rev]⟩
  obtain ⟨v, hv, hmin⟩ := hfin.exists_minimalFor (fun q => ‖x - q‖) _ ⟨p, hpmem⟩
  refine ⟨v, hv.1, fun q hq => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have hvp : ‖x - v‖ ≤ ‖x - p‖ := by
    have := mem_closedBall.1 hv.2
    rwa [dist_comm, dist_eq_norm] at this
  have hq' : q ∈ S ∩ closedBall x ‖x - p‖ :=
    ⟨hq, by rw [mem_closedBall, dist_comm, dist_eq_norm]; linarith⟩
  exact absurd (hmin hq' hlt.le) (not_le.2 hlt)

/-- **Nuclei are isolated.** -/
theorem exists_separation (hS : LocFin S) (v : Euc d) : ∃ ρ > 0, ∀ w ∈ S, w ≠ v → ρ ≤ ‖w - v‖ := by
  have hF : ((S ∩ closedBall v 1) \ {v}).Finite := (finite_ball_inter hS v 1).subset sdiff_subset
  have hopen : IsOpen ((S ∩ closedBall v 1) \ {v})ᶜ := hF.isClosed.isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen v (by simp)
  refine ⟨min ε 1, lt_min hε one_pos, fun w hw hwv => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have hdist : dist w v < min ε 1 := by rwa [dist_eq_norm]
  have hw₁ : w ∈ ball v ε := mem_ball.2 (hdist.trans_le (min_le_left _ _))
  exact hball hw₁ ⟨⟨hw, mem_closedBall.2 (hdist.trans_le (min_le_right _ _)).le⟩, by simpa using hwv⟩

/-- A point closer to `v` than half the separation lies in the cell. -/
lemma mem_voronoiCell_of_norm_lt {ρ : ℝ} (hρ : ∀ w ∈ S, w ≠ v → ρ ≤ ‖w - v‖) {x : Euc d} (hx : ‖x - v‖ ≤ ρ / 2) :
    x ∈ voronoiCell S v := by
  intro w hw
  by_cases hwv : w = v
  · rw [hwv]
  have h1 := hρ w hw hwv
  have h2 : ‖w - v‖ ≤ ‖x - w‖ + ‖x - v‖ := by
    rw [norm_sub_rev x w]
    simpa using norm_sub_le_norm_sub_add_norm_sub w x v
  linarith

lemma closedBall_subset_voronoiCell {ρ : ℝ} (hρ : ∀ w ∈ S, w ≠ v → ρ ≤ ‖w - v‖) : closedBall v (ρ / 2) ⊆ voronoiCell S v :=
  fun x hx => mem_voronoiCell_of_norm_lt hρ (by simpa [dist_eq_norm] using mem_closedBall.1 hx)

lemma mem_interior_voronoiCell (hS : LocFin S) (v : Euc d) : v ∈ interior (voronoiCell S v) := by
  obtain ⟨ρ, hρ0, hρ⟩ := exists_separation hS v
  refine mem_interior.2 ⟨ball v (ρ / 2), ?_, isOpen_ball, mem_ball_self (by positivity)⟩
  exact ball_subset_closedBall.trans (closedBall_subset_voronoiCell hρ)

/-- The finite set of nuclei that matter for a cell inside the ball of radius `r` around `v`. -/
lemma finite_relevant (hS : LocFin S) (v : Euc d) (r : ℝ) : {w | w ∈ S ∧ ‖w - v‖ ≤ 2 * (r + 1)}.Finite :=
  (finite_ball_inter hS v (2 * (r + 1))).subset fun w hw => ⟨hw.1, by simpa [dist_eq_norm] using hw.2⟩

/-- **A bounded cell is cut out by finitely many bisectors.** Suppose the cell lies in the ball of radius `r` around `v`, and let `x` satisfy
the bisector inequalities of the nuclei within `2 (r + 1)` of `v`. Then `‖x - v‖ ≤ r + 1`: otherwise the point `y` of the segment `[v, x]` at
distance `r + 1` from `v` is outside the cell, so it has a nucleus strictly closer than `v`, and this nucleus is relevant. All other nuclei
are farther from `x` than `v` is. -/
theorem mem_voronoiCell_of_relevant {r : ℝ} (hr0 : 0 ≤ r) (hr : ∀ x ∈ voronoiCell S v, ‖x - v‖ ≤ r) {x : Euc d}
    (hx : ∀ w, w ∈ S ∧ ‖w - v‖ ≤ 2 * (r + 1) → ‖x - v‖ ≤ ‖x - w‖) : x ∈ voronoiCell S v := by
  have hnear : ‖x - v‖ ≤ r + 1 := by
    by_contra hcon
    rw [not_le] at hcon
    have hxv : 0 < ‖x - v‖ := by linarith
    set t : ℝ := (r + 1) / ‖x - v‖ with ht
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := (div_le_one hxv).2 hcon.le
    set y : Euc d := v + t • (x - v) with hy
    have hyv : y - v = t • (x - v) := by rw [hy, add_sub_cancel_left]
    have hyv' : ‖y - v‖ = r + 1 := by
      rw [hyv, norm_smul, Real.norm_of_nonneg ht0, ht]
      field_simp
    have hyout : y ∉ voronoiCell S v := fun hmem => by
      have := hr y hmem
      linarith
    simp only [mem_voronoiCell_iff, not_forall, not_le] at hyout
    obtain ⟨w, hw, hyw⟩ := hyout
    have hwv : ‖w - v‖ ≤ 2 * (r + 1) := by
      have h1 : ‖w - v‖ ≤ ‖y - w‖ + ‖y - v‖ := by
        rw [norm_sub_rev y w]
        simpa using norm_sub_le_norm_sub_add_norm_sub w y v
      linarith
    have hxw := hx w ⟨hw, hwv⟩
    have hyb : ‖y - v‖ ≤ ‖y - w‖ := by
      rw [norm_sub_le_norm_sub_iff] at hxw ⊢
      have hvb : ⟪w - v, v⟫ ≤ (‖w‖ ^ 2 - ‖v‖ ^ 2) / 2 := by
        rw [← norm_sub_le_norm_sub_iff]
        simp
      have e : ⟪w - v, y⟫ = (1 - t) * ⟪w - v, v⟫ + t * ⟪w - v, x⟫ := by
        rw [hy, inner_add_right, inner_smul_right, inner_sub_right]
        ring
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_left hvb (sub_nonneg.2 ht1), mul_le_mul_of_nonneg_left hxw ht0]
    linarith
  intro w hw
  by_cases hwv : ‖w - v‖ ≤ 2 * (r + 1)
  · exact hx w ⟨hw, hwv⟩
  · rw [not_le] at hwv
    have h1 : ‖w - v‖ ≤ ‖x - w‖ + ‖x - v‖ := by
      rw [norm_sub_rev x w]
      simpa using norm_sub_le_norm_sub_add_norm_sub w x v
    linarith

lemma exists_radius (hb : Bornology.IsBounded (voronoiCell S v)) : ∃ r, 0 ≤ r ∧ ∀ x ∈ voronoiCell S v, ‖x - v‖ ≤ r := by
  obtain ⟨c, hc⟩ := hb.exists_norm_le
  refine ⟨|c| + ‖v‖, by positivity, fun x hx => ?_⟩
  have := norm_sub_le x v
  have := hc x hx
  have := le_abs_self c
  linarith

open Classical in
/-- The finite set of halfspaces of a bounded cell. -/
noncomputable def cellHalfspaces (hS : LocFin S) (v : Euc d) (r : ℝ) : Finset (Euc d × ℝ) :=
  (finite_relevant hS v r).toFinset.image fun w => (w - v, (‖w‖ ^ 2 - ‖v‖ ^ 2) / 2)

/-- **The halfspace representation of a bounded cell** (T1 Lemma 3.C(b)). -/
theorem voronoiCell_eq_halfspaces (hS : LocFin S) {r : ℝ} (hr0 : 0 ≤ r) (hr : ∀ x ∈ voronoiCell S v, ‖x - v‖ ≤ r) :
    voronoiCell S v = {x | ∀ p ∈ cellHalfspaces hS v r, ⟪p.1, x⟫ ≤ p.2} := by
  classical
  ext x
  simp only [cellHalfspaces, mem_ofPred_eq, Finset.mem_image, Set.Finite.mem_toFinset]
  constructor
  · rintro hx p ⟨w, hw, rfl⟩
    exact (norm_sub_le_norm_sub_iff x v w).1 (hx w hw.1)
  · intro hx
    exact mem_voronoiCell_of_relevant hr0 hr fun w hw => (norm_sub_le_norm_sub_iff x v w).2 (hx _ ⟨w, hw, rfl⟩)

/-- **A bounded cell as a BRG polytope.** -/
noncomputable def cellPolytope (hS : LocFin S) (v : Euc d) (hb : Bornology.IsBounded (voronoiCell S v)) : ConvexPolytope d where
  carrier := voronoiCell S v
  compact := Metric.isCompact_of_isClosed_isBounded (isClosed_voronoiCell S v) hb
  convex := convex_voronoiCell S v
  interior_nonempty := ⟨v, mem_interior_voronoiCell hS v⟩
  halfspaces := cellHalfspaces hS v (exists_radius hb).choose
  halfspace_rep := voronoiCell_eq_halfspaces hS (exists_radius hb).choose_spec.1 (exists_radius hb).choose_spec.2

@[simp] lemma cellPolytope_carrier (hS : LocFin S) (v : Euc d) (hb : Bornology.IsBounded (voronoiCell S v)) :
    (cellPolytope hS v hb).carrier = voronoiCell S v := rfl

/-- A point of two cells is on their bisector. -/
lemma inner_eq_of_mem_cells (hv : v ∈ S) (hw : w ∈ S) {x : Euc d} (hxv : x ∈ voronoiCell S v) (hxw : x ∈ voronoiCell S w) :
    ⟪w - v, x⟫ = (‖w‖ ^ 2 - ‖v‖ ^ 2) / 2 := by
  have h1 := (norm_sub_le_norm_sub_iff x v w).1 (hxv w hw)
  have h2 := (norm_sub_le_norm_sub_iff x w v).1 (hxw v hv)
  have h3 : ⟪v - w, x⟫ = -⟪w - v, x⟫ := by
    rw [← neg_sub w v, inner_neg_left]
  rw [h3] at h2
  linarith

/-- **Orthogonality.** -/
theorem inner_sub_eq_zero_of_mem (hv : v ∈ S) (hw : w ∈ S) {x y : Euc d} (hxv : x ∈ voronoiCell S v) (hxw : x ∈ voronoiCell S w)
    (hyv : y ∈ voronoiCell S v) (hyw : y ∈ voronoiCell S w) : ⟪w - v, x - y⟫ = 0 := by
  rw [inner_sub_right, inner_eq_of_mem_cells hv hw hxv hxw, inner_eq_of_mem_cells hv hw hyv hyw, sub_self]

/-- **Disjoint interiors.** -/
theorem disjoint_interior_voronoiCell (hv : v ∈ S) (hw : w ∈ S) (hvw : v ≠ w) :
    Disjoint (interior (voronoiCell S v)) (interior (voronoiCell S w)) := by
  rw [Set.disjoint_left]
  intro x hxv hxw
  have hx : x ∈ interior (voronoiCell S v ∩ voronoiCell S w) := by
    rw [interior_inter]
    exact ⟨hxv, hxw⟩
  have hcont : Tendsto (fun t : ℝ => x + t • (w - v)) (𝓝 0) (𝓝 x) := by
    have : Continuous fun t : ℝ => x + t • (w - v) := by fun_prop
    simpa using this.tendsto 0
  have hev := hcont.eventually (isOpen_interior.mem_nhds hx)
  obtain ⟨t, ht, ht0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have hti := interior_subset ht
  have hxi := interior_subset hx
  have h1 := inner_sub_eq_zero_of_mem hv hw hti.1 hti.2 hxi.1 hxi.2
  rw [add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq] at h1
  have hne : ‖w - v‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (Ne.symm hvw))
  exact (mul_ne_zero (show 0 < t from ht0).ne' (pow_ne_zero 2 hne)) h1

/-- A point interior to a cell is strictly closer to its nucleus than to any other nucleus (T1 Lemma 3.C(b)). -/
theorem norm_sub_lt_of_mem_interior (hv : v ∈ S) (hw : w ∈ S) (hvw : w ≠ v) {x : Euc d} (hx : x ∈ interior (voronoiCell S v)) :
    ‖x - v‖ < ‖x - w‖ := by
  refine lt_of_le_of_ne ((interior_subset hx) w hw) fun heq => ?_
  have hmem : x ∈ voronoiCell S w := by
    intro u hu
    rw [← heq]
    exact (interior_subset hx) u hu
  have hcont : Tendsto (fun t : ℝ => x + t • (w - v)) (𝓝 0) (𝓝 x) := by
    have : Continuous fun t : ℝ => x + t • (w - v) := by fun_prop
    simpa using this.tendsto 0
  have hev := hcont.eventually (isOpen_interior.mem_nhds hx)
  obtain ⟨t, ht, ht0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have h1 := (norm_sub_le_norm_sub_iff _ v w).1 ((interior_subset ht) w hw)
  have h2 := inner_eq_of_mem_cells hv hw (interior_subset hx) hmem
  rw [inner_add_right, inner_smul_right, h2, real_inner_self_eq_norm_sq] at h1
  have hne : 0 < ‖w - v‖ := norm_pos_iff.2 (sub_ne_zero.2 hvw)
  have : 0 < t * ‖w - v‖ ^ 2 := mul_pos ht0 (by positivity)
  linarith

/-- **Bridge 1 of ruling G9**: a finite family of bounded cells of a locally finite set is an orthogonal tiling of any set it covers. -/
noncomputable def patchTiling (hS : LocFin S) {V D : Set (Euc d)} (hV : V ⊆ S) (hfin : V.Finite)
    (hb : ∀ v ∈ V, Bornology.IsBounded (voronoiCell S v)) (hcov : D ⊆ ⋃ v ∈ V, voronoiCell S v) : OrthogonalTiling d where
  V := V
  pos := Subtype.val
  pos_injective := Subtype.val_injective
  cell v := cellPolytope hS v.1 (hb v.1 v.2)
  domain := D
  pos_mem_interior v := mem_interior_voronoiCell hS v.1
  interiors_pairwise_disjoint := fun v w hvw =>
    disjoint_interior_voronoiCell (hV v.2) (hV w.2) fun e => hvw (Subtype.ext e)
  cells_cover_domain := fun x hx => by
    obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.1 (hcov hx)
    exact mem_iUnion.2 ⟨⟨v, hv⟩, hxv⟩
  locallyFinite := fun K _ _ => by
    have : Finite V := hfin
    exact Set.toFinite _
  orthogonal := fun v w _ _ _ hx hy =>
    inner_sub_eq_zero_of_mem (hV v.2) (hV w.2) hx.1 hx.2 hy.1 hy.2

/-- The tiling of bridge 1 is a Voronoi patch. -/
theorem isVoronoiPatch_patchTiling (hS : LocFin S) {V D : Set (Euc d)} (hV : V ⊆ S) (hfin : V.Finite)
    (hb : ∀ v ∈ V, Bornology.IsBounded (voronoiCell S v)) (hcov : D ⊆ ⋃ v ∈ V, voronoiCell S v) :
    IsVoronoiPatch S (patchTiling hS hV hfin hb hcov) where
  pos_mem v := hV v.2
  cell_eq _ := rfl

end GMCTilings.Voronoi
