import GMCTilings.Voronoi.Cells
import GMCTilings.Interfaces.Model
import ParameterizedWalk.NonVacuity.CubeGrid

/-!
# Bridge 2 of ruling G9: retained cells form a finite tiling sequence with the shape condition

`exists_completePatches`: from the local geometry `HasLocalGeometry S` of Lemma 7.9, the cells meeting a fixed ball form, after a shift of the
index, a finite tiling sequence, with the shape condition (which is for all `n` and all tiles, hence the shift), complete around a smaller
ball. Their mesh tends to `0` because only cells meeting a fixed ball are retained.

**Finding W5#1.** The draft `GMCTilings.exists_retainedTilings` (`Prototype/Bridges.lean:61`) is false: `S n = ∅` satisfies its hypotheses, and no
Voronoi patch of the empty set covers a nonempty `D`. `exists_retainedTilings'` adds `∀ᶠ n, (S n).Nonempty`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace GMCTilings.Voronoi

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

lemma dist_lt_of_ediam_le {A : Set (Euc d)} {m c : ℝ} (hA : ediam A ≤ ENNReal.ofReal m) (hm : m < c) (hc : 0 < c) {x y : Euc d}
    (hx : x ∈ A) (hy : y ∈ A) : dist x y < c := by
  have h1 : edist x y ≤ ENNReal.ofReal m := (edist_le_ediam_of_mem hx hy).trans hA
  have h2 : ENNReal.ofReal m < ENNReal.ofReal c := (ENNReal.ofReal_lt_ofReal_iff hc).2 hm
  exact edist_lt_ofReal.1 (h1.trans_lt h2)

/-- The star cell lies in the union of the cell and of the neighbouring cells, each of which touches the cell. -/
lemma edist_le_of_mem_starCell (T : OrthogonalTiling d) (hne : ∀ v : T.V, ∀ w ∈ T.neighbors v, ((T.cell v).carrier ∩ (T.cell w).carrier).Nonempty)
    {m : ℝ≥0∞} (hdiam : ∀ v : T.V, ediam (T.cell v).carrier ≤ m) (v : T.V) {x : Euc d} (hx : x ∈ starCell T v) :
    edist x (T.pos v) ≤ 2 * m := by
  have hv : T.pos v ∈ (T.cell v).carrier := interior_subset (T.pos_mem_interior v)
  have hself : ∀ y ∈ (T.cell v).carrier, edist y (T.pos v) ≤ m := fun y hy =>
    (edist_le_ediam_of_mem hy hv).trans (hdiam v)
  have hm2 : m ≤ 2 * m := by
    rw [two_mul]
    exact le_self_add
  rcases hx with hx | hx
  · exact (hself x hx).trans hm2
  obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 hx
  rcases T.toTilingData.dualPolytope_subset_cells v w hxw with hx' | hx'
  · exact (hself x hx').trans hm2
  obtain ⟨z, hzv, hzw⟩ := hne v w hw
  calc edist x (T.pos v) ≤ edist x z + edist z (T.pos v) := edist_triangle _ _ _
    _ ≤ m + m := add_le_add ((edist_le_ediam_of_mem hx' hzw).trans (hdiam w)) (hself z hzv)
    _ = 2 * m := (two_mul m).symm

/-- **Bridge 2 of ruling G9**, with the completeness that bridge 4 uses. -/
theorem exists_completePatches {S : ℕ → Set (Euc d)} (hS : HasLocalGeometry S) (hloc : ∀ n R, (S n ∩ ball 0 R).Finite)
    (hne : ∀ᶠ n in atTop, (S n).Nonempty) (R₀ : ℝ) {D : Set (Euc d)} (hD : D ⊆ ball 0 (R₀ + 1)) :
    ∃ (n₀ : ℕ) (G : ℕ → OrthogonalTiling d), IsTilingSequenceFor G D ∧ (∀ n, Finite (G n).V) ∧ ShapeCondition G ∧
      ∀ n, IsCompletePatch (S (n₀ + n)) (G n) (ball 0 R₀) (ball 0 (R₀ + 1)) := by
  classical
  have hlocfin : ∀ n, LocFin (S n) := fun n R =>
    (hloc n (R + 1)).subset (inter_subset_inter_right _ (closedBall_subset_ball (by linarith)))
  obtain ⟨C, ρ, mesh, n₀, hC, hρ, hmesh, hgeo⟩ := hS (R₀ + 2)
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 ((eventually_ge_atTop n₀).and
    (hne.and (hmesh.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))))
  have hgeo' : ∀ n ≥ n₁, ∀ v ∈ S n, (voronoiCell (S n) v ∩ ball 0 (R₀ + 2)).Nonempty →
      ediam (voronoiCell (S n) v) ≤ ENNReal.ofReal (mesh n) ∧
        ENNReal.ofReal (mesh n) ≤ ENNReal.ofReal C * volume (voronoiCell (S n) v) ^ ρ :=
    fun n hn v hv hm => hgeo n (hn₁ n hn).1 v hv hm
  -- the retained nuclei
  let V : ℕ → Set (Euc d) := fun n => {v | v ∈ S (n₁ + n) ∧ (voronoiCell (S (n₁ + n)) v ∩ ball 0 (R₀ + 2)).Nonempty}
  have hVS : ∀ n, V n ⊆ S (n₁ + n) := fun n v hv => hv.1
  have hg : ∀ n, ∀ v ∈ V n, ediam (voronoiCell (S (n₁ + n)) v) ≤ ENNReal.ofReal (mesh (n₁ + n)) ∧
      ENNReal.ofReal (mesh (n₁ + n)) ≤ ENNReal.ofReal C * volume (voronoiCell (S (n₁ + n)) v) ^ ρ :=
    fun n v hv => hgeo' (n₁ + n) (Nat.le_add_right _ _) v hv.1 hv.2
  have hmeshhalf : ∀ n, mesh (n₁ + n) < 1 / 2 := fun n => (hn₁ (n₁ + n) (Nat.le_add_right _ _)).2.2
  have hb : ∀ n, ∀ v ∈ V n, Bornology.IsBounded (voronoiCell (S (n₁ + n)) v) := fun n v hv => by
    refine isBounded_iff_ediam_ne_top.2 ?_
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hg n v hv).1
  have hdist : ∀ n, ∀ v ∈ V n, ∀ x ∈ voronoiCell (S (n₁ + n)) v, ∀ y ∈ voronoiCell (S (n₁ + n)) v, dist x y < 1 / 2 :=
    fun n v hv x hx y hy => dist_lt_of_ediam_le (hg n v hv).1 (hmeshhalf n) (by norm_num) hx hy
  have hfinV : ∀ n, (V n).Finite := fun n => by
    refine (hloc (n₁ + n) (R₀ + 3)).subset fun v hv => ⟨hv.1, ?_⟩
    obtain ⟨x, hx, hxb⟩ := hv.2
    have h1 := hdist n v hv v (self_mem_voronoiCell _ v) x hx
    have h2 : dist x 0 < R₀ + 2 := mem_ball.1 hxb
    rw [mem_ball]
    linarith [dist_triangle v x 0]
  have hcov : ∀ n, D ⊆ ⋃ v ∈ V n, voronoiCell (S (n₁ + n)) v := fun n x hx => by
    have hnon := (hn₁ (n₁ + n) (Nat.le_add_right _ _)).2.1
    obtain ⟨v, hv, hxv⟩ := exists_mem_voronoiCell (hlocfin (n₁ + n)) hnon x
    have hxb : x ∈ ball (0 : Euc d) (R₀ + 2) := ball_subset_ball (by linarith) (hD hx)
    exact mem_iUnion₂.2 ⟨v, ⟨hv, x, hxv, hxb⟩, hxv⟩
  let G : ℕ → OrthogonalTiling d := fun n => patchTiling (hlocfin (n₁ + n)) (hVS n) (hfinV n) (hb n) (hcov n)
  have hGcell : ∀ n (i : (G n).V), ((G n).cell i).carrier = voronoiCell (S (n₁ + n)) ((G n).pos i) := fun _ _ => rfl
  have hGfin : ∀ n, Finite (G n).V := fun n => hfinV n
  have hGpos : ∀ n (i : (G n).V), (G n).pos i ∈ V n := fun n i => i.2
  have hsing : ∀ n, singularSet (G n) = ∅ := fun n => by
    have := hGfin n
    exact singularSet_eq_empty_of_finite (G n)
  have hdiamG : ∀ n (i : (G n).V), ediam ((G n).cell i).carrier ≤ ENNReal.ofReal (mesh (n₁ + n)) := fun n i =>
    (hg n _ (hGpos n i)).1
  refine ⟨n₁, G, ?_, hGfin, ?_, fun n => ?_⟩
  · -- the tiling sequence
    refine ⟨fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_, ?_⟩
    · have := hGfin n
      intro v
      exact Set.toFinite ((G n).neighbors v)
    · rw [hsing, sdiff_empty]
      rfl
    · refine ⟨fun x hx => ?_, zeroPerimeterAtInfinity_of_singularSet_eq_empty _ (hsing n)⟩
      rw [hsing, sdiff_empty] at hx
      exact (G n).cells_cover_domain hx
    · have := hGfin n
      exact Bornology.isBounded_iUnion.2 fun i => (hb n _ (hGpos n i))
    · have hlim : Tendsto (fun n => ENNReal.ofReal (mesh (n₁ + n))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n => mesh (n₁ + n)) atTop (𝓝 0) := by
          simpa [add_comm] using (tendsto_add_atTop_iff_nat n₁).2 hmesh
        simpa using ENNReal.tendsto_ofReal h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) fun n => ?_
      refine iSup_le fun i => ?_
      have hbd : ediam ((G n).cell i).carrier ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdiamG n i)
      show ENNReal.ofReal (diam ((G n).cell i).carrier) ≤ _
      rw [diam, ENNReal.ofReal_toReal hbd]
      exact hdiamG n i
  · -- the shape condition
    have hneigh : ∀ n (v : (G n).V), ∀ w ∈ (G n).neighbors v, (((G n).cell v).carrier ∩ ((G n).cell w).carrier).Nonempty :=
      fun n v w hw => hw.2.1
    refine ⟨4 * C, ρ, by positivity, hρ, fun n v => ?_⟩
    have hmem : ediam (starCell (G n) v) ≤ 4 * ENNReal.ofReal (mesh (n₁ + n)) := by
      refine ediam_le fun x hx y hy => ?_
      have h1 := edist_le_of_mem_starCell (G n) (hneigh n) (hdiamG n) v hx
      have h2 := edist_le_of_mem_starCell (G n) (hneigh n) (hdiamG n) v hy
      calc edist x y ≤ edist x ((G n).pos v) + edist y ((G n).pos v) := edist_triangle_right _ _ _
        _ ≤ 2 * ENNReal.ofReal (mesh (n₁ + n)) + 2 * ENNReal.ofReal (mesh (n₁ + n)) := add_le_add h1 h2
        _ = 4 * ENNReal.ofReal (mesh (n₁ + n)) := by rw [← add_mul]; norm_num
    refine hmem.trans ?_
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), mul_assoc]
    have h4 : ENNReal.ofReal 4 = 4 := by simp
    rw [h4]
    gcongr
    refine (hg n _ (hGpos n v)).2.trans ?_
    gcongr
    exact (subset_union_left : ((G n).cell v).carrier ⊆ _)
  · -- completeness
    refine ⟨isVoronoiPatch_patchTiling _ _ _ _ _, fun v hv hm => ?_, fun i hi w hw hwi hcond => ?_, fun i hi x hx => ?_⟩
    · obtain ⟨x, hx, hxb⟩ := hm
      exact ⟨⟨v, hv, x, hx, ball_subset_ball (by linarith) hxb⟩, rfl⟩
    · obtain ⟨y, hy, hyb⟩ := hi
      have hfacet : (voronoiCell (S (n₁ + n)) ((G n).pos i) ∩ voronoiCell (S (n₁ + n)) w).Nonempty := by
        by_contra hempty
        apply hcond
        simp only [voronoiCond]
        rw [not_nonempty_iff_eq_empty.1 hempty]
        simp
      obtain ⟨z, hzi, hzw⟩ := hfacet
      have h1 := hdist n _ (hGpos n i) z hzi y hy
      have h2 : dist y 0 < R₀ := mem_ball.1 hyb
      have hz : z ∈ ball (0 : Euc d) (R₀ + 2) := by
        rw [mem_ball]
        linarith [dist_triangle z y 0]
      exact ⟨⟨w, hw, z, hzw, hz⟩, rfl⟩
    · obtain ⟨y, hy, hyb⟩ := hi
      have h1 := hdist n _ (hGpos n i) x hx y hy
      have h2 : dist y 0 < R₀ := mem_ball.1 hyb
      rw [mem_ball]
      linarith [dist_triangle x y 0]

/-- The corrected form of `exists_retainedTilings`: `∀ᶠ n, (S n).Nonempty` is needed (finding W5#1). -/
theorem exists_retainedTilings' {D : Set (Euc d)} (hD : Bornology.IsBounded D) {S : ℕ → Set (Euc d)}
    (hS : HasLocalGeometry S) (hfin : ∀ n R, (S n ∩ ball 0 R).Finite) (hne : ∀ᶠ n in atTop, (S n).Nonempty) :
    ∃ (n₀ : ℕ) (G : ℕ → OrthogonalTiling d), IsTilingSequenceFor G D ∧ (∀ n, Finite (G n).V) ∧ ShapeCondition G ∧
      ∀ n, IsVoronoiPatch (S (n₀ + n)) (G n) := by
  obtain ⟨R, hR⟩ := hD.subset_ball 0
  obtain ⟨n₀, G, h1, h2, h3, h4⟩ := exists_completePatches hS hfin hne R (D := D)
    (hR.trans (ball_subset_ball (by linarith)))
  exact ⟨n₀, G, h1, h2, h3, fun n => (h4 n).patch⟩

end GMCTilings.Voronoi
