import ParameterizedWalk.Prototype.Tiling

/-!
# The singular set and the regions of a tiling

Paper §1.2 (blueprint W1 (1.5)–(1.9), W2 Lemma 3.A(a)): elementary facts on the singular set `X` of an
orthogonal tiling (closed, a compact set disjoint from `X` meets finitely many cells, no marked point and no
interior point of a cell lies in `X`, `X` lies in the closure of the union of the cells) and on the vertex sets
`V[U]`, `\overline{V[U]}`, `∂V[U]`.

Nothing here uses the zero perimeter condition.
-/

open Set
open scoped Topology

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ} (T : OrthogonalTiling d)

/-- A polytope is the closure of its interior. -/
theorem closure_interior_carrier (P : ConvexPolytope d) : closure (interior P.carrier) = P.carrier := by
  rw [P.convex.closure_interior_eq_closure_of_nonempty_interior P.interior_nonempty,
    P.compact.isClosed.closure_eq]

/-- The interior of a cell does not meet any other cell. -/
theorem disjoint_cell_interior {v w : T.V} (hvw : v ≠ w) :
    Disjoint (T.cell w).carrier (interior (T.cell v).carrier) := by
  rw [Set.disjoint_right]
  intro x hxv hxw
  rw [← closure_interior_carrier (T.cell w)] at hxw
  obtain ⟨y, hyv, hyw⟩ := mem_closure_iff.mp hxw _ isOpen_interior hxv
  exact (Set.disjoint_left.mp (T.interiors_pairwise_disjoint hvw) hyv) hyw

/-- Blueprint W2 Lemma 3.A(a): the vertex set is countable (the interiors are disjoint, open and non-empty). -/
theorem countable_vertices : Countable T.V :=
  (T.interiors_pairwise_disjoint.countable_of_isOpen_disjoint (fun _ => isOpen_interior)
    (fun v => (T.cell v).interior_nonempty))

theorem mem_singularSet_iff {x : Euc d} :
    x ∈ singularSet T ↔
      ∀ ε > (0 : ℝ), {v : T.V | ((T.cell v).carrier ∩ Metric.ball x ε).Nonempty}.Infinite :=
  Iff.rfl

/-- A point off the singular set has a ball meeting only finitely many cells. -/
theorem exists_ball_finite_of_notMem {x : Euc d} (hx : x ∉ singularSet T) :
    ∃ ε > (0 : ℝ), {v : T.V | ((T.cell v).carrier ∩ Metric.ball x ε).Nonempty}.Finite := by
  simpa [mem_singularSet_iff, Set.not_infinite] using hx

/-- `V[U]` is monotone in `U`. -/
theorem cellsMeeting_mono {U W : Set (Euc d)} (h : U ⊆ W) : cellsMeeting T U ⊆ cellsMeeting T W :=
  fun _ ⟨x, hxv, hxU⟩ => ⟨x, hxv, h hxU⟩

theorem mem_cellsMeeting_iff {U : Set (Euc d)} {v : T.V} :
    v ∈ cellsMeeting T U ↔ ((T.cell v).carrier ∩ U).Nonempty :=
  Iff.rfl

/-- Blueprint W1 Def 1.1: the singular set is closed. -/
theorem isClosed_singularSet : IsClosed (singularSet T) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  obtain ⟨ε, hε, hfin⟩ := exists_ball_finite_of_notMem T hx
  refine ⟨ε, hε, fun y hy hyX => ?_⟩
  have hδ : 0 < ε - dist y x := sub_pos.mpr hy
  refine hyX (ε - dist y x) hδ (hfin.subset ?_)
  rintro v ⟨z, hzv, hz⟩
  refine ⟨z, hzv, ?_⟩
  rw [Metric.mem_ball] at hz ⊢
  linarith [dist_triangle z y x]

/-- Blueprint W2 Lemma 3.A(a): a compact set disjoint from the singular set meets only finitely many cells. -/
theorem finite_cellsMeeting_of_isCompact {K : Set (Euc d)} (hK : IsCompact K)
    (hKX : Disjoint K (singularSet T)) : (cellsMeeting T K).Finite := by
  have hball : ∀ x ∈ K, ∃ ε > (0 : ℝ), (cellsMeeting T (Metric.ball x ε)).Finite := fun x hx =>
    exists_ball_finite_of_notMem T (Set.disjoint_left.mp hKX hx)
  choose! ε hε hfin using hball
  obtain ⟨t, htK, hcover⟩ := hK.elim_nhds_subcover (fun x => Metric.ball x (ε x))
    (fun x hx => Metric.ball_mem_nhds x (hε x hx))
  refine (t.finite_toSet.biUnion fun x hx => hfin x (htK x hx)).subset ?_
  rintro v ⟨y, hyv, hyK⟩
  obtain ⟨x, hxt, hy⟩ := Set.mem_iUnion₂.mp (hcover hyK)
  exact Set.mem_iUnion₂.mpr ⟨x, hxt, y, hyv, hy⟩

/-- An interior point of a cell has a ball meeting only that cell. -/
theorem notMem_singularSet_of_mem_interior {v : T.V} {x : Euc d}
    (hx : x ∈ interior (T.cell v).carrier) : x ∉ singularSet T := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  intro hX
  refine hX ε hε ((Set.finite_singleton v).subset ?_)
  rintro w ⟨z, hzw, hz⟩
  by_contra hne
  exact Set.disjoint_left.mp (disjoint_cell_interior T (Ne.symm hne)) hzw (hball hz)

/-- Blueprint W2 Lemma 3.A(a): no marked point lies in the singular set. -/
theorem pos_notMem_singularSet (v : T.V) : T.pos v ∉ singularSet T :=
  notMem_singularSet_of_mem_interior T (T.pos_mem_interior v)

/-- The singular set is disjoint from the interior of each cell. -/
theorem disjoint_singularSet_interior (v : T.V) :
    Disjoint (singularSet T) (interior (T.cell v).carrier) :=
  Set.disjoint_right.mpr fun _ hx => notMem_singularSet_of_mem_interior T hx

/-- Blueprint W2 (standing assumptions): `X ⊆ \overline{⋃_v P_v}`. -/
theorem singularSet_subset_closure_iUnion :
    singularSet T ⊆ closure (⋃ v, (T.cell v).carrier) := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨v, y, hyv, hy⟩ := (hx ε hε).nonempty
  refine ⟨y, Set.mem_iUnion.mpr ⟨v, hyv⟩, ?_⟩
  simpa [dist_comm] using hy

/-- A bounded tiling has a compact singular set. -/
theorem isCompact_singularSet (hb : Bornology.IsBounded (⋃ v, (T.cell v).carrier)) :
    IsCompact (singularSet T) :=
  (hb.closure.subset (singularSet_subset_closure_iUnion T)).isCompact_closure.of_isClosed_subset
    (isClosed_singularSet T) subset_closure

/-- A tiling with finitely many cells has an empty singular set. -/
theorem singularSet_eq_empty_of_finite [Finite T.V] : singularSet T = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  exact hx 1 one_pos (Set.toFinite _)

/-! ### The vertex sets `V[U]`, `\overline{V[U]}`, `∂V[U]` -/

/-- `V ∩ U ⊆ V[U]` (`Ṽ[U] ⊆ V[U]`, paper (1.6)). -/
theorem interiorVertices_subset_cellsMeeting (U : Set (Euc d)) :
    T.interiorVertices U ⊆ cellsMeeting T U :=
  fun v hv => ⟨T.pos v, interior_subset (T.pos_mem_interior v), hv⟩

/-- A cell meeting an open set meets it in its interior (blueprint W2 (3.5)). -/
theorem exists_mem_interior_inter {U : Set (Euc d)} (hU : IsOpen U) {v : T.V}
    (hv : v ∈ cellsMeeting T U) : (interior (T.cell v).carrier ∩ U).Nonempty := by
  obtain ⟨x, hxv, hxU⟩ := hv
  rw [← closure_interior_carrier (T.cell v)] at hxv
  obtain ⟨y, hyU, hyv⟩ := mem_closure_iff.mp hxv U hU hxU
  exact ⟨y, hyv, hyU⟩

theorem subset_closedCellsMeeting (U : Set (Euc d)) : cellsMeeting T U ⊆ closedCellsMeeting T U :=
  Set.subset_union_left

theorem mem_closedCellsMeeting_iff {U : Set (Euc d)} {w : T.V} :
    w ∈ closedCellsMeeting T U ↔
      w ∈ cellsMeeting T U ∨ w ∉ cellsMeeting T U ∧ ∃ v ∈ cellsMeeting T U, T.adj v w :=
  Iff.rfl

/-- `\overline{V[U]} = V[U] ∪ ∂V[U]`. -/
theorem closedCellsMeeting_eq_union (U : Set (Euc d)) :
    closedCellsMeeting T U = cellsMeeting T U ∪ boundaryCellsMeeting T U :=
  rfl

/-- `V[U]` and `∂V[U]` are disjoint. -/
theorem disjoint_cellsMeeting_boundary (U : Set (Euc d)) :
    Disjoint (cellsMeeting T U) (boundaryCellsMeeting T U) :=
  Set.disjoint_right.mpr fun _ hw => hw.1

theorem mem_boundaryCellsMeeting_iff {U : Set (Euc d)} {w : T.V} :
    w ∈ boundaryCellsMeeting T U ↔ w ∉ cellsMeeting T U ∧ ∃ v ∈ cellsMeeting T U, T.adj v w :=
  Iff.rfl

/-- A vertex of `∂V[U]` has a cell disjoint from `U`. -/
theorem disjoint_cell_of_mem_boundaryCellsMeeting {U : Set (Euc d)} {w : T.V}
    (hw : w ∈ boundaryCellsMeeting T U) : Disjoint (T.cell w).carrier U :=
  Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hw.1)

/-- A neighbour of a vertex of `V[U]` lies in `\overline{V[U]}`. -/
theorem mem_closedCellsMeeting_of_adj {U : Set (Euc d)} {v w : T.V} (hv : v ∈ cellsMeeting T U)
    (hvw : T.adj v w) : w ∈ closedCellsMeeting T U := by
  by_cases hw : w ∈ cellsMeeting T U
  · exact Or.inl hw
  · exact Or.inr ⟨hw, v, hv, hvw⟩

/-- `V[U]` is finite when `closure U` is compact and disjoint from the singular set. -/
theorem finite_cellsMeeting_of_closure {U : Set (Euc d)} (hU : Bornology.IsBounded U)
    (hUX : Disjoint (closure U) (singularSet T)) : (cellsMeeting T U).Finite :=
  (finite_cellsMeeting_of_isCompact T hU.isCompact_closure hUX).subset
    (cellsMeeting_mono T subset_closure)

/-- In a locally finite tiling graph, `\overline{A}` is finite for finite `A`; so `\overline{V[U]}` is finite
when `V[U]` is. -/
theorem finite_closedCellsMeeting {U : Set (Euc d)} (hfin : GraphLocallyFinite T)
    (hU : (cellsMeeting T U).Finite) : (closedCellsMeeting T U).Finite :=
  hU.union (T.vertexBoundary_finite hU fun v _ => hfin v)

/-- A tiling with finitely many cells has finite regions. -/
theorem finite_closedCellsMeeting_of_finite [Finite T.V] (U : Set (Euc d)) :
    (closedCellsMeeting T U).Finite :=
  Set.toFinite _

/-! ### Mesh and the location of the cells of `\overline{V[U]}` -/

/-- Blueprint W2 Lemma 3.D(a), first step: every point of a cell of `\overline{V[U]}` is within two meshes of
a point of `U`. -/
theorem exists_dist_le_two_mesh_of_mem_closedCellsMeeting {U : Set (Euc d)} {v : T.V}
    (hv : v ∈ closedCellsMeeting T U) (hmesh : T.mesh ≠ ⊤) {y : Euc d}
    (hy : y ∈ (T.cell v).carrier) : ∃ x ∈ U, dist y x ≤ 2 * T.mesh.toReal := by
  have hm : 0 ≤ T.mesh.toReal := ENNReal.toReal_nonneg
  rcases hv with hv | ⟨-, a, ⟨x, hxa, hxU⟩, hav⟩
  · obtain ⟨x, hxv, hxU⟩ := hv
    exact ⟨x, hxU, (T.toTilingData.dist_le_mesh hy hxv hmesh).trans (by linarith)⟩
  · obtain ⟨z, hza, hzv⟩ := hav.2.1
    refine ⟨x, hxU, ?_⟩
    calc dist y x ≤ dist y z + dist z x := dist_triangle _ _ _
      _ ≤ T.mesh.toReal + T.mesh.toReal :=
        add_le_add (T.toTilingData.dist_le_mesh hy hzv hmesh) (T.toTilingData.dist_le_mesh hza hxa hmesh)
      _ = 2 * T.mesh.toReal := (two_mul _).symm

/-- Blueprint W2 Lemma 3.D(a) (and W1 Setup 1.4): a cell of `\overline{V[U]}` lies in `D` as soon as the
`δ`-thickening of `U` lies in `D` and `2 ε < δ`. -/
theorem cell_subset_of_mem_closedCellsMeeting {U D : Set (Euc d)} {v : T.V}
    (hv : v ∈ closedCellsMeeting T U) (hmesh : T.mesh ≠ ⊤) {δ : ℝ}
    (hcollar : Metric.cthickening δ (closure U) ⊆ D) (hδ : 2 * T.mesh.toReal ≤ δ) :
    (T.cell v).carrier ⊆ D := by
  intro y hy
  obtain ⟨x, hxU, hxy⟩ := exists_dist_le_two_mesh_of_mem_closedCellsMeeting T hv hmesh hy
  exact hcollar (Metric.mem_cthickening_of_dist_le y x δ _ (subset_closure hxU) (hxy.trans hδ))

/-- `Q_v ⊆ P_v ∪ ⋃_{w ∼ v} P_w`, from BRG's `dualPolytope_subset_cells`. -/
theorem starCell_subset (v : T.V) :
    starCell T v ⊆ (T.cell v).carrier ∪ ⋃ w ∈ T.neighbors v, (T.cell w).carrier := by
  rintro y (hy | hy)
  · exact Or.inl hy
  · obtain ⟨w, hw, hyw⟩ := mem_iUnion₂.mp hy
    rcases T.toTilingData.dualPolytope_subset_cells v w hyw with h | h
    · exact Or.inl h
    · exact Or.inr (mem_iUnion₂.mpr ⟨w, hw, h⟩)

/-- Blueprint W1 Setup 1.4: every point of `Q_v`, `v ∈ \overline{V[U]}`, is within three meshes of a point of `U`. -/
theorem exists_dist_le_three_mesh_of_mem_starCell {U : Set (Euc d)} {v : T.V}
    (hv : v ∈ closedCellsMeeting T U) (hmesh : T.mesh ≠ ⊤) {y : Euc d} (hy : y ∈ starCell T v) :
    ∃ x ∈ U, dist y x ≤ 3 * T.mesh.toReal := by
  have hm : 0 ≤ T.mesh.toReal := ENNReal.toReal_nonneg
  rcases starCell_subset T v hy with h | h
  · obtain ⟨x, hxU, hxy⟩ := exists_dist_le_two_mesh_of_mem_closedCellsMeeting T hv hmesh h
    exact ⟨x, hxU, hxy.trans (by linarith)⟩
  · obtain ⟨w, hw, hyw⟩ := mem_iUnion₂.mp h
    obtain ⟨z, hzv, hzw⟩ := (show T.adj v w from hw).2.1
    obtain ⟨x, hxU, hxz⟩ := exists_dist_le_two_mesh_of_mem_closedCellsMeeting T hv hmesh hzv
    refine ⟨x, hxU, ?_⟩
    calc dist y x ≤ dist y z + dist z x := dist_triangle _ _ _
      _ ≤ T.mesh.toReal + 2 * T.mesh.toReal :=
        add_le_add (T.toTilingData.dist_le_mesh hyw hzw hmesh) hxz
      _ = 3 * T.mesh.toReal := by ring

end ParameterizedWalk
