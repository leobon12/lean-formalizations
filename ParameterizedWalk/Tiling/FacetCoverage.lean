import BouRabeeGwynne.PolytopeGaussGreen
import ParameterizedWalk.Tiling.SingularSet

/-!
# Almost-everywhere facet coverage and Gauss–Green for cells touching the singular set

Blueprint W2 Lemma 3.D(b), W3 Lemma 4.A(c) (requests Q12, Q18). BRG's coverage and Gauss–Green theorems
(`frontier_eq_iUnion_contacts`, `sum_surfaceFlux_eq_integral_laplacian`) assume that the cell lies in
`interior T.domain`, which fails for a cell touching the singular set `X`. Here that hypothesis is replaced
by `EssentiallyCovered T v`: the part of the cell outside `interior T.domain` is `H^{d-1}`-null. With
`T.domain = D \ X` this follows from `P_v ⊆ D`, `D` open and `H^{d-1}(X) = 0`
(`essentiallyCovered_of_singularSet_null`).
-/

open scoped BigOperators ENNReal MeasureTheory Topology
open MeasureTheory Laplacian

namespace ParameterizedWalk.CellGeometry

open BouRabeeGwynne

variable {d : ℕ} (T : OrthogonalTiling d)

/-- The part of the cell outside the open covered region has no `(d-1)`-dimensional measure. This is what
replaces BRG's hypothesis `(T.cell v).carrier ⊆ interior T.domain`. -/
def EssentiallyCovered (v : T.V) : Prop :=
  μHE[d - 1] ((T.cell v).carrier \ interior T.domain) = 0

variable {T}

/-- A cell in the interior of the domain is essentially covered. -/
theorem essentiallyCovered_of_subset {v : T.V}
    (hv : (T.cell v).carrier ⊆ interior T.domain) : EssentiallyCovered T v := by
  simp [EssentiallyCovered, Set.sdiff_eq_empty.mpr hv]

/-- With `T.domain = D \ X` (the representation of ARCHITECTURE §2.1), a cell inside the open set `D` is
essentially covered as soon as `H^{d-1}(X) = 0`. -/
theorem essentiallyCovered_of_singularSet_null {D : Set (Euc d)} (hD : IsOpen D)
    (hdom : T.domain = D \ singularSet T) (hX : μHE[d - 1] (singularSet T) = 0) {v : T.V}
    (hv : (T.cell v).carrier ⊆ D) : EssentiallyCovered T v := by
  have hopen : IsOpen T.domain := by
    rw [hdom]; exact hD.sdiff (isClosed_singularSet T)
  refine measure_mono_null (fun x hx => ?_) hX
  rw [hopen.interior_eq, hdom] at hx
  by_contra hxX
  exact hx.2 ⟨hv hx.1, hxX⟩

/-- The contacts with non-neighbours are jointly `H^{d-1}`-null. -/
theorem measure_iUnion_facet_not_adj (hd : 1 ≤ d) (v : T.V) :
    μHE[d - 1] (⋃ w : {w : T.V // w ≠ v ∧ ¬ T.adj v w}, T.facet v w) = 0 := by
  have := countable_vertices T
  rw [measure_iUnion_null_iff]
  rintro ⟨w, hwv, hw⟩
  exact T.toTilingData.facetVolume_eq_zero_of_not_adj hd hwv.symm hw

/-- Blueprint Lemma 3.D(b), W3 Lemma 4.A(c): `H^{d-1}(∂P_v \ ⋃_{w ∼ v} H_{v,w}) = 0`. -/
theorem measure_frontier_diff_iUnion_neighbors (hd : 1 ≤ d) {v : T.V}
    (hv : EssentiallyCovered T v) :
    μHE[d - 1] (frontier (T.cell v).carrier \ ⋃ w ∈ T.neighbors v, T.facet v w) = 0 := by
  refine measure_mono_null (t := ((T.cell v).carrier \ interior T.domain) ∪
    ⋃ w : {w : T.V // w ≠ v ∧ ¬ T.adj v w}, T.facet v w) ?_
    (measure_union_null hv (measure_iUnion_facet_not_adj hd v))
  rintro x ⟨hx, hxn⟩
  have hxP : x ∈ (T.cell v).carrier := (T.cell v).compact.isClosed.frontier_subset hx
  by_cases hxD : x ∈ interior T.domain
  · obtain ⟨w, hwv, hxw⟩ := T.toTilingData.frontier_point_mem_other_cell hx hxD
    right
    refine Set.mem_iUnion.mpr ⟨⟨w, hwv, fun hadj => hxn ?_⟩, hxP, hxw⟩
    exact Set.mem_iUnion₂.mpr ⟨w, hadj, hxP, hxw⟩
  · exact Or.inl ⟨hxP, hxD⟩

/-- Blueprint Lemma 3.D(b) as a decomposition of the surface measure of `∂P_v` into the contacts with the
neighbours of `v`. -/
theorem frontier_restrict_eq_sum_neighbors (hd : 1 ≤ d) {v : T.V} (hv : EssentiallyCovered T v)
    (hfin : (T.neighbors v).Finite) :
    (μHE[d - 1]).restrict (frontier (T.cell v).carrier) =
      ∑ w ∈ T.neighborFinset v hfin, (μHE[d - 1]).restrict (T.facet v w) := by
  classical
  let F := T.neighborFinset v hfin
  have hsub : (⋃ w ∈ T.neighbors v, T.facet v w) ⊆ frontier (T.cell v).carrier := by
    intro x hx
    obtain ⟨w, hw, hxw⟩ := Set.mem_iUnion₂.mp hx
    exact T.toTilingData.facet_subset_frontier_left hw.1 hxw
  have hrep : (⋃ w ∈ T.neighbors v, T.facet v w) = ⋃ w : F, T.facet v w := by
    ext x
    simp only [Set.mem_iUnion, F]
    constructor
    · rintro ⟨w, hw, hx⟩
      exact ⟨⟨w, (T.mem_neighborFinset hfin).mpr hw⟩, hx⟩
    · rintro ⟨w, hx⟩
      exact ⟨w.val, (T.mem_neighborFinset hfin).mp w.property, hx⟩
  have hae : frontier (T.cell v).carrier =ᵐ[μHE[d - 1]] ⋃ w : F, T.facet v w := by
    rw [← hrep]
    refine (ae_eq_set.mpr ⟨measure_frontier_diff_iUnion_neighbors hd hv, ?_⟩)
    rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]
  have hdisj : Pairwise (fun w u : F => AEDisjoint (μHE[d - 1])
      (T.facet v w) (T.facet v u)) := by
    intro w u hwu
    have hw := (T.mem_neighborFinset hfin).mp w.property
    have hu := (T.mem_neighborFinset hfin).mp u.property
    exact T.toTilingData.facet_inter_facet_measure_zero hd hw.1 hu.1
      (fun heq => hwu (Subtype.ext heq))
  rw [Measure.restrict_congr_set hae, Measure.restrict_iUnion_ae hdisj]
  · exact Measure.sum_coe_finset F (fun w => (μHE[d - 1]).restrict (T.facet v w))
  · intro w
    exact (T.toTilingData.facet_compact v w).isClosed.measurableSet.nullMeasurableSet

/-- W3 Lemma 4.A(c): integrals over `∂P_v` split as a sum over the contacts with the neighbours. -/
theorem integral_frontier_eq_sum_neighbors (hd : 1 ≤ d) {v : T.V} (hv : EssentiallyCovered T v)
    (hfin : (T.neighbors v).Finite) {g : Euc d → ℝ}
    (hg : IntegrableOn g (frontier (T.cell v).carrier) (μHE[d - 1])) :
    ∫ x in frontier (T.cell v).carrier, g x ∂μHE[d - 1] =
      ∑ w ∈ T.neighborFinset v hfin, ∫ x in T.facet v w, g x ∂μHE[d - 1] := by
  rw [frontier_restrict_eq_sum_neighbors hd hv hfin]
  apply integral_finsetSum_measure
  intro w hw
  exact hg.mono_set (T.toTilingData.facet_subset_frontier_left
    ((T.mem_neighborFinset hfin).mp hw).1)

section Projection

/-- Almost every line through the cell avoids the uncovered part of the cell, the contacts with
non-neighbours, and the contacts parallel to it. -/
theorem ae_good_column (hd : 1 ≤ d) (e : Euc d) (he : e ≠ 0) {v : T.V}
    (hv : EssentiallyCovered T v) :
    ∀ᵐ y ∂μHE[d - 1],
      (y ∉ hyperplaneProjection e '' ((T.cell v).carrier \ interior T.domain)) ∧
      ∀ w, w ≠ v → y ∈ hyperplaneProjection e '' T.facet v w →
        T.adj v w ∧ inner ℝ (T.pos w - T.pos v) e ≠ 0 := by
  have := countable_vertices T
  have h1 : ∀ᵐ y ∂μHE[d - 1],
      y ∉ hyperplaneProjection e '' ((T.cell v).carrier \ interior T.domain) := by
    apply measure_eq_zero_iff_ae_notMem.mp
    exact le_antisymm ((lipschitzOne_euclideanHausdorffMeasure_image_le
      (hyperplaneProjection_lipschitz e) _).trans_eq hv) zero_le
  have heach (w : T.V) : ∀ᵐ y ∂μHE[d - 1], w ≠ v → y ∈ hyperplaneProjection e '' T.facet v w →
      T.adj v w ∧ inner ℝ (T.pos w - T.pos v) e ≠ 0 := by
    by_cases hwv : w = v
    · exact Filter.Eventually.of_forall fun _ h => (h hwv).elim
    by_cases hadj : T.adj v w
    · by_cases hn : inner ℝ (T.pos w - T.pos v) e = 0
      · have hz := T.projected_parallel_facet_measure_zero e he hadj
          (by rwa [real_inner_comm])
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with y hy
        exact fun _ h => (hy h).elim
      · exact Filter.Eventually.of_forall fun _ _ _ => ⟨hadj, hn⟩
    · have hz : μHE[d - 1] (hyperplaneProjection e '' T.facet v w) = 0 :=
        le_antisymm ((T.projected_facet_measure_le e v w).trans_eq
          (T.toTilingData.facetVolume_eq_zero_of_not_adj hd (Ne.symm hwv) hadj)) zero_le
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with y hy
      exact fun _ h => (hy h).elim
  filter_upwards [h1, ae_all_iff.mpr heach] with y hy1 hy2
  exact ⟨hy1, fun w hw => hy2 w hw⟩

/-- The neighbours of `v` lying ahead of `v` in the direction `e`. -/
noncomputable def upperNeighbors (e : Euc d) (v : T.V) (hfin : (T.neighbors v).Finite) :
    Finset T.V := by
  classical
  exact (T.neighborFinset v hfin).filter (fun w => 0 < inner ℝ (T.pos w - T.pos v) e)

/-- The neighbours of `v` lying behind `v` in the direction `e`. -/
noncomputable def lowerNeighbors (e : Euc d) (v : T.V) (hfin : (T.neighbors v).Finite) :
    Finset T.V := by
  classical
  exact (T.neighborFinset v hfin).filter (fun w => inner ℝ (T.pos w - T.pos v) e < 0)

/-- Almost every line through an essentially covered cell ends on a contact with a neighbour ahead of `v`
(`T.projectedBase_ae_eq_iUnion_upperContacts` for cells touching `X`). -/
theorem projectedBase_ae_eq_iUnion_upperNeighbors (hd : 1 ≤ d) {e : Euc d}
    (he : e ≠ 0) {v : T.V} (hv : EssentiallyCovered T v) (hfin : (T.neighbors v).Finite) :
    (T.cell v).projectedBase e he =ᵐ[μHE[d - 1]]
      ⋃ w ∈ upperNeighbors e v hfin, hyperplaneProjection e '' T.facet v w := by
  classical
  filter_upwards [ae_good_column hd e he hv] with y hgood
  apply propext
  constructor
  · intro hy
    have hzv : (T.cell v).upperEndpoint e he y ∈ (T.cell v).carrier :=
      ((T.cell v).mem_line_iff he y _).mpr ⟨hy.2.1, hy.2.2, le_rfl⟩
    have hzD : (T.cell v).upperEndpoint e he y ∈ interior T.domain := by
      by_contra hn
      exact hgood.1 ⟨_, ⟨hzv, hn⟩, (T.cell v).project_upperEndpoint he hy⟩
    obtain ⟨w, hwv, hz, hyw, hgreater⟩ :=
      T.toTilingData.exists_touching_upperFiber_gt e he v hy hzD
    have hyp : y ∈ hyperplaneProjection e '' T.facet v w :=
      ⟨_, hz, (T.cell v).project_upperEndpoint he hy⟩
    obtain ⟨hadj, hne⟩ := hgood.2 w hwv hyp
    have huzw : (T.cell w).upperEndpoint e he y ∈ (T.cell w).carrier :=
      ((T.cell w).mem_line_iff he y _).mpr ⟨hyw.2.1, hyw.2.2, le_rfl⟩
    have hn := (T.facet_normal_separation hd hadj hz).2.1 _ huzw
    have hdiff : (T.cell w).upperEndpoint e he y - (T.cell v).upperEndpoint e he y =
        ((T.cell w).upperFiber e he y - (T.cell v).upperFiber e he y) • e := by
      simp only [ConvexPolytope.upperEndpoint, sub_smul]
      abel
    rw [hdiff, inner_smul_right] at hn
    have hnonneg := (mul_nonneg_iff_of_pos_left (sub_pos.mpr hgreater)).mp hn
    have hpos := lt_of_le_of_ne hnonneg hne.symm
    refine Set.mem_iUnion₂.mpr ⟨w, ?_, hyp⟩
    exact Finset.mem_filter.mpr ⟨(T.mem_neighborFinset hfin).mpr hadj, hpos⟩
  · intro hy
    obtain ⟨w, hw, hy⟩ := Set.mem_iUnion₂.mp hy
    exact T.project_facet_subset_projectedBase he v w hy

/-- Almost every line through an essentially covered cell starts on a contact with a neighbour behind `v`. -/
theorem projectedBase_ae_eq_iUnion_lowerNeighbors (hd : 1 ≤ d) {e : Euc d}
    (he : e ≠ 0) {v : T.V} (hv : EssentiallyCovered T v) (hfin : (T.neighbors v).Finite) :
    (T.cell v).projectedBase e he =ᵐ[μHE[d - 1]]
      ⋃ w ∈ lowerNeighbors e v hfin, hyperplaneProjection e '' T.facet v w := by
  classical
  filter_upwards [ae_good_column hd e he hv] with y hgood
  apply propext
  constructor
  · intro hy
    have hzv : (T.cell v).lowerEndpoint e he y ∈ (T.cell v).carrier :=
      ((T.cell v).mem_line_iff he y _).mpr ⟨hy.2.1, le_rfl, hy.2.2⟩
    have hzD : (T.cell v).lowerEndpoint e he y ∈ interior T.domain := by
      by_contra hn
      exact hgood.1 ⟨_, ⟨hzv, hn⟩, (T.cell v).project_lowerEndpoint he hy⟩
    obtain ⟨w, hwv, hz, hyw, hless⟩ :=
      T.toTilingData.exists_touching_lowerFiber_lt e he v hy hzD
    have hyp : y ∈ hyperplaneProjection e '' T.facet v w :=
      ⟨_, hz, (T.cell v).project_lowerEndpoint he hy⟩
    obtain ⟨hadj, hne⟩ := hgood.2 w hwv hyp
    have hlzw : (T.cell w).lowerEndpoint e he y ∈ (T.cell w).carrier :=
      ((T.cell w).mem_line_iff he y _).mpr ⟨hyw.2.1, le_rfl, hyw.2.2⟩
    have hn := (T.facet_normal_separation hd hadj hz).2.1 _ hlzw
    have hdiff : (T.cell w).lowerEndpoint e he y - (T.cell v).lowerEndpoint e he y =
        ((T.cell w).lowerFiber e he y - (T.cell v).lowerFiber e he y) • e := by
      simp only [ConvexPolytope.lowerEndpoint, sub_smul]
      abel
    rw [hdiff, inner_smul_right] at hn
    have hnonpos : inner ℝ (T.pos w - T.pos v) e ≤ 0 := by
      by_contra h
      exact (not_lt_of_ge hn) (mul_neg_of_neg_of_pos (sub_neg.mpr hless) (lt_of_not_ge h))
    have hneg := lt_of_le_of_ne hnonpos hne
    refine Set.mem_iUnion₂.mpr ⟨w, ?_, hyp⟩
    exact Finset.mem_filter.mpr ⟨(T.mem_neighborFinset hfin).mpr hadj, hneg⟩
  · intro hy
    obtain ⟨w, hw, hy⟩ := Set.mem_iUnion₂.mp hy
    exact T.project_facet_subset_projectedBase he v w hy

theorem integral_projectedBase_eq_sum_upperNeighbors (hd : 1 ≤ d) {e : Euc d}
    (he : e ≠ 0) {v : T.V} (hv : EssentiallyCovered T v) (hfin : (T.neighbors v).Finite)
    {f : Euc d → ℝ} (hf : IntegrableOn f ((T.cell v).projectedBase e he) (μHE[d - 1])) :
    (∫ y in (T.cell v).projectedBase e he, f y ∂μHE[d - 1]) =
      ∑ w ∈ upperNeighbors e v hfin, ∫ y in hyperplaneProjection e '' T.facet v w, f y ∂μHE[d - 1] := by
  classical
  let F := upperNeighbors e v hfin
  have hrep : (⋃ w ∈ F, hyperplaneProjection e '' T.facet v w) =
      ⋃ w : F, hyperplaneProjection e '' T.facet v w := by
    ext y
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨w, hw, hy⟩
      exact ⟨⟨w, hw⟩, hy⟩
    · rintro ⟨w, hy⟩
      exact ⟨w.val, w.property, hy⟩
  have hdisj : Pairwise (fun w u : F => AEDisjoint (μHE[d - 1])
      (hyperplaneProjection e '' T.facet v w) (hyperplaneProjection e '' T.facet v u)) := by
    intro w u hwu
    have hw := Finset.mem_filter.mp w.property
    have hu := Finset.mem_filter.mp u.property
    have hwa := (T.mem_neighborFinset hfin).mp hw.1
    have hua := (T.mem_neighborFinset hfin).mp hu.1
    change μHE[d - 1] ((hyperplaneProjection e '' T.facet v w) ∩
      (hyperplaneProjection e '' T.facet v u)) = 0
    rw [T.project_facet_inter_of_pos hd he hwa hua hw.2 hu.2]
    refine le_antisymm ?_ zero_le
    calc
      μHE[d - 1] (hyperplaneProjection e '' (T.facet v w ∩ T.facet v u)) ≤
          μHE[d - 1] (T.facet v w ∩ T.facet v u) :=
        lipschitzOne_euclideanHausdorffMeasure_image_le (hyperplaneProjection_lipschitz e) _
      _ = 0 := T.toTilingData.facet_inter_facet_measure_zero hd hwa.1 hua.1
        (fun h => hwu (Subtype.ext h))
  have hmeas : (μHE[d - 1]).restrict ((T.cell v).projectedBase e he) =
      ∑ w ∈ F, (μHE[d - 1]).restrict (hyperplaneProjection e '' T.facet v w) := by
    rw [Measure.restrict_congr_set (projectedBase_ae_eq_iUnion_upperNeighbors hd he hv hfin), hrep,
      Measure.restrict_iUnion_ae hdisj]
    · exact Measure.sum_coe_finset F
        (fun w => (μHE[d - 1]).restrict (hyperplaneProjection e '' T.facet v w))
    · intro w
      exact (T.projected_facet_compact e v w).isClosed.measurableSet.nullMeasurableSet
  rw [hmeas]
  apply integral_finsetSum_measure
  intro w _
  exact hf.mono_set (T.project_facet_subset_projectedBase he v w)

theorem integral_projectedBase_eq_sum_lowerNeighbors (hd : 1 ≤ d) {e : Euc d}
    (he : e ≠ 0) {v : T.V} (hv : EssentiallyCovered T v) (hfin : (T.neighbors v).Finite)
    {f : Euc d → ℝ} (hf : IntegrableOn f ((T.cell v).projectedBase e he) (μHE[d - 1])) :
    (∫ y in (T.cell v).projectedBase e he, f y ∂μHE[d - 1]) =
      ∑ w ∈ lowerNeighbors e v hfin, ∫ y in hyperplaneProjection e '' T.facet v w, f y ∂μHE[d - 1] := by
  classical
  let F := lowerNeighbors e v hfin
  have hrep : (⋃ w ∈ F, hyperplaneProjection e '' T.facet v w) =
      ⋃ w : F, hyperplaneProjection e '' T.facet v w := by
    ext y
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨w, hw, hy⟩
      exact ⟨⟨w, hw⟩, hy⟩
    · rintro ⟨w, hy⟩
      exact ⟨w.val, w.property, hy⟩
  have hdisj : Pairwise (fun w u : F => AEDisjoint (μHE[d - 1])
      (hyperplaneProjection e '' T.facet v w) (hyperplaneProjection e '' T.facet v u)) := by
    intro w u hwu
    have hw := Finset.mem_filter.mp w.property
    have hu := Finset.mem_filter.mp u.property
    have hwa := (T.mem_neighborFinset hfin).mp hw.1
    have hua := (T.mem_neighborFinset hfin).mp hu.1
    change μHE[d - 1] ((hyperplaneProjection e '' T.facet v w) ∩
      (hyperplaneProjection e '' T.facet v u)) = 0
    rw [T.project_facet_inter_of_neg hd he hwa hua hw.2 hu.2]
    refine le_antisymm ?_ zero_le
    calc
      μHE[d - 1] (hyperplaneProjection e '' (T.facet v w ∩ T.facet v u)) ≤
          μHE[d - 1] (T.facet v w ∩ T.facet v u) :=
        lipschitzOne_euclideanHausdorffMeasure_image_le (hyperplaneProjection_lipschitz e) _
      _ = 0 := T.toTilingData.facet_inter_facet_measure_zero hd hwa.1 hua.1
        (fun h => hwu (Subtype.ext h))
  have hmeas : (μHE[d - 1]).restrict ((T.cell v).projectedBase e he) =
      ∑ w ∈ F, (μHE[d - 1]).restrict (hyperplaneProjection e '' T.facet v w) := by
    rw [Measure.restrict_congr_set (projectedBase_ae_eq_iUnion_lowerNeighbors hd he hv hfin), hrep,
      Measure.restrict_iUnion_ae hdisj]
    · exact Measure.sum_coe_finset F
        (fun w => (μHE[d - 1]).restrict (hyperplaneProjection e '' T.facet v w))
    · intro w
      exact (T.projected_facet_compact e v w).isClosed.measurableSet.nullMeasurableSet
  rw [hmeas]
  apply integral_finsetSum_measure
  intro w _
  exact hf.mono_set (T.project_facet_subset_projectedBase he v w)

end Projection

section GaussGreen

variable {n : ℕ} {T : OrthogonalTiling (n + 1)}

/-- Coordinate divergence theorem for an essentially covered cell, with its contacts with neighbours
(`T.sum_coordinate_contact_integral_eq_integral_fderiv` for cells touching `X`). -/
theorem sum_coordinate_contact_integral_eq_integral_fderiv
    (i : Fin (n + 1)) {v : T.V} (hv : EssentiallyCovered T v) (hfin : (T.neighbors v).Finite)
    {W : Set (Euc (n + 1))} (hW : IsOpen W) (hPW : (T.cell v).carrier ⊆ W)
    {f : Euc (n + 1) → ℝ} (hf : ContDiffOn ℝ 1 f W) :
    (∑ w ∈ T.neighborFinset v hfin,
      ∫ x in T.facet v w, ((T.pos w - T.pos v) i / ‖T.pos w - T.pos v‖) * f x ∂μHE[n]) =
        ∫ x in (T.cell v).carrier, (fderiv ℝ f x) (coordinateAxis i) ∂volume := by
  classical
  let e := coordinateAxis (n := n) i
  let he := coordinateAxis_ne_zero (n := n) i
  let P := T.cell v
  let N := T.neighborFinset v hfin
  let U : T.V → ℝ := fun w => ∫ y in hyperplaneProjection e '' T.facet v w,
    f (P.upperEndpoint e he y) ∂μHE[n]
  let L : T.V → ℝ := fun w => ∫ y in hyperplaneProjection e '' T.facet v w,
    f (P.lowerEndpoint e he y) ∂μHE[n]
  have hterm (w : T.V) (hw : w ∈ N) :
      (∫ x in T.facet v w, ((T.pos w - T.pos v) i / ‖T.pos w - T.pos v‖) * f x ∂μHE[n]) =
        (if 0 < (T.pos w - T.pos v) i then U w else 0) -
          (if (T.pos w - T.pos v) i < 0 then L w else 0) := by
    have hadj := (T.mem_neighborFinset hfin).mp hw
    rcases lt_trichotomy 0 ((T.pos w - T.pos v) i) with hp | hz | hn
    · simp only [hp, not_lt_of_ge hp.le, ↓reduceIte, sub_zero]
      exact T.integral_upper_contact_eq_projection i hadj hp f
    · simp only [← hz, div_eq_mul_inv, zero_mul, integral_zero, lt_self_iff_false,
        ↓reduceIte, sub_zero]
    · simp only [hn, not_lt_of_ge hn.le, ↓reduceIte, zero_sub]
      exact T.integral_lower_contact_eq_projection i hadj hn f
  have hupper := integral_projectedBase_eq_sum_upperNeighbors (by omega) he hv hfin
    (T.integrableOn_upperEndpoint i v (hf.continuousOn.mono hPW))
  have hlower := integral_projectedBase_eq_sum_lowerNeighbors (by omega) he hv hfin
    (T.integrableOn_lowerEndpoint i v (hf.continuousOn.mono hPW))
  simp only [upperNeighbors, lowerNeighbors, Finset.sum_filter] at hupper hlower
  simp only [inner_coordinateAxis_right] at hupper hlower
  calc
    _ = ∑ w ∈ N, ((if 0 < (T.pos w - T.pos v) i then U w else 0) -
        (if (T.pos w - T.pos v) i < 0 then L w else 0)) := Finset.sum_congr rfl hterm
    _ = (∫ y in P.projectedBase e he, f (P.upperEndpoint e he y) ∂μHE[n]) -
        (∫ y in P.projectedBase e he, f (P.lowerEndpoint e he y) ∂μHE[n]) := by
      rw [Finset.sum_sub_distrib]
      exact congrArg₂ (· - ·) hupper.symm hlower.symm
    _ = ∫ y in P.projectedBase e he,
        f (P.upperEndpoint e he y) - f (P.lowerEndpoint e he y) ∂μHE[n] :=
      (integral_sub (T.integrableOn_upperEndpoint i v (hf.continuousOn.mono hPW))
        (T.integrableOn_lowerEndpoint i v (hf.continuousOn.mono hPW))).symm
    _ = _ := (P.integral_coordinate_fderiv_eq_endpoint_integral i hW hPW hf).symm

/-- Gauss–Green on an essentially covered cell (`T.sum_surfaceFlux_eq_integral_laplacian_succ` for cells
touching `X`). -/
theorem sum_surfaceFlux_eq_integral_laplacian_succ
    {v : T.V} (hv : EssentiallyCovered T v) (hfin : (T.neighbors v).Finite)
    {W : Set (Euc (n + 1))} (hW : IsOpen W) (hPW : (T.cell v).carrier ⊆ W)
    {h : Euc (n + 1) → ℝ} (hh : ContDiffOn ℝ 2 h W) :
    (∑ w ∈ T.neighborFinset v hfin, T.surfaceFlux h v w) =
      ∫ x in (T.cell v).carrier, Δ h x ∂volume := by
  have hD (i : Fin (n + 1)) : ContDiffOn ℝ 1
      (fun y => (fderiv ℝ h y) (coordinateAxis i)) W :=
    contDiffOn_directional_fderiv hW hh _
  have hint (i : Fin (n + 1)) : IntegrableOn
      (fun x => (fderiv ℝ (fun y => (fderiv ℝ h y) (coordinateAxis i)) x)
        (coordinateAxis i)) (T.cell v).carrier :=
    ((((hD i).continuousOn_fderiv_of_isOpen hW le_rfl).clm_apply
      continuousOn_const).mono hPW).integrableOn_compact (T.cell v).compact
  calc
    _ = ∑ w ∈ T.neighborFinset v hfin, ∑ i : Fin (n + 1),
        ∫ x in T.facet v w, ((T.pos w - T.pos v) i / ‖T.pos w - T.pos v‖) *
          (fderiv ℝ h x) (coordinateAxis i) ∂μHE[n] := by
      apply Finset.sum_congr rfl
      intro w hw
      exact T.surfaceFlux_eq_sum_coordinate_contact_integral h
        ((T.mem_neighborFinset hfin).mp hw) hW hh (fun x hx => hPW hx.1)
    _ = ∑ i : Fin (n + 1), ∑ w ∈ T.neighborFinset v hfin,
        ∫ x in T.facet v w, ((T.pos w - T.pos v) i / ‖T.pos w - T.pos v‖) *
          (fderiv ℝ h x) (coordinateAxis i) ∂μHE[n] := Finset.sum_comm
    _ = ∑ i : Fin (n + 1), ∫ x in (T.cell v).carrier,
        (fderiv ℝ (fun y => (fderiv ℝ h y) (coordinateAxis i)) x)
          (coordinateAxis i) ∂volume := by
      apply Finset.sum_congr rfl
      intro i _
      exact sum_coordinate_contact_integral_eq_integral_fderiv i hv hfin hW hPW (hD i)
    _ = ∫ x in (T.cell v).carrier, ∑ i : Fin (n + 1),
        (fderiv ℝ (fun y => (fderiv ℝ h y) (coordinateAxis i)) x)
          (coordinateAxis i) ∂volume := (integral_finsetSum _ (fun i _ => hint i)).symm
    _ = _ := by
      apply setIntegral_congr_fun (T.cell v).compact.measurableSet
      intro x hx
      exact (laplacian_eq_sum_coordinate_second hW hh (hPW hx)).symm

end GaussGreen

/-- Gauss–Green on an essentially covered cell, dimension-uniform form: the outward flux of `∇h` through the
contacts of `P_v` with its neighbours equals `∫_{P_v} Δh`. This is `sum_surfaceFlux_eq_integral_laplacian` of
BRG for cells touching the singular set (requests Q12, Q18). -/
theorem sum_surfaceFlux_eq_integral_laplacian (hd : 1 ≤ d) {T : OrthogonalTiling d} {v : T.V}
    (hv : EssentiallyCovered T v) (hfin : (T.neighbors v).Finite) {W : Set (Euc d)}
    (hW : IsOpen W) (hPW : (T.cell v).carrier ⊆ W) {h : Euc d → ℝ} (hh : ContDiffOn ℝ 2 h W) :
    (∑ w ∈ T.neighborFinset v hfin, T.surfaceFlux h v w) =
      ∫ x in (T.cell v).carrier, Δ h x ∂volume := by
  cases d with
  | zero => omega
  | succ n => exact sum_surfaceFlux_eq_integral_laplacian_succ hv hfin hW hPW hh

end ParameterizedWalk.CellGeometry
