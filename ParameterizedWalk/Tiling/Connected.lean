import ParameterizedWalk.Tiling.Contact
import ParameterizedWalk.Prototype.Walk

/-!
# Connectedness of the tiling graphs

Blueprint W2 §3.1 Prop 3.1 and Remark 3.1.A, W1 Remark 1.4.A:

* `cellsMeetingGraph T U` is the graph `(V[U], E[U])`; `connected_cellsMeetingGraph` is Prop 3.1;
* `closedCellsGraph T U` is the graph `(\overline{V[U]}, \overline{E[U]})`; `connected_closedCellsGraph`;
* `connected_refGraph`: the reference graph of Setup 1.4(b) is connected (the proof obligation of ruling W15).
-/

open Set MeasureTheory
open scoped Topology RealInnerProductSpace

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ} (T : OrthogonalTiling d)

/-- The tiling graph `(V, E)` as a `SimpleGraph`. -/
def tilingGraph : SimpleGraph T.V where
  Adj := T.adj
  symm := ⟨fun _ _ h => T.toTilingData.adj_symm h⟩
  loopless := ⟨fun v => T.toTilingData.adj_irrefl v⟩

@[simp] theorem tilingGraph_adj {v w : T.V} : (tilingGraph T).Adj v w ↔ T.adj v w := Iff.rfl

/-- `(V[U], E[U])` (paper (1.6), (1.7)), the subgraph induced on `V[U]`. -/
abbrev cellsMeetingGraph (U : Set (Euc d)) : SimpleGraph (cellsMeeting T U) :=
  (tilingGraph T).induce (cellsMeeting T U)

/-- `(\overline{V[U]}, \overline{E[U]})` (paper (1.6), (1.7)): edges with an endpoint in `V[U]`; edges between
two vertices of `∂V[U]` are absent. -/
def closedCellsGraph (U : Set (Euc d)) : SimpleGraph (closedCellsMeeting T U) where
  Adj v w := T.adj v w ∧ ((v : T.V) ∈ cellsMeeting T U ∨ (w : T.V) ∈ cellsMeeting T U)
  symm := ⟨fun _ _ h => ⟨T.toTilingData.adj_symm h.1, h.2.symm⟩⟩
  loopless := ⟨fun v h => T.toTilingData.adj_irrefl v h.1⟩

/-- Reachability inside the subgraph induced on `A`, as a predicate on vertices of `T`. -/
def ReachIn (A : Set T.V) (v w : T.V) : Prop :=
  ∃ (hv : v ∈ A) (hw : w ∈ A), ((tilingGraph T).induce A).Reachable ⟨v, hv⟩ ⟨w, hw⟩

theorem ReachIn.refl {A : Set T.V} {v : T.V} (hv : v ∈ A) : ReachIn T A v v :=
  ⟨hv, hv, SimpleGraph.Reachable.refl _⟩

variable {T}

theorem ReachIn.symm {A : Set T.V} {v w : T.V} (h : ReachIn T A v w) : ReachIn T A w v := by
  obtain ⟨hv, hw, hr⟩ := h
  exact ⟨hw, hv, hr.symm⟩

theorem ReachIn.trans {A : Set T.V} {u v w : T.V} (h₁ : ReachIn T A u v) (h₂ : ReachIn T A v w) :
    ReachIn T A u w := by
  obtain ⟨hu, hv, hr₁⟩ := h₁
  obtain ⟨_, hw, hr₂⟩ := h₂
  exact ⟨hu, hw, hr₁.trans hr₂⟩

theorem ReachIn.step {A : Set T.V} {v w : T.V} (hv : v ∈ A) (hw : w ∈ A) (h : T.adj v w) :
    ReachIn T A v w :=
  ⟨hv, hw, SimpleGraph.Adj.reachable (by simpa using h)⟩

theorem ReachIn.mono {A A' : Set T.V} (hA : A ⊆ A') {v w : T.V} (h : ReachIn T A v w) :
    ReachIn T A' v w := by
  obtain ⟨hv, hw, hr⟩ := h
  refine ⟨hA hv, hA hw, ?_⟩
  let f : (tilingGraph T).induce A →g (tilingGraph T).induce A' :=
    { toFun := fun a => ⟨a.1, hA a.2⟩
      map_rel' := fun h => h }
  exact hr.map f

variable (T)

/-- The core of Step 1 of blueprint W2 Prop 3.1: a compact preconnected set `L` missing `X ∪ R` and covered by
the cells, all of whose cells lie in `A`, has all its cells in one component of the graph induced on `A`. -/
theorem reachIn_of_preconnected (hd : 1 ≤ d) {A : Set T.V} {L : Set (Euc d)} (hLc : IsCompact L)
    (hLp : IsPreconnected L) (hLX : Disjoint L (singularSet T)) (hLR : Disjoint L (ridgeSet T))
    (hLcov : L ⊆ ⋃ v, (T.cell v).carrier) (hLA : cellsMeeting T L ⊆ A) {v w : T.V}
    (hv : v ∈ cellsMeeting T L) (hw : w ∈ cellsMeeting T L) : ReachIn T A v w := by
  classical
  by_contra hvw
  have hS : (cellsMeeting T L).Finite := finite_cellsMeeting_of_isCompact T hLc hLX
  let S₁ : Set T.V := cellsMeeting T L ∩ {a | ReachIn T A v a}
  let S₂ : Set T.V := cellsMeeting T L ∩ {a | ¬ ReachIn T A v a}
  let C₁ : Set (Euc d) := ⋃ a ∈ S₁, (T.cell a).carrier
  let C₂ : Set (Euc d) := ⋃ a ∈ S₂, (T.cell a).carrier
  have hC₁ : IsClosed C₁ :=
    (hS.subset inter_subset_left).isClosed_biUnion fun a _ => (T.cell a).compact.isClosed
  have hC₂ : IsClosed C₂ :=
    (hS.subset inter_subset_left).isClosed_biUnion fun a _ => (T.cell a).compact.isClosed
  have hcover : L ⊆ C₁ ∪ C₂ := by
    intro y hy
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hLcov hy)
    by_cases hra : ReachIn T A v a
    · exact Or.inl (mem_iUnion₂.mpr ⟨a, ⟨⟨y, ha, hy⟩, hra⟩, ha⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨a, ⟨⟨y, ha, hy⟩, hra⟩, ha⟩)
  have hne₁ : (L ∩ C₁).Nonempty := by
    obtain ⟨y, hyv, hyL⟩ := hv
    exact ⟨y, hyL, mem_iUnion₂.mpr ⟨v, ⟨⟨y, hyv, hyL⟩, ReachIn.refl T (hLA ⟨y, hyv, hyL⟩)⟩, hyv⟩⟩
  have hne₂ : (L ∩ C₂).Nonempty := by
    obtain ⟨y, hyw, hyL⟩ := hw
    exact ⟨y, hyL, mem_iUnion₂.mpr ⟨w, ⟨⟨y, hyw, hyL⟩, hvw⟩, hyw⟩⟩
  obtain ⟨y, hyL, hy₁, hy₂⟩ := isPreconnected_closed_iff.mp hLp _ _ hC₁ hC₂ hcover hne₁ hne₂
  obtain ⟨a, ⟨haL, hra⟩, hya⟩ := mem_iUnion₂.mp hy₁
  obtain ⟨b, ⟨hbL, hrb⟩, hyb⟩ := mem_iUnion₂.mp hy₂
  have hab : a ≠ b := by
    rintro rfl
    exact hrb hra
  have hadj : T.adj a b :=
    adj_of_mem_of_notMem_ridgeSet T hd hab hya hyb (Set.disjoint_left.mp hLR hyL)
  exact hrb (hra.trans (ReachIn.step (hLA haL) (hLA hbL) hadj))

/-- Blueprint W2 Prop 3.1, Step 1: for an open convex `B` whose complement of `X` is covered by the cells,
`(V[B], E[B])` is connected. -/
theorem reachIn_of_convex (hd : 2 ≤ d) (hZ : ZeroPerimeterAtInfinity T) {B : Set (Euc d)}
    (hBo : IsOpen B) (hBc : Convex ℝ B) (hcov : B \ singularSet T ⊆ ⋃ v, (T.cell v).carrier)
    {v w : T.V} (hv : v ∈ cellsMeeting T B) (hw : w ∈ cellsMeeting T B) :
    ReachIn T (cellsMeeting T B) v w := by
  by_cases hvw : v = w
  · subst hvw
    exact ReachIn.refl T hv
  obtain ⟨v₀, hv₀i, hv₀B⟩ := exists_mem_interior_inter T hBo hv
  obtain ⟨w₀, hw₀i, hw₀B⟩ := exists_mem_interior_inter T hBo hw
  have hne : w₀ - v₀ ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    subst h
    exact Set.disjoint_left.mp (T.interiors_pairwise_disjoint hvw) hv₀i hw₀i
  obtain ⟨ρ₁, hρ₁, hb₁⟩ := Metric.isOpen_iff.mp (isOpen_interior.inter hBo) v₀ ⟨hv₀i, hv₀B⟩
  obtain ⟨ρ₂, hρ₂, hb₂⟩ := Metric.isOpen_iff.mp (isOpen_interior.inter hBo) w₀ ⟨hw₀i, hw₀B⟩
  obtain ⟨h, -, hnorm, hgen⟩ := exists_generic_line hd
    (hausdorffMeasure_singularSet_union_ridgeSet_eq_zero T hd hZ) v₀ hne (lt_min hρ₁ hρ₂)
  have hmem₁ : v₀ + h ∈ interior (T.cell v).carrier ∩ B := hb₁ (by
    simpa [dist_eq_norm] using hnorm.trans_le (min_le_left _ _))
  have hmem₂ : w₀ + h ∈ interior (T.cell w).carrier ∩ B := hb₂ (by
    simpa [dist_eq_norm] using hnorm.trans_le (min_le_right _ _))
  let ℓ : ℝ → Euc d := fun t => v₀ + h + t • (w₀ - v₀)
  have hℓc : Continuous ℓ := by fun_prop
  let L : Set (Euc d) := ℓ '' Icc 0 1
  have hLB : L ⊆ B := by
    rintro _ ⟨t, ht, rfl⟩
    have := hBc.add_smul_sub_mem hmem₁.2 hmem₂.2 ht
    have heq : w₀ + h - (v₀ + h) = w₀ - v₀ := by abel
    rwa [heq] at this
  have hLX : Disjoint L (singularSet T) := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, -, rfl⟩ hX
    exact hgen t (Or.inl hX)
  have hLR : Disjoint L (ridgeSet T) := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, -, rfl⟩ hR
    exact hgen t (Or.inr hR)
  refine reachIn_of_preconnected T (by omega) (isCompact_Icc.image hℓc)
    (isPreconnected_Icc.image _ hℓc.continuousOn) hLX hLR
    (fun y hy => hcov ⟨hLB hy, Set.disjoint_left.mp hLX hy⟩) (cellsMeeting_mono T hLB) ?_ ?_
  · exact ⟨v₀ + h, interior_subset hmem₁.1, ⟨0, by simp, by simp [ℓ]⟩⟩
  · refine ⟨w₀ + h, interior_subset hmem₂.1, ⟨1, by simp, ?_⟩⟩
    simp only [ℓ, one_smul]
    abel

/-- Blueprint W2 Prop 3.1 (with Remark 3.1.A for the hypotheses): if `U` is non-empty, open and connected and `T`
covers `U` with zero perimeter at `∞`, the graph `(V[U], E[U])` is connected, in reachability form. -/
theorem reachIn_cellsMeeting (hd : 2 ≤ d) (hZ : ZeroPerimeterAtInfinity T) {U : Set (Euc d)}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (hcov : U \ singularSet T ⊆ ⋃ v, (T.cell v).carrier)
    {v w : T.V} (hv : v ∈ cellsMeeting T U) (hw : w ∈ cellsMeeting T U) :
    ReachIn T (cellsMeeting T U) v w := by
  classical
  have hsubcov : ∀ {O : Set (Euc d)}, O ⊆ U → O \ singularSet T ⊆ ⋃ a, (T.cell a).carrier :=
    fun hO => (Set.sdiff_subset_sdiff_left hO).trans hcov
  -- every ball in `U` has all its cells in one component of `(V[U], E[U])`
  have hball : ∀ x : Euc d, ∀ ε : ℝ, Metric.ball x ε ⊆ U → ∀ a ∈ cellsMeeting T (Metric.ball x ε),
      ∀ b ∈ cellsMeeting T (Metric.ball x ε), ReachIn T (cellsMeeting T U) a b := fun x ε hx a ha b hb =>
    (reachIn_of_convex T hd hZ Metric.isOpen_ball (convex_ball x ε) (hsubcov hx) ha hb).mono
      (cellsMeeting_mono T hx)
  let Q₁ : T.V → Prop := fun a => ReachIn T (cellsMeeting T U) v a
  let good : (T.V → Prop) → Set (Euc d) := fun Q =>
    {x | ∃ ε > (0 : ℝ), Metric.ball x ε ⊆ U ∧ ∀ a ∈ cellsMeeting T (Metric.ball x ε), Q a}
  have hopen : ∀ Q, IsOpen (good Q) := by
    intro Q
    rw [Metric.isOpen_iff]
    rintro x ⟨ε, hε, hxU, hQ⟩
    refine ⟨ε, hε, fun y hy => ?_⟩
    have hy' : 0 < ε - dist y x := sub_pos.mpr hy
    have hsub : Metric.ball y (ε - dist y x) ⊆ Metric.ball x ε := by
      intro z hz
      rw [Metric.mem_ball] at hz hy ⊢
      linarith [dist_triangle z y x]
    exact ⟨ε - dist y x, hy', hsub.trans hxU, fun a ha => hQ a (cellsMeeting_mono T hsub ha)⟩
  have hcover : U ⊆ good Q₁ ∪ good (fun a => ¬ Q₁ a) := by
    intro x hx
    obtain ⟨ε, hε, hxU⟩ := Metric.isOpen_iff.mp hUo x hx
    by_cases hex : ∃ a ∈ cellsMeeting T (Metric.ball x ε), Q₁ a
    · obtain ⟨a, ha, hQa⟩ := hex
      exact Or.inl ⟨ε, hε, hxU, fun b hb => ReachIn.trans hQa (hball x ε hxU a ha b hb)⟩
    · push Not at hex
      exact Or.inr ⟨ε, hε, hxU, hex⟩
  have hdisj : ∀ x, x ∈ good Q₁ → x ∈ good (fun a => ¬ Q₁ a) → False := by
    rintro x ⟨ε₁, hε₁, hU₁, hQ₁⟩ ⟨ε₂, hε₂, -, hQ₂⟩
    have hmin : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
    obtain ⟨a, ha⟩ := cellsMeeting_nonempty T hd hZ (O := Metric.ball x (min ε₁ ε₂)) Metric.isOpen_ball
      ⟨x, Metric.mem_ball_self hmin⟩
      (hsubcov ((Metric.ball_subset_ball (min_le_left _ _)).trans hU₁))
    exact hQ₂ a (cellsMeeting_mono T (Metric.ball_subset_ball (min_le_right _ _)) ha)
      (hQ₁ a (cellsMeeting_mono T (Metric.ball_subset_ball (min_le_left _ _)) ha))
  -- the point of a cell of `V[U]` in `U` is good for `Q₁` or for its negation, as dictated by the cell
  have hv₁ : ∀ a ∈ cellsMeeting T U, Q₁ a → ∃ x ∈ U, x ∈ good Q₁ := by
    rintro a ⟨x, hxa, hxU⟩ hQ
    refine ⟨x, hxU, ?_⟩
    rcases hcover hxU with h | ⟨ε, hε, -, hneg⟩
    · exact h
    · exact absurd hQ (hneg a ⟨x, hxa, Metric.mem_ball_self hε⟩)
  obtain ⟨x₁, hx₁U, hx₁⟩ := hv₁ v hv (ReachIn.refl T hv)
  by_contra hnot
  obtain ⟨y, hyw, hyU⟩ := hw
  have hy₂ : y ∈ good (fun a => ¬ Q₁ a) := by
    rcases hcover hyU with ⟨ε, hε, -, hpos⟩ | h
    · exact absurd (hpos w ⟨y, hyw, Metric.mem_ball_self hε⟩) hnot
    · exact h
  obtain ⟨z, -, hz₁, hz₂⟩ := hUc _ _ (hopen _) (hopen _) hcover ⟨x₁, hx₁U, hx₁⟩ ⟨y, hyU, hy₂⟩
  exact hdisj z hz₁ hz₂

/-- Blueprint W2 Prop 3.1 and Remark 3.1.A: `(V[U], E[U])` is connected, for `U` non-empty, open and connected,
covered by `T` with zero perimeter at `∞`. -/
theorem connected_cellsMeetingGraph (hd : 2 ≤ d) {U : Set (Euc d)} (hZ : CoversWithZeroPerimeter T U)
    (hUo : IsOpen U) (hUc : IsConnected U) : (cellsMeetingGraph T U).Connected := by
  obtain ⟨a, ha⟩ := cellsMeeting_nonempty T hd hZ.2 hUo hUc.nonempty hZ.1
  have : Nonempty (cellsMeeting T U) := ⟨⟨a, ha⟩⟩
  refine ⟨fun v w => ?_⟩
  obtain ⟨_, _, hr⟩ := reachIn_cellsMeeting T hd hZ.2 hUo hUc.isPreconnected hZ.1 v.2 w.2
  exact hr

/-- Blueprint W1 Remark 1.4.A: `(\overline{V[U]}, \overline{E[U]})` is connected: `(V[U], E[U])` is connected
(Prop 3.1), and each vertex of `∂V[U]` is joined to `V[U]`. -/
theorem connected_closedCellsGraph (hd : 2 ≤ d) {U : Set (Euc d)} (hZ : CoversWithZeroPerimeter T U)
    (hUo : IsOpen U) (hUc : IsConnected U) : (closedCellsGraph T U).Connected := by
  have hconn := connected_cellsMeetingGraph T hd hZ hUo hUc
  obtain ⟨⟨a, ha⟩⟩ := hconn.nonempty
  let f : cellsMeetingGraph T U →g closedCellsGraph T U :=
    { toFun := fun x => ⟨x.1, subset_closedCellsMeeting T U x.2⟩
      map_rel' := fun {x y} h => ⟨h, Or.inl x.2⟩ }
  have hto : ∀ x : closedCellsMeeting T U,
      ∃ y : cellsMeeting T U, (closedCellsGraph T U).Reachable x (f y) := by
    rintro ⟨x, hx | ⟨hx, b, hb, hbx⟩⟩
    · exact ⟨⟨x, hx⟩, SimpleGraph.Reachable.refl _⟩
    · refine ⟨⟨b, hb⟩, SimpleGraph.Adj.reachable ?_⟩
      exact ⟨T.toTilingData.adj_symm hbx, Or.inr hb⟩
  have : Nonempty (closedCellsMeeting T U) := ⟨⟨a, subset_closedCellsMeeting T U ha⟩⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨x', hx'⟩ := hto x
  obtain ⟨y', hy'⟩ := hto y
  exact hx'.trans (((hconn.preconnected x' y').map f).trans hy'.symm)

/-- The conductance graph `refGraph` has the same edges as `closedCellsGraph`. -/
theorem refGraph_toSimpleGraph (hfin : GraphLocallyFinite T) (U : Set (Euc d)) :
    (refGraph T hfin U).toSimpleGraph = closedCellsGraph T U := by
  classical
  ext v w
  change 0 < (refGraph T hfin U).c v w ↔ T.adj v w ∧ _
  simp only [refGraph]
  split_ifs with h
  · simp only [T.conductanceReal_pos_iff, h, and_true]
  · simp only [lt_self_iff_false, h, and_false]

/-- Ruling W15 (blueprint W1 Setup 1.4(b), Remark 1.4.A): the minimal reference graph is connected. -/
theorem connected_refGraph (hd : 2 ≤ d) (hfin : GraphLocallyFinite T) {U : Set (Euc d)}
    (hZ : CoversWithZeroPerimeter T U) (hUo : IsOpen U) (hUc : IsConnected U) :
    (refGraph T hfin U).toSimpleGraph.Connected := by
  rw [refGraph_toSimpleGraph]
  exact connected_closedCellsGraph T hd hZ hUo hUc

end ParameterizedWalk
