import ParameterizedWalk.LInfty.QuadraticBarrier

/-!
# The local bound (Paper Lemma 5.1)

Blueprint W3 Lemma 5.1, (5.6a), (5.6), for a discrete solution `u` with data `f`, killing `b`, where
`|f| ≤ M_f Vol(P_·)` and `b ≤ M_b Vol(P_·)`. The blueprint decomposes `u - φ` in four terms through three auxiliary
discrete solutions; a single comparison with the barrier `φ(v) + M + L R + κ Θ`
(`IsDiscreteSolution.abs_sub_le_add_barrier`) gives the same bound without solving anything.

* `IsDiscreteSolution.abs_sub_le_of_connected`: (5.6a) for connected `L`;
* `IsDiscreteSolution.abs_sub_le_of_component`: (5.6a) for the component of `v` in an arbitrary `A`;
* `IsDiscreteSolution.abs_sub_le_of_starRegion`: (5.6), with `diam(Q_A)`.
-/

open Filter Topology Set MeasureTheory
open scoped ENNReal NNReal

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk CellGeometry

variable {d : ℕ} {T : OrthogonalTiling d} {hfin : GraphLocallyFinite T} {b : T.V → ℝ≥0}
  {A L : Set T.V}

/-- The volumes of the cells of a set of essentially covered cells are summable. -/
lemma summable_volume_cell (hfin : GraphLocallyFinite T) (hd : 1 ≤ d)
    (hbd : Bornology.IsBounded (⋃ v, (T.cell v).carrier)) (hcov : ∀ v ∈ A, EssentiallyCovered T v) :
    Summable fun v : A => (volume (T.cell v).carrier).toReal :=
  (summable_volume_starCell hfin hd hbd hcov).of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg) fun y =>
    volume_cell_toReal_le_starCell hd hbd (hcov y y.2) (hfin y)

/-- **Paper Lemma 5.1, (5.6a)** (blueprint W3), for connected `L`, with `C R = L_C R + κ R² / d` and
`κ = M_f + M_b M_u`. -/
theorem IsDiscreteSolution.abs_sub_le_of_connected (hd : 2 ≤ d)
    (hbd : Bornology.IsBounded (⋃ v, (T.cell v).carrier)) (hz : ZeroPerimeterAtInfinity T)
    (hconn : (inducedGraph T L).Connected) (hcov : ∀ v ∈ L, EssentiallyCovered T v)
    {f u φ : T.V → ℝ} (hu : IsDiscreteSolution T hfin b L f u) {Mf Mb Mu LC R M : ℝ}
    (hMf : 0 ≤ Mf) (hMb : 0 ≤ Mb) (hMu : 0 ≤ Mu) (hLC : 0 ≤ LC) (hM : 0 ≤ M)
    (hf : ∀ v ∈ L, |f v| ≤ Mf * (volume (T.cell v).carrier).toReal)
    (hb : ∀ v ∈ L, (b v : ℝ) ≤ Mb * (volume (T.cell v).carrier).toReal)
    (hφ : ∀ v ∈ L, |φ v| ≤ Mu)
    (hLip : ∀ v ∈ L, ∀ w ∈ T.vertexBoundary L, |φ w - φ v| ≤ LC * ‖T.pos w - T.pos v‖)
    (hR : ∀ v ∈ L, ∀ w ∈ T.closedVertexSet L, ‖T.pos w - T.pos v‖ ≤ R)
    (hbdry : ∀ w ∈ T.vertexBoundary L, |u w - φ w| ≤ M) {v : T.V} (hv : v ∈ L) :
    |u v - φ v| ≤ M + LC * R + (Mf + Mb * Mu) * (R ^ 2 / d) := by
  have hd1 : 1 ≤ d := by omega
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR v hv v (Or.inl hv))
  have hV := summable_volume_cell (A := L) hfin hd1 hbd hcov
  have hsb : Summable fun y : L => (b y : ℝ) :=
    (hV.mul_left Mb).of_nonneg_of_le (fun y => (b y).coe_nonneg) fun y => hb y y.2
  have hsf : Summable fun y : L => |f y| :=
    (hV.mul_left Mf).of_nonneg_of_le (fun y => abs_nonneg _) fun y => hf y y.2
  have hmain := hu.abs_sub_le_add_barrier (x := T.pos v) (R := R) (c := φ v) (M := M + LC * R)
    (κ := Mf + Mb * Mu) hd hbd hz hconn hcov hsb hsf (fun w hw => hR v hv w hw)
    (by positivity) (by positivity) (fun y hy => ?_) (fun w hw => ?_) hv
  · refine hmain.trans ?_
    have h1 : quadraticBarrier T (T.pos v) R v ≤ R ^ 2 / d := quadraticBarrier_le _ _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Mf + Mb * Mu)
    linarith
  · have hc := hφ v hv
    have hby := hb y hy
    have hb0 := (b y).coe_nonneg
    have hVy : (0 : ℝ) ≤ (volume (T.cell y).carrier).toReal := ENNReal.toReal_nonneg
    calc |f y - φ v * b y| ≤ |f y| + |φ v * b y| := abs_sub _ _
      _ = |f y| + |φ v| * b y := by rw [abs_mul, abs_of_nonneg hb0]
      _ ≤ Mf * (volume (T.cell y).carrier).toReal + Mu * (Mb * (volume (T.cell y).carrier).toReal) :=
          add_le_add (hf y hy) (mul_le_mul hc hby hb0 hMu)
      _ = _ := by ring
  · have h1 := hbdry w hw
    have h2 := hLip v hv w hw
    have h3 := hR v hv w (Or.inr hw)
    have h4 := mul_le_mul_of_nonneg_left h3 hLC
    calc |u w - φ v| = |(u w - φ w) + (φ w - φ v)| := by ring_nf
      _ ≤ |u w - φ w| + |φ w - φ v| := abs_add_le _ _
      _ ≤ _ := add_le_add h1 (h2.trans h4)

/-- **Paper Lemma 5.B (comparison)** (blueprint W3): if `r = 0` on `∂L`, `r` is a discrete solution on the connected set `L` with
data `g`, `|g| ≤ κ Vol(P_·)`, then `|r| ≤ κ R² / d` on `L`, for `R` bounding the distances from `x` to `B₁L` (in the blueprint,
`x ∈ L` and `R = diam(Q_L)`). -/
theorem IsDiscreteSolution.abs_le_of_source_le (hd : 2 ≤ d)
    (hbd : Bornology.IsBounded (⋃ v, (T.cell v).carrier)) (hz : ZeroPerimeterAtInfinity T)
    (hconn : (inducedGraph T L).Connected) (hcov : ∀ v ∈ L, EssentiallyCovered T v)
    {g r : T.V → ℝ} (hr : IsDiscreteSolution T hfin b L g r) (hsb : Summable fun v : L => (b v : ℝ))
    {κ R : ℝ} {x : Euc d} (hκ : 0 ≤ κ) (hg : ∀ v ∈ L, |g v| ≤ κ * (volume (T.cell v).carrier).toReal)
    (hR : ∀ v ∈ T.closedVertexSet L, ‖T.pos v - x‖ ≤ R) (h0 : ∀ v ∈ T.vertexBoundary L, r v = 0)
    {v : T.V} (hv : v ∈ L) : |r v| ≤ κ * (R ^ 2 / d) := by
  have hV := summable_volume_cell (A := L) hfin (by omega) hbd hcov
  have hsg : Summable fun y : L => |g y| :=
    (hV.mul_left κ).of_nonneg_of_le (fun y => abs_nonneg _) fun y => hg y y.2
  have h := hr.abs_sub_le_add_barrier (x := x) (R := R) (c := 0) (M := 0) (κ := κ) hd hbd hz hconn hcov hsb hsg hR hκ
    le_rfl (fun y hy => by simpa using hg y hy) (fun y hy => by simp [h0 y hy]) hv
  simp only [sub_zero, zero_add] at h
  exact h.trans (mul_le_mul_of_nonneg_left (quadraticBarrier_le _ _ _) hκ)

/-! ### Components -/

/-- The component of `v` in `A`. -/
def componentOf (T : OrthogonalTiling d) (A : Set T.V) (v : A) : Set T.V :=
  componentSet ((inducedGraph T A).connectedComponentMk v)

lemma mem_componentOf (v : A) : (v : T.V) ∈ componentOf T A v := ⟨v, rfl, rfl⟩

lemma componentOf_subset (v : A) : componentOf T A v ⊆ A := by
  rintro _ ⟨a, -, rfl⟩
  exact a.2

/-- A vertex of `A` adjacent to a vertex of a component is in the component. -/
lemma mem_componentOf_of_adj (v : A) {a w : T.V} (ha : a ∈ componentOf T A v) (hw : w ∈ A) (haw : T.adj a w) :
    w ∈ componentOf T A v := by
  obtain ⟨a', ha', rfl⟩ := ha
  refine ⟨⟨w, hw⟩, ?_, rfl⟩
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at ha' ⊢
  rw [← ha']
  exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable (T.adj_symm haw))

lemma vertexBoundary_componentOf_subset (v : A) :
    T.vertexBoundary (componentOf T A v) ⊆ T.vertexBoundary A := by
  rintro w ⟨hw, a, ha, haw⟩
  exact ⟨fun hwA => hw (mem_componentOf_of_adj v ha hwA haw), a, componentOf_subset v ha, haw⟩

lemma closedVertexSet_componentOf_subset (v : A) :
    T.closedVertexSet (componentOf T A v) ⊆ T.closedVertexSet A :=
  closedVertexSet_mono (componentOf_subset v)

/-- The subgraph induced by a component is connected. -/
theorem connected_inducedGraph_componentOf (v : A) : (inducedGraph T (componentOf T A v)).Connected := by
  have hne : Nonempty (componentOf T A v) := ⟨⟨v, mem_componentOf v⟩⟩
  have key : ∀ a : A, Relation.ReflTransGen (inducedGraph T A).Adj v a →
      ∃ hmem : (a : T.V) ∈ componentOf T A v,
        (inducedGraph T (componentOf T A v)).Reachable ⟨v, mem_componentOf v⟩ ⟨a, hmem⟩ := by
    intro a h
    induction h with
    | refl => exact ⟨mem_componentOf v, SimpleGraph.Reachable.refl _⟩
    | @tail p q _ hpq ih =>
      obtain ⟨hp, hr⟩ := ih
      have hq := mem_componentOf_of_adj v hp q.2 hpq
      exact ⟨hq, hr.trans (SimpleGraph.Adj.reachable hpq)⟩
  have key' : ∀ x : componentOf T A v,
      (inducedGraph T (componentOf T A v)).Reachable ⟨v, mem_componentOf v⟩ x := by
    rintro ⟨_, a, ha, rfl⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at ha
    have hr : (inducedGraph T A).Reachable v a := (SimpleGraph.ConnectedComponent.exact ha).symm
    exact (key a (SimpleGraph.reachable_iff_reflTransGen _ _ |>.1 hr)).2
  exact (SimpleGraph.connected_iff _).2 ⟨fun x y => (key' x).symm.trans (key' y), hne⟩

/-- **Paper Lemma 5.1, (5.6a)** (blueprint W3), for the component `L` of `v` in `A`, with the boundary bound on `∂A`
(`∂L ⊆ ∂A`), and `R` bounding the distances from `v` to `B₁L`. -/
theorem IsDiscreteSolution.abs_sub_le_of_component (hd : 2 ≤ d)
    (hbd : Bornology.IsBounded (⋃ v, (T.cell v).carrier)) (hz : ZeroPerimeterAtInfinity T)
    (hcov : ∀ v ∈ A, EssentiallyCovered T v)
    {f u φ : T.V → ℝ} (hu : IsDiscreteSolution T hfin b A f u) {Mf Mb Mu LC R M : ℝ}
    (hMf : 0 ≤ Mf) (hMb : 0 ≤ Mb) (hMu : 0 ≤ Mu) (hLC : 0 ≤ LC) (hM : 0 ≤ M)
    (hf : ∀ v ∈ A, |f v| ≤ Mf * (volume (T.cell v).carrier).toReal)
    (hb : ∀ v ∈ A, (b v : ℝ) ≤ Mb * (volume (T.cell v).carrier).toReal)
    (hφ : ∀ v ∈ A, |φ v| ≤ Mu)
    (hLip : ∀ v ∈ A, ∀ w ∈ T.vertexBoundary A, |φ w - φ v| ≤ LC * ‖T.pos w - T.pos v‖)
    (hbdry : ∀ w ∈ T.vertexBoundary A, |u w - φ w| ≤ M) (v : A)
    (hR : ∀ y ∈ componentOf T A v, ∀ w ∈ T.closedVertexSet (componentOf T A v),
      ‖T.pos w - T.pos y‖ ≤ R) :
    |u v - φ v| ≤ M + LC * R + (Mf + Mb * Mu) * (R ^ 2 / d) := by
  have hL := componentOf_subset (T := T) v
  exact (hu.mono hL).abs_sub_le_of_connected hd hbd hz (connected_inducedGraph_componentOf v)
    (fun y hy => hcov y (hL hy)) hMf hMb hMu hLC hM (fun y hy => hf y (hL hy)) (fun y hy => hb y (hL hy))
    (fun y hy => hφ y (hL hy))
    (fun y hy w hw => hLip y (hL hy) w (vertexBoundary_componentOf_subset v hw)) hR
    (fun w hw => hbdry w (vertexBoundary_componentOf_subset v hw)) (mem_componentOf v)

/-- **Paper Lemma 5.1, (5.6)** (blueprint W3): `sup_A |u - φ| ≤ sup_{∂A} |u - φ| + L R + κ R² / d`, for `R` a bound of
the distances within `B₁A`, for instance `R = diam(Q_A)` (`dist_pos_le_ediam_starRegion`). -/
theorem IsDiscreteSolution.abs_sub_le_of_starRegion (hd : 2 ≤ d)
    (hbd : Bornology.IsBounded (⋃ v, (T.cell v).carrier)) (hz : ZeroPerimeterAtInfinity T)
    (hcov : ∀ v ∈ A, EssentiallyCovered T v)
    {f u φ : T.V → ℝ} (hu : IsDiscreteSolution T hfin b A f u) {Mf Mb Mu LC R M : ℝ}
    (hMf : 0 ≤ Mf) (hMb : 0 ≤ Mb) (hMu : 0 ≤ Mu) (hLC : 0 ≤ LC) (hM : 0 ≤ M)
    (hf : ∀ v ∈ A, |f v| ≤ Mf * (volume (T.cell v).carrier).toReal)
    (hb : ∀ v ∈ A, (b v : ℝ) ≤ Mb * (volume (T.cell v).carrier).toReal)
    (hφ : ∀ v ∈ A, |φ v| ≤ Mu)
    (hLip : ∀ v ∈ A, ∀ w ∈ T.vertexBoundary A, |φ w - φ v| ≤ LC * ‖T.pos w - T.pos v‖)
    (hbdry : ∀ w ∈ T.vertexBoundary A, |u w - φ w| ≤ M)
    (hR : ∀ y ∈ A, ∀ w ∈ T.closedVertexSet A, ‖T.pos w - T.pos y‖ ≤ R) {v : T.V} (hv : v ∈ A) :
    |u v - φ v| ≤ M + LC * R + (Mf + Mb * Mu) * (R ^ 2 / d) :=
  hu.abs_sub_le_of_component hd hbd hz hcov hMf hMb hMu hLC hM hf hb hφ hLip hbdry ⟨v, hv⟩ fun y hy w hw =>
    hR y (componentOf_subset _ hy) w (closedVertexSet_componentOf_subset _ hw)

lemma pos_mem_starRegion_of_mem_closedVertexSet {w : T.V} (hw : w ∈ T.closedVertexSet A) :
    T.pos w ∈ starRegion T A := by
  rcases hw with hw | ⟨-, a, ha, haw⟩
  · exact Set.mem_iUnion₂.mpr ⟨w, hw, Or.inl (interior_subset (T.pos_mem_interior w))⟩
  · exact Set.mem_iUnion₂.mpr ⟨a, ha, Or.inr (Set.mem_iUnion₂.mpr
      ⟨w, haw, Or.inr (T.toTilingData.pos_mem_cellPyramid w a)⟩)⟩

/-- The distances within `B₁A` are at most `diam(Q_A)`. -/
lemma norm_pos_sub_le_toReal_ediam (hA : Metric.ediam (starRegion T A) ≠ ⊤) {y w : T.V}
    (hy : y ∈ T.closedVertexSet A) (hw : w ∈ T.closedVertexSet A) :
    ‖T.pos w - T.pos y‖ ≤ (Metric.ediam (starRegion T A)).toReal := by
  rw [← dist_eq_norm]
  exact Metric.dist_le_diam_of_mem' hA (pos_mem_starRegion_of_mem_closedVertexSet hw)
    (pos_mem_starRegion_of_mem_closedVertexSet hy)

end ParameterizedWalk
