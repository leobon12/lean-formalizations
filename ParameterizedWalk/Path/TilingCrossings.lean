import ParameterizedWalk.Path.BallCondition
import ParameterizedWalk.Tiling.SingularSet
import ParameterizedWalk.Walk.ReferenceGraph
import Mathlib.Topology.Separation.Profinite

/-!
# Finite crossings for the reference graph of a tiling with totally disconnected singular set (PW-WP4B)

Blueprint W2 Lemma 3.13 and the crossing step of the proof of W2 Proposition 3.14 (subgraph form of round 2).

* `exists_isOpen_frontier_disjoint` (**W2 Lemma 3.13**): a closed totally disconnected set `X ⊆ ℝ^d` (more
  generally, of a proper metric space) has arbitrarily small open neighbourhoods `O` of every point with
  `∂O ∩ X = ∅`. For `x ∈ X`, a clopen neighbourhood `W` of `x` in the compact totally disconnected set
  `K = X ∩ B̄(x, ε/2)` is thickened by less than its distance to `K \ W`.
* `crossingSet_refGraph_finite`: for such `O`, only finitely many vertices of the reference graph lie in `O` and
  have a neighbour outside `O`: the two touching cells form a connected set meeting `O` and its complement, hence
  `∂O`, which is a compact set disjoint from the singular set and so meets finitely many cells (W2 Lemma 3.A(a));
  local finiteness adds the neighbours.
* `hasFiniteCrossings_refGraph`: the finite-crossing hypothesis of `Path/BallCondition.lean`, for every
  reference graph of a tiling with totally disconnected singular set.
-/

open MeasureTheory Filter Topology Set Metric
open scoped NNReal ENNReal

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk

/-! ## Separation of totally disconnected closed sets (W2 Lemma 3.13) -/

/-- A preconnected set meeting an open set and its complement meets its frontier. -/
theorem inter_frontier_nonempty_of_isPreconnected {E : Type*} [TopologicalSpace E] {s O : Set E}
    (hs : IsPreconnected s) (hO : IsOpen O) (hin : (s ∩ O).Nonempty) (hout : (s \ O).Nonempty) :
    (s ∩ frontier O).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hsub : s ⊆ O ∪ (closure O)ᶜ := by
    intro y hy
    by_contra hy'
    simp only [mem_union, not_or, mem_compl_iff, not_not] at hy'
    have : y ∈ s ∩ frontier O := ⟨hy, hy'.2, by rw [hO.interior_eq]; exact hy'.1⟩
    rw [hne] at this
    exact this
  obtain ⟨y, hys, hyO⟩ := hout
  have hy2 : (s ∩ (closure O)ᶜ).Nonempty := by
    refine ⟨y, hys, ?_⟩
    rcases hsub hys with h | h
    · exact absurd h hyO
    · exact h
  obtain ⟨z, -, hzO, hzc⟩ := hs O (closure O)ᶜ hO isClosed_closure.isOpen_compl hsub hin hy2
  exact hzc (subset_closure hzO)

/-- **W2 Lemma 3.13**: a closed totally disconnected set has, around every point, arbitrarily small open
neighbourhoods whose frontier avoids it. -/
theorem exists_isOpen_frontier_disjoint {E : Type*} [MetricSpace E] [ProperSpace E] {X : Set E}
    (hXc : IsClosed X) (hXt : IsTotallyDisconnected X) (p : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ O : Set E, IsOpen O ∧ p ∈ O ∧ O ⊆ ball p ε ∧ Disjoint (frontier O) X := by
  by_cases hp : p ∈ X
  · set K : Set E := X ∩ closedBall p (ε / 2) with hK
    have hKc : IsCompact K := (isCompact_closedBall p (ε / 2)).inter_left hXc
    have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
    have : TotallyDisconnectedSpace K :=
      totallyDisconnectedSpace_subtype_iff.2 fun t ht htp => hXt t (ht.trans inter_subset_left) htp
    have hpK : p ∈ K := ⟨hp, mem_closedBall_self (by positivity)⟩
    have hnhds : (Subtype.val ⁻¹' ball p (ε / 4) : Set K) ∈ 𝓝 (⟨p, hpK⟩ : K) :=
      (isOpen_ball.preimage continuous_subtype_val).mem_nhds (mem_ball_self (by positivity))
    obtain ⟨W', ⟨hpW', hW'c⟩, hW'sub⟩ := (nhds_basis_clopen (⟨p, hpK⟩ : K)).mem_iff.1 hnhds
    set W : Set E := Subtype.val '' W' with hW
    set W₂ : Set E := Subtype.val '' W'ᶜ with hW₂
    have hWc : IsCompact W := hW'c.isClosed.isCompact.image continuous_subtype_val
    have hW₂c : IsCompact W₂ := hW'c.compl.isClosed.isCompact.image continuous_subtype_val
    have hdisj : Disjoint W W₂ := by
      rw [Set.disjoint_left]
      rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
      exact hb (Subtype.val_injective hab ▸ ha)
    obtain ⟨δ, hδ, hδdisj⟩ := hdisj.exists_thickenings hWc hW₂c.isClosed
    set η : ℝ := min (δ / 2) (ε / 8) with hη
    have hη0 : 0 < η := lt_min (half_pos hδ) (by positivity)
    have hWball : W ⊆ ball p (ε / 4) := by
      rintro _ ⟨a, ha, rfl⟩
      exact hW'sub ha
    refine ⟨thickening η W, isOpen_thickening,
      self_subset_thickening hη0 W ⟨⟨p, hpK⟩, hpW', rfl⟩, ?_, ?_⟩
    · intro y hy
      obtain ⟨a, haW, hya⟩ := mem_thickening_iff.1 hy
      have ha := mem_ball.1 (hWball haW)
      rw [mem_ball]
      linarith [dist_triangle y a p, min_le_right (δ / 2) (ε / 8)]
    · rw [Set.disjoint_left]
      intro y hyF hyX
      have hyeq : infEDist y W = ENNReal.ofReal η := frontier_thickening_subset W hyF
      have hycl : y ∈ cthickening η W :=
        closure_thickening_subset_cthickening η W (frontier_subset_closure hyF)
      have hηlt : η < ε / 4 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      obtain ⟨a, haW, hya⟩ := mem_iUnion₂.1
        (cthickening_subset_iUnion_closedBall_of_lt W (by positivity) hηlt hycl)
      have hyK : y ∈ K := by
        refine ⟨hyX, mem_closedBall.2 ?_⟩
        linarith [dist_triangle y a p, mem_closedBall.1 hya, mem_ball.1 (hWball haW)]
      have hyW : y ∉ W := by
        intro hyW
        rw [infEDist_zero_of_mem hyW] at hyeq
        exact (ENNReal.ofReal_pos.2 hη0).ne hyeq
      have hyW₂ : y ∈ W₂ := ⟨⟨y, hyK⟩, fun h => hyW ⟨⟨y, hyK⟩, h, rfl⟩, rfl⟩
      have hyt₂ : y ∈ thickening δ W₂ := self_subset_thickening hδ W₂ hyW₂
      have hyt : y ∈ thickening δ W := by
        rw [mem_thickening_iff_infEDist_lt, hyeq]
        exact (ENNReal.ofReal_lt_ofReal_iff hδ).2 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ))
      exact Set.disjoint_left.1 hδdisj hyt hyt₂
  · obtain ⟨r, hr, hrX⟩ := Metric.isOpen_iff.1 hXc.isOpen_compl p hp
    set ρ : ℝ := min (r / 2) (ε / 2) with hρ
    have hρ0 : 0 < ρ := lt_min (half_pos hr) (half_pos hε)
    refine ⟨ball p ρ, isOpen_ball, mem_ball_self hρ0,
      ball_subset_ball (le_of_lt (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε))), ?_⟩
    rw [Set.disjoint_left]
    intro y hyF hyX
    have hy : y ∈ closedBall p ρ := closure_ball_subset_closedBall (frontier_subset_closure hyF)
    have : y ∈ ball p r := mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hy)
      (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)))
    exact hrX this hyX

/-! ## Finite crossings for reference graphs -/

variable {d : ℕ} (T : OrthogonalTiling d)

/-- The cells of adjacent vertices intersect. -/
theorem cell_inter_nonempty_of_adj {v w : T.V} (h : T.adj v w) :
    ((T.cell v).carrier ∩ (T.cell w).carrier).Nonempty :=
  h.2.1

/-- The union of the cells of two adjacent vertices is connected. -/
theorem isPreconnected_cell_union_of_adj {v w : T.V} (h : T.adj v w) :
    IsPreconnected ((T.cell v).carrier ∪ (T.cell w).carrier) :=
  (T.cell v).convex.isPreconnected.union' (cell_inter_nonempty_of_adj T h)
    (T.cell w).convex.isPreconnected

/-- **The crossing step of W2 Proposition 3.14**: if an edge of the tiling graph joins a vertex with marked point
in an open set `O` to one with marked point outside `O`, one of the two cells meets `∂O`. -/
theorem cellsMeeting_frontier_of_adj {O : Set (Euc d)} (hO : IsOpen O) {v w : T.V} (h : T.adj v w)
    (hv : T.pos v ∈ O) (hw : T.pos w ∉ O) :
    v ∈ cellsMeeting T (frontier O) ∨ w ∈ cellsMeeting T (frontier O) := by
  obtain ⟨y, hy, hyF⟩ := inter_frontier_nonempty_of_isPreconnected (isPreconnected_cell_union_of_adj T h) hO
    ⟨T.pos v, Or.inl (interior_subset (T.pos_mem_interior v)), hv⟩
    ⟨T.pos w, Or.inr (interior_subset (T.pos_mem_interior w)), hw⟩
  rcases hy with hy | hy
  · exact Or.inl ⟨y, hy, hyF⟩
  · exact Or.inr ⟨y, hy, hyF⟩

variable {T}

/-- **Finitely many crossing vertices**: for a bounded open `O` whose frontier avoids the singular set, only
finitely many vertices of a reference graph lie in `O` and have a neighbour outside `O`. -/
theorem crossingSet_refGraph_finite (hfin : GraphLocallyFinite T) (U : Set (Euc d)) {O : Set (Euc d)}
    (hO : IsOpen O) (hOb : Bornology.IsBounded O) (hOX : Disjoint (frontier O) (singularSet T)) :
    (crossingSet (refGraph T hfin U) (fun v : closedCellsMeeting T U => T.pos v) O).Finite := by
  classical
  have hFc : IsCompact (frontier O) :=
    hOb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hF : (cellsMeeting T (frontier O)).Finite := finite_cellsMeeting_of_isCompact T hFc hOX
  have hN : (⋃ f ∈ cellsMeeting T (frontier O), T.neighbors f).Finite :=
    hF.biUnion fun f _ => hfin f
  refine ((hF.union hN).preimage Subtype.val_injective.injOn).subset ?_
  rintro a ⟨haO, b, hab, hbO⟩
  have hadj : T.adj (a : T.V) b := ((refGraph_adj_iff T hfin U a b).1 hab).2
  rcases cellsMeeting_frontier_of_adj T hO hadj haO hbO with h | h
  · exact Or.inl h
  · exact Or.inr (mem_iUnion₂.2 ⟨b, h, T.toTilingData.adj_symm hadj⟩)

/-- **Finite crossings** for every reference graph of a tiling with totally disconnected singular set (the
hypothesis of the ball condition; W2 Proposition 3.14 for connected subgraphs). -/
theorem hasFiniteCrossings_refGraph (hfin : GraphLocallyFinite T) (U : Set (Euc d))
    (hX : IsTotallyDisconnected (singularSet T)) :
    HasFiniteCrossings (refGraph T hfin U) (fun v : closedCellsMeeting T U => T.pos v) := by
  intro p ε hε
  obtain ⟨O, hOo, hpO, hOb, hOX⟩ := exists_isOpen_frontier_disjoint (isClosed_singularSet T) hX p hε
  exact ⟨O, hOo, hpO, hOb, crossingSet_refGraph_finite hfin U hOo (isBounded_ball.subset hOb) hOX⟩

/-- The marked points of the reference graph are bounded when the tiling is. -/
theorem isBounded_range_pos (U : Set (Euc d)) (hb : Bornology.IsBounded (⋃ v, (T.cell v).carrier)) :
    Bornology.IsBounded (range fun v : closedCellsMeeting T U => T.pos v) := by
  refine hb.subset ?_
  rintro _ ⟨v, rfl⟩
  exact mem_iUnion.2 ⟨v, interior_subset (T.pos_mem_interior v)⟩

/-- The reference graph is locally finite. -/
theorem refGraph_neighbors_finite (hfin : GraphLocallyFinite T) (U : Set (Euc d))
    (v : closedCellsMeeting T U) : {u | (refGraph T hfin U).toSimpleGraph.Adj v u}.Finite := by
  refine ((hfin v).preimage Subtype.val_injective.injOn).subset fun u hu => ?_
  exact ((refGraph_adj_iff T hfin U v u).1 hu).2

/-- The reference graph has countably many vertices. -/
theorem countable_closedCellsMeeting (U : Set (Euc d)) : Countable (closedCellsMeeting T U) :=
  inferInstance

end ParameterizedWalk
