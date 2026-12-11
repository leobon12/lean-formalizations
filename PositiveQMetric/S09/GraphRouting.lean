import PositiveQMetric.S06.Network
import HigherDimLQGMetric.Topology.NonSep
import HigherDimLFPP.Exist.Discretize
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# Paths in the actual finite polygonal graph

SV-09.7–8, Lemma 9.2, paper text lines 1804–1868. These deterministic
lemmas extract routes inside a finite polygonal trace from its topological
connectedness. They retain the actual geometric trace, including incidental
intersections of edges; no endpoint-incidence hypothesis is imposed.
-/

noncomputable section

open Set Topology
open HigherDimLQGMetric.Topology

namespace PositiveQMetric

/-- A finite closed cover of a preconnected union has a connected
intersection relation on its nonempty members. -/
theorem finite_closed_cover_chain {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (A : ι → Set X) (hA : ∀ i, IsClosed (A i))
    (hU : IsPreconnected (⋃ i, A i)) (i j : ι)
    (hi : (A i).Nonempty) (hj : (A j).Nonempty) :
    Relation.ReflTransGen (fun a b => (A a ∩ A b).Nonempty) i j := by
  classical
  by_contra hij
  let S : Set ι := {k | Relation.ReflTransGen
    (fun a b => (A a ∩ A b).Nonempty) i k}
  let U : Set X := ⋃ k ∈ S, A k
  let V : Set X := ⋃ k ∈ Sᶜ, A k
  have hsplit : (⋃ k, A k) = U ∪ V := iSup_split A (· ∈ S)
  have hUc : IsClosed U := (Set.toFinite S).isClosed_biUnion (fun k _ => hA k)
  have hVc : IsClosed V := (Set.toFinite Sᶜ).isClosed_biUnion (fun k _ => hA k)
  obtain ⟨x, hx⟩ := hi
  obtain ⟨y, hy⟩ := hj
  have hiS : i ∈ S := Relation.ReflTransGen.refl
  have hUne : ((⋃ k, A k) ∩ U).Nonempty :=
    ⟨x, mem_iUnion_of_mem i hx, mem_iUnion₂_of_mem hiS hx⟩
  have hVne : ((⋃ k, A k) ∩ V).Nonempty :=
    ⟨y, mem_iUnion_of_mem j hy, mem_iUnion₂_of_mem hij hy⟩
  obtain ⟨z, _, hzU, hzV⟩ :=
    isPreconnected_closed_iff.mp hU U V hUc hVc hsplit.le hUne hVne
  obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.mp hzU
  obtain ⟨l, hl, hzl⟩ := mem_iUnion₂.mp hzV
  exact hl (hk.tail ⟨z, hzk, hzl⟩)

/-- A segment in a convex set is a one-edge polygonal route. -/
theorem convex_polygonalJoinedIn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : Convex ℝ U) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    PolygonalJoinedIn U x y := by
  classical
  refine ⟨1, fun n => if n = 0 then x else y, by simp, by simp, ?_⟩
  intro i hi
  have hi0 : i = 0 := by omega
  subst i
  simpa using hU.segment_subset hx hy

/-- Connected finite unions of closed convex pieces admit polygonal routes
between all their points, even when edges meet away from their endpoints. -/
theorem polygonalJoinedIn_finite_convex_union
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι]
    (A : ι → Set E) (hAc : ∀ i, IsClosed (A i)) (hAv : ∀ i, Convex ℝ (A i))
    (hU : IsPreconnected (⋃ i, A i)) {x y : E}
    (hx : x ∈ ⋃ i, A i) (hy : y ∈ ⋃ i, A i) :
    PolygonalJoinedIn (⋃ i, A i) x y := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hy
  have hchain := finite_closed_cover_chain A hAc hU i j ⟨x, hi⟩ ⟨y, hj⟩
  have hroute : ∀ k, Relation.ReflTransGen
      (fun a b => (A a ∩ A b).Nonempty) i k →
      ∀ z ∈ A k, PolygonalJoinedIn (⋃ l, A l) x z := by
    intro k hk
    induction hk with
    | refl =>
      intro z hz
      obtain ⟨n, v, hv0, hvn, hv⟩ := convex_polygonalJoinedIn (hAv i) hi hz
      exact ⟨n, v, hv0, hvn, fun l hl => (hv l hl).trans (subset_iUnion A i)⟩
    | @tail k l _ hkl ih =>
      intro z hz
      obtain ⟨w, hwk, hwl⟩ := hkl
      apply (ih w hwk).trans
      obtain ⟨n, v, hv0, hvn, hv⟩ := convex_polygonalJoinedIn (hAv l) hwl hz
      exact ⟨n, v, hv0, hvn, fun q hq => (hv q hq).trans (subset_iUnion A l)⟩
  exact hroute j hchain y hj

/-- Source graph connectedness provides an actual finite polygonal path
within the graph between any chosen exterior and interior graph points. -/
theorem PolygonalTrace.polygonalJoinedIn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : PolygonalTrace E) (hG : IsConnected G.trace)
    {x y : E} (hx : x ∈ G.trace) (hy : y ∈ G.trace) :
    PolygonalJoinedIn G.trace x y :=
  polygonalJoinedIn_finite_convex_union
    (fun k => segment ℝ (G.start k) (G.finish k))
    (fun k => by
      rw [segment_eq_image_lineMap]
      exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed)
    (fun k => convex_segment _ _) hG.isPreconnected hx hy

/-- Every actual connected component of a finite union of connected pieces
is the union of the pieces it contains. This is a finite presentation of
the existing topological component, rather than a new component relation. -/
theorem connectedComponentIn_eq_union_pieces {X ι : Type*} [TopologicalSpace X]
    (A : ι → Set X) (hA : ∀ i, IsPreconnected (A i)) (x : X) :
    connectedComponentIn (⋃ i, A i) x =
      ⋃ i ∈ {i | A i ⊆ connectedComponentIn (⋃ j, A j) x}, A i := by
  apply Subset.antisymm
  · intro y hy
    obtain ⟨i, hiy⟩ := mem_iUnion.mp (connectedComponentIn_subset _ _ hy)
    have hisub := (hA i).subset_connectedComponentIn hiy (subset_iUnion A i)
    rw [← connectedComponentIn_eq hy] at hisub
    exact mem_iUnion₂.mpr ⟨i, hisub, hiy⟩
  · intro y hy
    obtain ⟨i, hi, hiy⟩ := mem_iUnion₂.mp hy
    exact hi hiy

/-- Cutting a polygonal graph by finitely many closed halfspaces leaves
components that are compact finite unions of the retained convex pieces. -/
theorem isCompact_connectedComponentIn_finite_union
    {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (A : ι → Set X) (hAc : ∀ i, IsCompact (A i))
    (hA : ∀ i, IsPreconnected (A i)) (x : X) :
    IsCompact (connectedComponentIn (⋃ i, A i) x) := by
  rw [connectedComponentIn_eq_union_pieces A hA x]
  exact (Set.toFinite _).isCompact_biUnion (fun i _ => hAc i)

/-- Each nonempty exterior component of a finite convex-piece presentation
has actual polygonal routes inside that component. -/
theorem polygonalJoinedIn_connectedComponentIn_finite_union
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι]
    (A : ι → Set E) (hAc : ∀ i, IsClosed (A i)) (hAv : ∀ i, Convex ℝ (A i))
    (x : E) {y z : E}
    (hy : y ∈ connectedComponentIn (⋃ i, A i) x)
    (hz : z ∈ connectedComponentIn (⋃ i, A i) x) :
    PolygonalJoinedIn (connectedComponentIn (⋃ i, A i) x) y z := by
  let S := {i | A i ⊆ connectedComponentIn (⋃ j, A j) x}
  have heq := connectedComponentIn_eq_union_pieces A
    (fun i => (hAv i).isPreconnected) x
  have heq' : connectedComponentIn (⋃ i, A i) x = ⋃ i : S, A i.val := by
    simpa only [iUnion_subtype] using heq
  rw [heq'] at hy hz ⊢
  apply polygonalJoinedIn_finite_convex_union (fun i : S => A i.val)
    (fun i => hAc i.val) (fun i => hAv i.val) _ hy hz
  rw [← heq']
  exact isPreconnected_connectedComponentIn

/-- A nonempty compact convex portion of an old edge is itself one closed
segment, with the point-segment case retained. This realizes the pieces
created by cutting at buffer faces. -/
theorem compact_convex_subset_segment_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsCompact K) (hKv : Convex ℝ K) (hKne : K.Nonempty)
    {a b : E} (hKsub : K ⊆ segment ℝ a b) :
    ∃ p q : E, K = segment ℝ p q := by
  let φ : ℝ →ᵃ[ℝ] E := AffineMap.lineMap a b
  let T : Set ℝ := Icc (0 : ℝ) 1 ∩ φ ⁻¹' K
  have hTc : IsCompact T :=
    isCompact_Icc.inter_right (hK.isClosed.preimage AffineMap.lineMap_continuous)
  have hTv : Convex ℝ T := (convex_Icc (0 : ℝ) 1).inter (hKv.affine_preimage φ)
  have hTne : T.Nonempty := by
    obtain ⟨x, hx⟩ := hKne
    have hh := hKsub hx
    rw [segment_eq_image_lineMap] at hh
    obtain ⟨t, ht, htx⟩ := hh
    exact ⟨t, ht, by change φ t ∈ K; simpa only [φ, htx] using hx⟩
  have himage : K = φ '' T := by
    apply Subset.antisymm
    · intro x hx
      have hh := hKsub hx
      rw [segment_eq_image_lineMap] at hh
      obtain ⟨t, ht, htx⟩ := hh
      exact ⟨t, ⟨ht, by change φ t ∈ K; simpa only [φ, htx] using hx⟩, htx⟩
    · rintro x ⟨t, ht, rfl⟩
      exact ht.2
  have hT : T = Icc (sInf T) (sSup T) :=
    eq_Icc_of_connected_compact (hTv.isConnected hTne) hTc
  have hle : sInf T ≤ sSup T := by
    have hh := hTc.sInf_mem hTne
    exact (show sInf T ∈ Icc (sInf T) (sSup T) from hT ▸ hh).2
  refine ⟨φ (sInf T), φ (sSup T), ?_⟩
  calc
    K = φ '' T := himage
    _ = φ '' Icc (sInf T) (sSup T) := congrArg (fun S => φ '' S) hT
    _ = φ '' segment ℝ (sInf T) (sSup T) := by rw [segment_eq_Icc hle]
    _ = _ := image_segment ℝ φ _ _

/-- Each retained portion is the intersection of one genuine old edge
with one closed exterior coordinate halfspace. -/
def exteriorEdgePiece {d : ℕ} (G : PolygonalTrace (Space d))
    (center : Space d) (r : ℝ) (u : Fin G.edgeCount × Fin d × Bool) : Set (Space d) :=
  segment ℝ (G.start u.1) (G.finish u.1) ∩
    if u.2.2 then {x | center u.2.1 + r ≤ x u.2.1}
    else {x | x u.2.1 ≤ center u.2.1 - r}

theorem isCompact_exteriorEdgePiece {d : ℕ} (G : PolygonalTrace (Space d))
    (center : Space d) (r : ℝ) (u : Fin G.edgeCount × Fin d × Bool) :
    IsCompact (exteriorEdgePiece G center r u) := by
  have hseg : IsCompact (segment ℝ (G.start u.1) (G.finish u.1)) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  dsimp [exteriorEdgePiece]
  split
  · exact hseg.inter_right (isClosed_le continuous_const (PiLp.continuous_apply 2 _ _))
  · exact hseg.inter_right (isClosed_le (PiLp.continuous_apply 2 _ _) continuous_const)

theorem convex_exteriorEdgePiece {d : ℕ} (G : PolygonalTrace (Space d))
    (center : Space d) (r : ℝ) (u : Fin G.edgeCount × Fin d × Bool) :
    Convex ℝ (exteriorEdgePiece G center r u) := by
  dsimp [exteriorEdgePiece]
  split
  · exact (convex_segment _ _).inter
      ((convex_Ici _).linear_preimage (PiLp.projₗ _ _ _))
  · exact (convex_segment _ _).inter
      ((convex_Iic _).linear_preimage (PiLp.projₗ _ _ _))

/-- The finite clipped presentation retains every exterior point exactly. -/
theorem union_exteriorEdgePiece {d : ℕ} (G : PolygonalTrace (Space d))
    (center : Space d) (r : ℝ) :
    (⋃ u, exteriorEdgePiece G center r u) =
      G.trace \ HigherDimLFPP.DGZ.obox center r := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨⟨e, i, side⟩, hseg, hh⟩ := mem_iUnion.mp hx
    refine ⟨mem_iUnion.mpr ⟨e, hseg⟩, ?_⟩
    intro hin
    have hi := hin i
    cases side <;> simp only [Bool.false_eq_true, ↓reduceIte, mem_setOf_eq] at hh
    · have hlow := (abs_lt.mp hi).1
      linarith
    · have hhigh := (abs_lt.mp hi).2
      linarith
  · rintro ⟨hx, hout⟩
    obtain ⟨e, he⟩ := mem_iUnion.mp hx
    have hn : ∃ i, r ≤ |x i - center i| := by
      simpa only [HigherDimLFPP.DGZ.obox, mem_setOf_eq, not_forall, not_lt] using hout
    obtain ⟨i, hi⟩ := hn
    rcases le_abs.mp hi with h | h
    · exact mem_iUnion.mpr ⟨(e, i, true), he, by dsimp [exteriorEdgePiece]; linarith⟩
    · exact mem_iUnion.mpr ⟨(e, i, false), he, by
        dsimp [exteriorEdgePiece]
        linarith⟩

/-- Each retained component has a compact finite polygonal-piece presentation. -/
theorem compact_exterior_component {d : ℕ} (G : PolygonalTrace (Space d))
    (center : Space d) (r : ℝ) (x : Space d) :
    IsCompact (connectedComponentIn (G.trace \ HigherDimLFPP.DGZ.obox center r) x) := by
  rw [← union_exteriorEdgePiece]
  exact isCompact_connectedComponentIn_finite_union _
    (isCompact_exteriorEdgePiece G center r)
    (fun u => (convex_exteriorEdgePiece G center r u).isPreconnected) x

/-- Actual polygonal routes in the actual retained exterior component. -/
theorem polygonalJoinedIn_exterior_component {d : ℕ}
    (G : PolygonalTrace (Space d)) (center : Space d) (r : ℝ) (x : Space d)
    {y z : Space d}
    (hy : y ∈ connectedComponentIn (G.trace \ HigherDimLFPP.DGZ.obox center r) x)
    (hz : z ∈ connectedComponentIn (G.trace \ HigherDimLFPP.DGZ.obox center r) x) :
    PolygonalJoinedIn
      (connectedComponentIn (G.trace \ HigherDimLFPP.DGZ.obox center r) x) y z := by
  rw [← union_exteriorEdgePiece] at hy hz ⊢
  exact polygonalJoinedIn_connectedComponentIn_finite_union _
    (fun u => (isCompact_exteriorEdgePiece G center r u).isClosed)
    (convex_exteriorEdgePiece G center r) x hy hz

end PositiveQMetric

#print axioms PositiveQMetric.finite_closed_cover_chain
#print axioms PositiveQMetric.polygonalJoinedIn_finite_convex_union
#print axioms PositiveQMetric.PolygonalTrace.polygonalJoinedIn
#print axioms PositiveQMetric.connectedComponentIn_eq_union_pieces
#print axioms PositiveQMetric.isCompact_connectedComponentIn_finite_union
#print axioms PositiveQMetric.polygonalJoinedIn_connectedComponentIn_finite_union
#print axioms PositiveQMetric.compact_convex_subset_segment_eq
#print axioms PositiveQMetric.union_exteriorEdgePiece
#print axioms PositiveQMetric.compact_exterior_component
#print axioms PositiveQMetric.polygonalJoinedIn_exterior_component
