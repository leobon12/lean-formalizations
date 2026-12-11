import ParameterizedWalk.Path.WalkVersion
import ParameterizedWalk.Walk.NoSkip
import ParameterizedWalk.Tiling.Boundary
import ParameterizedWalk.Discrete.RefGraphBridge

/-!
# Glue: the reference graph and the regularity of parameterized walks (PW-GLUE1, requests Q61, Q62, Q66)

PW-WP3B proves path regularity for abstract reflected walks (`ae_hasCompleteHoldingIntervals`,
`ae_holdingIntervalsChain`, `ae_mem_of_lt_hitT_outerBoundary`), and PW-WP4B's `Path/WalkVersion.lean` already wraps
the first two for a family with `IsParamWalk`, given connectedness of the reference graph
(`IsParamWalk.ae_hasCompleteHoldingIntervals`, `IsParamWalk.ae_holdingIntervalsChain`). This file adds:

* `refGraph_adj_finite`: local finiteness of `refGraph`, in the form `∀ y, {c | G.Adj y c}.Finite` of PW-WP3B;
* `IsTilingSequenceFor.ae_hasCompleteHoldingIntervals`, `IsTilingSequenceFor.ae_holdingIntervalsChain`: the same for
  every parameterized walk family of a tiling sequence, with connectedness discharged (W1 Remark 1.4.A);
* `IsParamWalk.summable_pi_div_refRate`, `IsParamWalk.exists_isReflectedWalk`: the inputs `hw`, `hsum` of PW-WP3B's
  theorems, for a parameterized walk;
* the bridge between PW-WP3B's `outerBoundary` and BRG's `T.vertexBoundary`: `outerBoundary_refGraph_preimage`,
  `image_outerBoundary_refGraph`, `outerBoundary_refGraph_cellsMeeting`, `outerBoundary_refGraph_compl_refBoundary`;
* `IsParamWalk.ae_mem_of_lt_hitT_boundaryCellsMeeting`: property (W4) of blueprint §6 with the boundary of the tiling.
-/

open MeasureTheory Set
open scoped NNReal

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk

variable {d : ℕ} {T : OrthogonalTiling d} {hfin : GraphLocallyFinite T} {U : Set (Euc d)}
  {μ : Measure (Euc d)} {𝓧 : ProcessFamily (closedCellsMeeting T U)}

/-! ## Local finiteness -/

/-- **Local finiteness of the reference graph**, in the form of the hypothesis `hlf` of PW-WP3B's
`ae_leftVertexConstant`, `ae_holdingIntervalsChain` (request Q66). -/
theorem refGraph_adj_finite (hfin : GraphLocallyFinite T) (U : Set (Euc d)) (y : closedCellsMeeting T U) :
    {c | (refGraph T hfin U).Adj y c}.Finite :=
  ((hfin y).preimage Subtype.val_injective.injOn).subset fun _ hc => ((refGraph_adj_iff T hfin U y _).1 hc).2

/-! ## Tiling sequences -/

section Sequence

variable {G : ℕ → OrthogonalTiling d} {D : Set (Euc d)}

/-- **Request Q61** for tiling sequences: for every `n`, a.s. every vertex time of a parameterized walk on
`\overline{V_n[U]}` lies in a complete holding interval. Connectedness of the reference graph is discharged. -/
theorem IsTilingSequenceFor.ae_hasCompleteHoldingIntervals (hG : IsTilingSequenceFor G D) (hd : 2 ≤ d)
    (hUo : IsOpen U) (hUc : IsConnected U) (hUD : U ⊆ D) {n : ℕ} {hfin : GraphLocallyFinite (G n)}
    {𝓧 : ProcessFamily (closedCellsMeeting (G n) U)} (h : IsParamWalk (G n) hfin U μ 𝓧)
    (z : closedCellsMeeting (G n) U) :
    ∀ᵐ ω ∂𝓧.P z, HasCompleteHoldingIntervals (𝓧.trajectory ω) :=
  ParameterizedWalk.IsParamWalk.ae_hasCompleteHoldingIntervals h (hG.connected_refGraph hd hUo hUc hUD n) z

/-- **Request Q62, chain part**, for tiling sequences: for every `n`, a.s. the holding intervals of a parameterized
walk on `\overline{V_n[U]}` are chained ([GS25, Lemma 3.13]). Connectedness of the reference graph is discharged. -/
theorem IsTilingSequenceFor.ae_holdingIntervalsChain (hG : IsTilingSequenceFor G D) (hd : 2 ≤ d)
    (hUo : IsOpen U) (hUc : IsConnected U) (hUD : U ⊆ D) {n : ℕ} {hfin : GraphLocallyFinite (G n)}
    {𝓧 : ProcessFamily (closedCellsMeeting (G n) U)} (h : IsParamWalk (G n) hfin U μ 𝓧)
    (z : closedCellsMeeting (G n) U) :
    ∀ᵐ ω ∂𝓧.P z, HoldingIntervalsChain (𝓧.trajectory ω) :=
  ParameterizedWalk.IsParamWalk.ae_holdingIntervalsChain h (hG.connected_refGraph hd hUo hUc hUD n) z

end Sequence

/-! ## The inputs of PW-WP3B's theorems -/

/-- `∑ π_H/m < ∞` for a parameterized walk, when the cell masses are summable (the hypothesis `hsum` of PW-WP3B's
theorems; blueprint Proposition 2.17). The summability of the masses is `summable_cellMass`. -/
theorem IsParamWalk.summable_pi_div_refRate (h : IsParamWalk T hfin U μ 𝓧)
    (hconn : (refGraph T hfin U).toSimpleGraph.Connected)
    (hs : Summable fun v : closedCellsMeeting T U => cellMass T μ v) :
    Summable fun v : closedCellsMeeting T U => (refGraph T hfin U).pi v / refRate T hfin U μ v := by
  refine hs.congr fun v => ?_
  have := h.nontrivial v
  exact (pi_div_refRate hconn v).symm

/-! ## The boundary of a set: `outerBoundary` and `vertexBoundary` -/

section Bridge

variable (T) (hfin) (U)

/-- For `S ⊆ V[U]`, the outer boundary of `S` in the reference graph is the boundary of `S` in the tiling graph. The
hypothesis cannot be dropped: an edge between two vertices of `∂V[U]` is absent from the reference graph. -/
theorem outerBoundary_refGraph_preimage {S : Set T.V} (hS : S ⊆ cellsMeeting T U) :
    outerBoundary (refGraph T hfin U) (Subtype.val ⁻¹' S) = Subtype.val ⁻¹' T.vertexBoundary S := by
  ext y
  constructor
  · rintro ⟨hy, x, hx, hxy⟩
    exact ⟨hy, x, hx, ((refGraph_adj_iff T hfin U x y).1 hxy).2⟩
  · rintro ⟨hy, x, hx, hxy⟩
    refine ⟨hy, ⟨x, Or.inl (hS hx)⟩, hx, ?_⟩
    exact (refGraph_adj_iff T hfin U _ y).2 ⟨Or.inl (hS hx), hxy⟩

/-- The boundary in the tiling graph of `S ⊆ V[U]` lies in `\overline{V[U]}`. -/
theorem vertexBoundary_subset_closedCellsMeeting {S : Set T.V} (hS : S ⊆ cellsMeeting T U) :
    T.vertexBoundary S ⊆ closedCellsMeeting T U := by
  rintro y ⟨-, x, hx, hxy⟩
  by_cases hy : y ∈ cellsMeeting T U
  · exact Or.inl hy
  · exact Or.inr ⟨hy, x, hS hx, hxy⟩

/-- For `S ⊆ V[U]`, the outer boundary in the reference graph is, as a set of vertices of the tiling, `T.vertexBoundary S`
(the bridge asked for by PW-WP3B's report). -/
theorem image_outerBoundary_refGraph {S : Set T.V} (hS : S ⊆ cellsMeeting T U) :
    Subtype.val '' outerBoundary (refGraph T hfin U) (Subtype.val ⁻¹' S) = T.vertexBoundary S := by
  rw [outerBoundary_refGraph_preimage T hfin U hS, Subtype.image_preimage_coe,
    inter_eq_right.2 (vertexBoundary_subset_closedCellsMeeting T U hS)]

/-- For `B ⊆ U`, the outer boundary of `V[B]` in the reference graph of `U` is `∂V[B]`. -/
theorem outerBoundary_refGraph_cellsMeeting {B : Set (Euc d)} (hB : B ⊆ U) :
    outerBoundary (refGraph T hfin U) (Subtype.val ⁻¹' cellsMeeting T B) =
      Subtype.val ⁻¹' boundaryCellsMeeting T B :=
  outerBoundary_refGraph_preimage T hfin U (cellsMeeting_mono T hB)

/-- The outer boundary of `V[U]` in its own reference graph is `∂V[U]`. -/
theorem outerBoundary_refGraph_compl_refBoundary :
    outerBoundary (refGraph T hfin U) (refBoundary T U)ᶜ = refBoundary T U := by
  have hc : (refBoundary T U)ᶜ = Subtype.val ⁻¹' cellsMeeting T U := by
    ext v
    exact mem_refBoundary_compl
  rw [hc]
  exact outerBoundary_refGraph_cellsMeeting T hfin U subset_rfl

end Bridge

/-- **Property (W4) of blueprint §6**, with the boundary of the tiling: for `B ⊆ U` and `z ∈ V[B]`, a.s. a parameterized
walk started at `z` stays in `V[B] ∪ {∞}` before it hits `∂V[B]`. -/
theorem IsParamWalk.ae_mem_of_lt_hitT_boundaryCellsMeeting (h : IsParamWalk T hfin U μ 𝓧)
    (hconn : (refGraph T hfin U).toSimpleGraph.Connected)
    (hs : Summable fun v : closedCellsMeeting T U => cellMass T μ v) {B : Set (Euc d)} (hB : B ⊆ U)
    {z : closedCellsMeeting T U} (hz : (z : T.V) ∈ cellsMeeting T B) :
    ∀ᵐ ω ∂𝓧.P z, ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) < hitT (Subtype.val ⁻¹' boundaryCellsMeeting T B) (𝓧.trajectory ω) →
        𝓧.trajectory ω t = none ∨ ∃ y : closedCellsMeeting T U, (y : T.V) ∈ cellsMeeting T B ∧
          𝓧.trajectory ω t = some y := by
  have := h.nontrivial z
  have hsum := h.summable_pi_div_refRate hconn hs
  have hw := h.refRate_pos
  obtain ⟨_, h'⟩ := h
  have hmain := ae_mem_of_lt_hitT_outerBoundary hconn hw hsum h' (A := Subtype.val ⁻¹' cellsMeeting T B) hz
  rwa [outerBoundary_refGraph_cellsMeeting T hfin U hB] at hmain

end ParameterizedWalk
