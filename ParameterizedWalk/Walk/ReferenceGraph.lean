import ParameterizedWalk.Walk.Assembly
import ParameterizedWalk.Prototype.Walk

/-!
# The parameterized walk on the reference graph: existence and uniqueness in law

Blueprint Setup 1.4(b) and Proposition 2.17, rulings W10, W15: the walk is the reflected walk on the minimal
reference graph `(\overline{V[U]}, \overline{E[U]})` (`refGraph`) with rate `π_H/μ(P_v)` (`refRate`).

* Basic facts on the bridge: `instCountableV` (a tiling has countably many cells), `refGraph_c_apply`,
  `refGraph_adj_iff`, `refGraph_pi_le`, `refGraph_pi_of_mem` (`π_H = π` on `V[U]`), `nontrivial_closedCellsMeeting`.
* `tsum_measure_cell_le`: `∑_v μ(P_v) ≤ μ(D)` when the frontiers of the cells are `μ`-null and `μ` lives on `D`
  (blueprint Setup 1.4(b), using Lemma 1.5(i) for the frontiers).
* `summable_pi_div_refRate`, and the assembly `exists_isParamWalk`, `IsParamWalk.identDistrib`, for finite and
  infinite graphs.

Connectedness of the reference graph (Remark 1.4.A) and `μ(P_v) > 0` (Lemma 1.5(iv)) are hypotheses here; they are
proved in the tiling work packages.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk

variable {d : ℕ}

section Tiling

variable (T : OrthogonalTiling d)

/-- A tiling has countably many cells: their interiors are pairwise disjoint, open and nonempty. -/
instance instCountableV : Countable T.V :=
  Pairwise.countable_of_isOpen_disjoint (s := fun v => interior (T.cell v).carrier)
    T.interiors_pairwise_disjoint (fun _ => isOpen_interior) fun v => ⟨T.pos v, T.pos_mem_interior v⟩

lemma conductanceReal_of_not_adj {v w : T.V} (h : ¬ T.adj v w) : T.conductanceReal v w = 0 := by
  simp [OrthogonalTiling.conductanceReal, h]

/-- A vertex of `V[U]` and a neighbour of it lie in `\overline{V[U]}`. -/
lemma mem_closedCellsMeeting_of_adj {U : Set (Euc d)} {v w : T.V} (hv : v ∈ cellsMeeting T U)
    (h : T.adj v w) : w ∈ closedCellsMeeting T U := by
  by_cases hw : w ∈ cellsMeeting T U
  · exact Or.inl hw
  · exact Or.inr ⟨hw, v, hv, h⟩

/-- `\overline{V[U]}` has at least two vertices as soon as a vertex of `V[U]` has a neighbour. -/
lemma nontrivial_closedCellsMeeting {U : Set (Euc d)} {v w : T.V} (hv : v ∈ cellsMeeting T U)
    (h : T.adj v w) : Nontrivial (closedCellsMeeting T U) := by
  have hne : v ≠ w := by
    rintro rfl
    exact T.toTilingData.adj_irrefl v h
  exact ⟨⟨⟨v, Or.inl hv⟩, ⟨w, mem_closedCellsMeeting_of_adj T hv h⟩, fun e => hne (congrArg Subtype.val e)⟩⟩

/-- **The total mass of the cells**: `∑_v μ(P_v) ≤ μ(D)` if the frontiers of the cells are `μ`-null and `μ` lives on
`D` (blueprint Setup 1.4(b); the frontiers are null by Lemma 1.5(i) for admissible measures). -/
theorem tsum_measure_cell_le {μ : Measure (Euc d)} (hfr : ∀ v, μ (frontier (T.cell v).carrier) = 0)
    {D : Set (Euc d)} (hD : μ Dᶜ = 0) : ∑' v, μ (T.cell v).carrier ≤ μ D := by
  have h1 : ∑' v, μ (T.cell v).carrier = μ (⋃ v, interior (T.cell v).carrier) := by
    rw [measure_iUnion (fun v w hvw => T.interiors_pairwise_disjoint hvw)
      fun _ => isOpen_interior.measurableSet]
    exact tsum_congr fun v => (measure_interior_of_null_frontier (hfr v)).symm
  rw [h1]
  calc μ (⋃ v, interior (T.cell v).carrier)
      ≤ μ ((⋃ v, interior (T.cell v).carrier) ∩ D) + μ ((⋃ v, interior (T.cell v).carrier) \ D) :=
        measure_le_inter_add_sdiff μ _ D
    _ ≤ μ D + μ Dᶜ := add_le_add (measure_mono Set.inter_subset_right)
        (measure_mono fun _ hx => hx.2)
    _ = μ D := by rw [hD, add_zero]

/-- The cell masses are summable over any set of vertices when `∑_v μ(P_v) ≤ μ(D) < ∞`. -/
theorem summable_cellMass {μ : Measure (Euc d)} (hfr : ∀ v, μ (frontier (T.cell v).carrier) = 0)
    {D : Set (Euc d)} (hD : μ Dᶜ = 0) (hDfin : μ D ≠ ⊤) (s : Set T.V) :
    Summable fun v : s => cellMass T μ v :=
  (ENNReal.summable_toReal (ne_top_of_le_ne_top hDfin (tsum_measure_cell_le T hfr hD))).subtype s

end Tiling

section ReferenceGraph

variable (T : OrthogonalTiling d) (hfin : GraphLocallyFinite T) (U : Set (Euc d))

@[simp] lemma toConductanceGraph_c (v w : T.V) :
    (toConductanceGraph T hfin).c v w = T.conductanceReal v w := rfl

open Classical in
lemma refGraph_c_apply (v w : closedCellsMeeting T U) :
    (refGraph T hfin U).c v w =
      if (v : T.V) ∈ cellsMeeting T U ∨ (w : T.V) ∈ cellsMeeting T U then
        T.conductanceReal v w else 0 := rfl

/-- Edges of the reference graph: the edges of `G` with an endpoint in `V[U]`. -/
lemma refGraph_adj_iff (v w : closedCellsMeeting T U) :
    (refGraph T hfin U).Adj v w ↔
      ((v : T.V) ∈ cellsMeeting T U ∨ (w : T.V) ∈ cellsMeeting T U) ∧ T.adj v w := by
  classical
  rw [ConductanceGraph.Adj, refGraph_c_apply]
  by_cases hA : (v : T.V) ∈ cellsMeeting T U ∨ (w : T.V) ∈ cellsMeeting T U
  · rw [ite_eq_left hA]
    refine ⟨fun h => ⟨hA, ?_⟩, fun h => T.conductanceReal_pos h.2⟩
    by_contra hadj
    rw [conductanceReal_of_not_adj T hadj] at h
    exact lt_irrefl _ h
  · rw [ite_eq_right hA]
    exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h.1 hA⟩

/-- `π_H ≤ π` on the reference graph. -/
lemma refGraph_pi_le (v : closedCellsMeeting T U) :
    (refGraph T hfin U).pi v ≤ (toConductanceGraph T hfin).pi v := by
  classical
  refine Summable.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
    (fun w _ => T.conductanceReal_nonneg _ _) (fun w => ?_) ((refGraph T hfin U).summable_c v)
    ((toConductanceGraph T hfin).summable_c v)
  rw [refGraph_c_apply]
  split_ifs
  · exact le_rfl
  · exact T.conductanceReal_nonneg _ _

/-- `π_H = π` on `V[U]` (blueprint Setup 1.4(b)). -/
lemma refGraph_pi_of_mem {v : closedCellsMeeting T U} (hv : (v : T.V) ∈ cellsMeeting T U) :
    (refGraph T hfin U).pi v = (toConductanceGraph T hfin).pi v := by
  classical
  have hsupp : Function.support (fun w => T.conductanceReal v w) ⊆ closedCellsMeeting T U := by
    intro w hw
    by_contra hwc
    refine hw (conductanceReal_of_not_adj T fun hadj => hwc ?_)
    exact mem_closedCellsMeeting_of_adj T hv hadj
  unfold ConductanceGraph.pi
  simp only [toConductanceGraph_c]
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  refine tsum_congr fun w => ?_
  rw [refGraph_c_apply, ite_eq_left (Or.inl hv)]

variable {T hfin U} {μ : Measure (Euc d)}

/-- `m(v) = π_H(v)/μ(P_v) > 0` on a connected reference graph with at least two vertices and `μ(P_v) ∈ (0,∞)`. -/
lemma refRate_pos [Nontrivial (closedCellsMeeting T U)] (hconn : (refGraph T hfin U).toSimpleGraph.Connected)
    (hmass : ∀ v : closedCellsMeeting T U, 0 < cellMass T μ v) (v : closedCellsMeeting T U) :
    0 < refRate T hfin U μ v :=
  div_pos ((refGraph T hfin U).pi_pos_of_connected hconn v) (hmass v)

/-- `π_H(v)/m(v) = μ(P_v)`: the identity of blueprint Setup 1.4(b). -/
lemma pi_div_refRate [Nontrivial (closedCellsMeeting T U)]
    (hconn : (refGraph T hfin U).toSimpleGraph.Connected)
    (v : closedCellsMeeting T U) :
    (refGraph T hfin U).pi v / refRate T hfin U μ v = cellMass T μ v := by
  rw [refRate, div_div_cancel₀ ((refGraph T hfin U).pi_pos_of_connected hconn v).ne']

/-- `∑_v π_H(v)/m(v) = ∑_v μ(P_v) < ∞` (blueprint Proposition 2.17 for the rate of Setup 1.4(b)). -/
theorem summable_pi_div_refRate [Nontrivial (closedCellsMeeting T U)]
    (hconn : (refGraph T hfin U).toSimpleGraph.Connected)
    (hs : Summable fun v : closedCellsMeeting T U => cellMass T μ v) :
    Summable fun v : closedCellsMeeting T U => (refGraph T hfin U).pi v / refRate T hfin U μ v := by
  simp_rw [pi_div_refRate hconn]
  exact hs

/-- **Existence of the parameterized walk** (blueprint Setup 1.4(c), Proposition 2.17): given connectedness of the
reference graph, `μ(P_v) ∈ (0,∞)` and `∑ μ(P_v) < ∞`, the walk exists, on finite and infinite graphs alike. -/
theorem exists_isParamWalk [Nontrivial (closedCellsMeeting T U)]
    (hconn : (refGraph T hfin U).toSimpleGraph.Connected)
    (hmass : ∀ v : closedCellsMeeting T U, 0 < cellMass T μ v)
    (hs : Summable fun v : closedCellsMeeting T U => cellMass T μ v) :
    ∃ 𝓧 : ProcessFamily (closedCellsMeeting T U), IsParamWalk T hfin U μ 𝓧 := by
  obtain ⟨𝓧, h𝓧⟩ := exists_isReflectedWalk_of_summable hconn (energyMinimizerOf _ hconn)
    (refRate_pos hconn hmass) (summable_pi_div_refRate hconn hs)
  exact ⟨𝓧, _, h𝓧⟩

/-- Existence with the summability from `μ`-null cell frontiers, `μ(D) < ∞` and `μ(Dᶜ) = 0`. -/
theorem exists_isParamWalk_of_frontier_null [Nontrivial (closedCellsMeeting T U)]
    (hconn : (refGraph T hfin U).toSimpleGraph.Connected)
    (hmass : ∀ v : closedCellsMeeting T U, 0 < cellMass T μ v)
    (hfr : ∀ v, μ (frontier (T.cell v).carrier) = 0) {D : Set (Euc d)} (hD : μ Dᶜ = 0)
    (hDfin : μ D ≠ ⊤) :
    ∃ 𝓧 : ProcessFamily (closedCellsMeeting T U), IsParamWalk T hfin U μ 𝓧 :=
  exists_isParamWalk hconn hmass (summable_cellMass T hfr hD hDfin _)

/-- Existence on a finite reference graph: no summability hypothesis is needed. -/
theorem exists_isParamWalk_of_finite [Nontrivial (closedCellsMeeting T U)]
    [Finite (closedCellsMeeting T U)]
    (hconn : (refGraph T hfin U).toSimpleGraph.Connected)
    (hmass : ∀ v : closedCellsMeeting T U, 0 < cellMass T μ v) :
    ∃ 𝓧 : ProcessFamily (closedCellsMeeting T U), IsParamWalk T hfin U μ 𝓧 :=
  exists_isParamWalk hconn hmass (summable_of_hasFiniteSupport (Set.toFinite _))

/-- **Uniqueness in law of the parameterized walk** (blueprint Proposition 2.17(2)): any two walk families have
identically distributed trajectories from every starting point. -/
theorem IsParamWalk.identDistrib [Nontrivial (closedCellsMeeting T U)]
    (hconn : (refGraph T hfin U).toSimpleGraph.Connected)
    (hmass : ∀ v : closedCellsMeeting T U, 0 < cellMass T μ v)
    {𝓧 𝓧' : ProcessFamily (closedCellsMeeting T U)} (h : IsParamWalk T hfin U μ 𝓧)
    (h' : IsParamWalk T hfin U μ 𝓧') (z : closedCellsMeeting T U) :
    IdentDistrib 𝓧'.trajectory 𝓧.trajectory (𝓧'.P z) (𝓧.P z) := by
  obtain ⟨hmin, hw⟩ := h
  obtain ⟨hmin', hw'⟩ := h'
  exact identDistrib_of_isReflectedWalk hconn (refRate_pos hconn hmass) hw hw' z

end ReferenceGraph

end ParameterizedWalk
