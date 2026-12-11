import ParameterizedWalk.Glue.AdmissibleMass
import ParameterizedWalk.Glue.RefGraphGeometry
import ParameterizedWalk.Walk.Locality

/-!
# Non-vacuity of the literal `G_n`: when do `LiteralHypotheses` hold? (PW-NV-LITERAL)

Ruling W15 keeps "`G_n` connected and `μ(P_v) > 0` for all `v`" as the hypothesis of the literal forms of Theorems 1.8, 1.9, 1.10.
For a connected open bounded `D` and an admissible `μ` on `D`, these conditions reduce to one geometric condition: **every tile
meets `D`** (and there are at least two tiles).

* `connected_toConductanceGraph`: if every tile meets `D`, the whole graph `G` is connected. It is the reference graph of `U = D`
  (`connected_refGraph`, the proof obligation of ruling W15);
* `literalHypotheses_iff`: **`LiteralHypotheses T hfin μ ↔ Nontrivial T.V ∧ every tile meets D`**, for admissible `μ`;
* `cell_inter_nonempty_of_subset_closure`: a tile inside `closure D` meets `D`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk

variable {d : ℕ}

section Tiling

variable {T : OrthogonalTiling d} {D : Set (Euc d)} {μ : Measure (Euc d)}

/-- If every tile meets `D`, every vertex lies in `V[D]`. -/
lemma mem_closedCellsMeeting_of_forall_inter_nonempty (hmeet : ∀ v, ((T.cell v).carrier ∩ D).Nonempty) (v : T.V) :
    v ∈ closedCellsMeeting T D :=
  subset_closedCellsMeeting T D (hmeet v)

/-- A tile inside `closure D` meets `D`: its interior is a nonempty open subset of `closure D`. -/
theorem cell_inter_nonempty_of_subset_closure {v : T.V} (hv : (T.cell v).carrier ⊆ closure D) :
    ((T.cell v).carrier ∩ D).Nonempty := by
  obtain ⟨x, hx⟩ := (T.cell v).interior_nonempty
  obtain ⟨y, hy, hyD⟩ := mem_closure_iff.1 (hv (interior_subset hx)) _ isOpen_interior hx
  exact ⟨y, interior_subset hy, hyD⟩

/-- **The graph `G` is connected as soon as every tile meets the connected open set `D`** covered with zero perimeter at `∞`: the
reference graph of `U = D` is connected (`connected_refGraph`, blueprint W1 Remark 1.4.A), it has all the vertices, and its edges are
edges of `G`. -/
theorem connected_toConductanceGraph (hd : 2 ≤ d) (hfin : GraphLocallyFinite T) (hZ : CoversWithZeroPerimeter T D) (hDo : IsOpen D)
    (hDc : IsConnected D) (hmeet : ∀ v, ((T.cell v).carrier ∩ D).Nonempty) :
    (toConductanceGraph T hfin).toSimpleGraph.Connected := by
  have hconn := connected_refGraph T hd hfin hZ hDo hDc
  let φ : (refGraph T hfin D).toSimpleGraph →g (toConductanceGraph T hfin).toSimpleGraph :=
    ⟨Subtype.val, fun {a b} hab => T.conductanceReal_pos ((refGraph_adj_iff T hfin D a b).1 hab).2⟩
  have hreach : ∀ a b : T.V, (toConductanceGraph T hfin).toSimpleGraph.Reachable a b := fun a b =>
    (hconn.preconnected ⟨a, mem_closedCellsMeeting_of_forall_inter_nonempty hmeet a⟩
      ⟨b, mem_closedCellsMeeting_of_forall_inter_nonempty hmeet b⟩).map φ
  obtain ⟨⟨v, -⟩⟩ := hconn.nonempty
  exact (SimpleGraph.connected_iff _).2 ⟨hreach, ⟨v⟩⟩

/-- **`LiteralHypotheses` reduce to one geometric condition.** For an admissible `μ` on a connected bounded open `D` covered with zero
perimeter at `∞`, the hypotheses of the literal `G_n` (ruling W15) hold if and only if there are at least two tiles and every tile
meets `D`. Connectedness and summability are automatic. -/
theorem literalHypotheses_iff (hd : 2 ≤ d) (hfin : GraphLocallyFinite T) (hZ : CoversWithZeroPerimeter T D) (hDo : IsOpen D)
    (hDb : Bornology.IsBounded D) (hDc : IsConnected D) (hμ : IsAdmissible D μ) :
    LiteralHypotheses T hfin μ ↔ Nontrivial T.V ∧ ∀ v, ((T.cell v).carrier ∩ D).Nonempty := by
  constructor
  · intro hL
    refine ⟨hL.nontrivial, fun v => ?_⟩
    by_contra hv
    have hsub : (T.cell v).carrier ⊆ Dᶜ := fun x hx hxD => hv ⟨x, hx, hxD⟩
    have hzero : μ (T.cell v).carrier = 0 := measure_mono_null hsub hμ.1
    have hmass := hL.mass_pos v
    simp [cellMass, hzero] at hmass
  · rintro ⟨hnt, hmeet⟩
    obtain ⟨hμD, ⟨δ, C, hdec⟩, -⟩ := id hμ
    refine ⟨connected_toConductanceGraph hd hfin hZ hDo hDc hmeet, hnt, fun v => hμ.cellMass_pos hd hDo hDb T (hmeet v), ?_⟩
    have hs := summable_cellMass_refGraph hdec hμD (by omega) hDb T D
    exact (Subtype.val_injective.summable_iff fun x hx =>
      absurd ⟨⟨x, mem_closedCellsMeeting_of_forall_inter_nonempty hmeet x⟩, rfl⟩ hx).1 hs

end Tiling

end ParameterizedWalk
