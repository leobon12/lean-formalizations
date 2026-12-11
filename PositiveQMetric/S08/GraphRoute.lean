import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Tactic

/-!+# A route costs at most the finite core's edge-sum budget

SV-08.1 and SV-08.7, proof of Proposition 8.2, paper text lines
1711–1719. Edge costs are lengths of the realized polygonal edge paths,
so this statement imposes no straight-segment replacement of those paths.
Loop erasure is supplied by Mathlib's path API.
-/

noncomputable section
open scoped ENNReal

namespace PositiveQMetric

/-- A connected finite graph has a simple route whose sum of realized edge
lengths is at most the sum over all edges. Repeated lattice edges are paid once. -/
theorem exists_graph_route_cost_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet]
    (hG : G.Connected) (cost : Sym2 V → ℝ≥0∞) (u v : V) :
    ∃ p : G.Walk u v, p.IsPath ∧
      (p.edges.map cost).sum ≤ ∑ e ∈ G.edgeFinset, cost e := by
  classical
  obtain ⟨p, hp⟩ := hG.exists_isPath u v
  refine ⟨p, hp, ?_⟩
  calc
    (p.edges.map cost).sum = ∑ e ∈ p.edges.toFinset, cost e := by
      exact (List.sum_toFinset _ hp.isTrail.edges_nodup).symm
    _ ≤ ∑ e ∈ G.edgeFinset, cost e := by
      apply Finset.sum_le_sum_of_subset
      intro e he
      exact G.mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he))

end PositiveQMetric

#print axioms PositiveQMetric.exists_graph_route_cost_le
