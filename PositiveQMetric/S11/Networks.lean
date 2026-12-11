import PositiveQMetric.Metric.Length
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!+# Finite marked networks: combinatorial bounds

SV-11.21, in the proof of Lemma 12.9 (paper §12.4, pp. 44–45,
text lines 2392–2396). The handshaking calculation counts each abstract edge
once. Marked vertices of degree two are allowed and retained; distinct contact
labels need not designate distinct vertices.
-/

noncomputable section
open Finset
open scoped ENNReal

namespace PositiveQMetric
namespace S11

/-- SV-11.21: a reduced nontrivial marked tree has the stated vertex and edge
bounds. Only *unmarked* vertices are required to have degree at least three. -/
theorem reduced_marked_tree_bounds {V : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (marked : Finset V) (hmarked : ∀ v, v ∉ marked → 3 ≤ T.degree v) :
    Fintype.card V - marked.card ≤ marked.card - 2 ∧
      Fintype.card V ≤ 2 * marked.card - 2 ∧
      T.edgeFinset.card ≤ 2 * marked.card - 3 := by
  classical
  have hpos (v : V) : 1 ≤ T.degree v := by
    obtain ⟨w, hw⟩ := exists_ne v
    exact SimpleGraph.Reachable.degree_pos_left hw.symm (hT.connected v w)
  have hsum :
      marked.card + 3 * (Fintype.card V - marked.card) ≤ ∑ v, T.degree v := by
    have hlower :
        ∑ v : V, (if v ∈ marked then 1 else 3) ≤ ∑ v : V, T.degree v := by
      apply Finset.sum_le_sum
      intro v _
      split_ifs with hv
      · exact hpos v
      · exact hmarked v hv
    have heval : (∑ v : V, (if v ∈ marked then 1 else 3)) =
        marked.card + 3 * (Fintype.card V - marked.card) := by
      rw [Finset.sum_ite]
      simp [Finset.filter_not, Finset.card_sdiff, mul_comm]
    rwa [heval] at hlower
  have hcard : marked.card ≤ Fintype.card V := Finset.card_le_univ _
  have hedge := hT.card_edgeFinset
  have hshake := T.sum_degrees_eq_twice_card_edges
  have hn : 2 ≤ Fintype.card V := Fintype.one_lt_card
  omega

/-- SV-11.21: the distinct marked vertices are the image of the contact-label
map. Coincident labels therefore only improve the bounds. -/
theorem reduced_labelled_tree_bounds {V : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    {k : ℕ} (contact : Fin k → V)
    (hcontact : ∀ v, v ∉ Finset.univ.image contact → 3 ≤ T.degree v) :
    Fintype.card V - (Finset.univ.image contact).card ≤ k - 2 ∧
      Fintype.card V ≤ 2 * k - 2 ∧ T.edgeFinset.card ≤ 2 * k - 3 := by
  classical
  obtain ⟨hb, hv, he⟩ := reduced_marked_tree_bounds T hT _ hcontact
  have hm : (Finset.univ.image contact).card ≤ k := by
    simpa using Finset.card_image_le (s := Finset.univ) (f := contact)
  omega

/-- The complete finite list of bounded labelled abstract types. Geometric
edge realizations are intentionally absent from this finite combinatorial code. -/
abbrev BoundedMarkedNetworkType (k : ℕ) :=
  Σ n : Fin (2 * k - 1), SimpleGraph (Fin n.val) × (Fin k → Fin n.val)

/-- SV-11.21: bounded abstract adjacency and contact assignments form a finite
list, before imposing the tree/edge restrictions. -/
theorem finite_bounded_marked_network_types (k : ℕ) :
    Finite (BoundedMarkedNetworkType k) := by
  infer_instance

end S11
end PositiveQMetric
