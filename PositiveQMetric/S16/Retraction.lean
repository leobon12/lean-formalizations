import PositiveQMetric.Appendix.B23

/-!
# SV-16.7: ambient retraction onto a finite topological tree

Lemma 13.18, paper p. 67, text lines 3594–3599. A finite tree means the
literal finite-edge realization in Appendix B.3, rather than a finite graph
with possible cycles. The statement also holds in normal Hausdorff spaces.
-/

namespace PositiveQMetric

/-- SV-16.7: the ambient retraction of Lemma 13.18. -/
theorem exists_ambient_tree_retraction {X : Type*} [TopologicalSpace X]
    [NormalSpace X] [T2Space X] (T : Set X) (hT : Appendix.IsFiniteTopologicalTree T) :
    ∃ π : C(X, T), ∀ t : T, π t = t :=
  Appendix.finiteTree_retraction T hT

end PositiveQMetric
