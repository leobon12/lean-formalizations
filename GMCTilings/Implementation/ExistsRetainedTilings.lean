import GMCTilings.Spec.Anchors

/-!
# Provider of the frozen theorem `exists_retainedTilings`

Implementation module of the theorem anchor `GMCTilings/Frozen/ExistsRetainedTilings.lean` (packet GST-FROZEN). It declares
`GMCTilings.exists_retainedTilings_impl` with the frozen statement verbatim (copied from `GMCTilings/Prototype/Bridges.lean` by
`planning/tools/gen_frozen.py`), proved by `GMCTilings.exists_retainedTilings_proof` (`GMCTilings.Spec.Anchors`, GST-SPEC (GST-W5)). It imports library modules only, never the anchor.
Sealing (orchestrator): the anchor's body becomes `by exact GMCTilings.exists_retainedTilings_impl`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk
variable {d : ℕ}

/-- Bridges 1 and 2 of G9: retained Voronoi cells form a finite tiling sequence with the shape condition, after a shift of the index.
The configurations must be eventually nonempty (`hne`): without it the statement is false, with `S n = ∅` (GST-SA SA#10, GST-W5 W5#1;
provider `Voronoi.exists_retainedTilings'`). -/
theorem exists_retainedTilings_impl {D : Set (Euc d)} (hD : Bornology.IsBounded D) {S : ℕ → Set (Euc d)}
    (hS : HasLocalGeometry S) (hfin : ∀ n R, (S n ∩ Metric.ball 0 R).Finite) (hne : ∀ᶠ n in atTop, (S n).Nonempty) :
    ∃ (n₀ : ℕ) (G : ℕ → OrthogonalTiling d), IsTilingSequenceFor G D ∧ (∀ n, Finite (G n).V) ∧ ShapeCondition G ∧
      ∀ n, IsVoronoiPatch (S (n₀ + n)) (G n) :=
  by apply GMCTilings.exists_retainedTilings_proof <;> assumption

end GMCTilings
