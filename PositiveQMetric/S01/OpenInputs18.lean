import PositiveQMetric.S01.OpenInputs17
import PositiveQMetric.S18.C7Clk
import PositiveQMetric.S18.O1FinalClkDens

/-!
# Recount 18: Theorem 1.2 from the construction's insertion room and the witnesses (orchestrator, 12-11)

Fields 1–3 are closed (recount 15). Field 4 follows from Lemma 13.28's certificate input restricted to box records with
`ℓp ≤ Hm` (`o16c7e_field_clk`, `S18/C7Clk.lean`), and that restricted input follows from two named inputs
(`o1final_holds_clk_D`, `S18/O1FinalClkDens.lean`): the construction's insertion room at such records
(`O1PersCoreInputClk`) and Lemma 13.30's witnesses in unit finite-menu form for every shift (`O1FinalWitInput`).
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric LQGMetric.MetricGeometry S01

/-- **Recount 18: Theorem 1.2's remaining inputs.** -/
structure Theorem12OpenInputs18 (p : Parameters) : Prop where
  /-- The construction's certificate carries Lemma 13.23's insertion datum, at records with `ℓp ≤ Hm`. -/
  core : O1PersCoreInputClk p
  /-- Lemma 13.30's witnesses in unit finite-menu form, for every shift. -/
  wit : O1FinalWitInput p

/-- Recount 18 gives recount 9 (cubical form). -/
theorem theorem12OpenInputs9Q_of_18 (p : Parameters) (h : Theorem12OpenInputs18 p) :
    Theorem12OpenInputs9Q p where
  prelimitCoreMoments := fun hQ => s01_prelimitCoreMomentsQ_of_Q_margin0 p hQ
  pairPredecessors := fun hQ => o16c7e_field_clk p hQ (o1final_holds_clk_D p h.core h.wit)
  transferCount := fun hQ => s20mod_field3_holds p hQ

/-- **Theorem 1.2 (the frozen conclusion, verbatim) from recount 18.** -/
theorem sv01_21_frozen_theorem12_open18 (p : Parameters)
    (hQ : 0 < STMTREC.upperExponent p) (h : Theorem12OpenInputs18 p) :
    type_of% (sv01_21_frozen_theorem12_open9Q p hQ (theorem12OpenInputs9Q_of_18 p h)) :=
  sv01_21_frozen_theorem12_open9Q p hQ (theorem12OpenInputs9Q_of_18 p h)

end PositiveQMetric

#print axioms PositiveQMetric.sv01_21_frozen_theorem12_open18
