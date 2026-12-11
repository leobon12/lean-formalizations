import PositiveQMetric.S01.OpenInputs16
import PositiveQMetric.S18.C7Rev4

/-!
# Recount 17: Theorem 1.2 from Lemma 13.28's construction input alone (orchestrator, 12-11)

Fields 1, 2 and 3 are closed (recount 15). Field 4 (`pairPredecessors`) is now proved from the revision-4 list
`T18F4ObligationsC7d` (`S18/C7Rev4.lean`, 70e9ddefe), whose only field is Lemma 13.28's wall-certificate construction input
`O1CertSConstructInputAll`, through the real assembly `o16c7e_field` (record C7e; not "recount → field"). So Theorem 1.2
rests on exactly one named input.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric LQGMetric.MetricGeometry S01

/-- **Recount 17: Theorem 1.2's remaining input.** -/
structure Theorem12OpenInputs17 (p : Parameters) : Prop where
  /-- Lemma 13.28's construction input (wall certificates, uniformly in the level). -/
  o1 : O1CertSConstructInputAll p

/-- Recount 17 gives recount 9 (cubical form). -/
theorem theorem12OpenInputs9Q_of_17 (p : Parameters) (h : Theorem12OpenInputs17 p) :
    Theorem12OpenInputs9Q p where
  prelimitCoreMoments := fun hQ => s01_prelimitCoreMomentsQ_of_Q_margin0 p hQ
  pairPredecessors := fun hQ => o16c7e_field p hQ ⟨h.o1⟩
  transferCount := fun hQ => s20mod_field3_holds p hQ

/-- **Theorem 1.2 (the frozen conclusion, verbatim) from recount 17.** -/
theorem sv01_21_frozen_theorem12_open17 (p : Parameters)
    (hQ : 0 < STMTREC.upperExponent p) (h : Theorem12OpenInputs17 p) :
    type_of% (sv01_21_frozen_theorem12_open9Q p hQ (theorem12OpenInputs9Q_of_17 p h)) :=
  sv01_21_frozen_theorem12_open9Q p hQ (theorem12OpenInputs9Q_of_17 p h)

end PositiveQMetric

#print axioms PositiveQMetric.sv01_21_frozen_theorem12_open17
