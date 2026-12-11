import PositiveQMetric.S01.OpenInputs15
import PositiveQMetric.S18.C7Rev3
import PositiveQMetric.S18.EscC7

/-!
# Recount 16: field 4 on the corrected C7 list (orchestrator, 12-11)

Fields 1, 2 and 3 are closed (recount 15). Field 4 (`pairPredecessors`) now comes from the corrected C7 list
`T18F4ObligationsC7b` (`S18/C7Rev3.lean`, QAUDIT-9 §K‴, ruling Q68) through
`s18_asm5PairPredecessorField_of_obligationsC7b`. Of that list's four open fields, the escape shell is proved
(`escC7_holds`, `S18/EscC7.lean`), so Theorem 1.2 rests on exactly the three named inputs below.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric LQGMetric.MetricGeometry S01

/-- **Recount 16: Theorem 1.2's remaining inputs.** -/
structure Theorem12OpenInputs16 (p : Parameters) : Prop where
  /-- Lemma 13.28's construction input (wall certificates; being proved in three parts). -/
  o1 : O1CertSConstructInputAll p
  /-- O13C7b: the C7 core builder. -/
  o13 : T18F4O13C7b p
  /-- O16C7b: the record's assembly. -/
  o16 : T18F4O16C7b p

/-- Recount 16 gives field 4's corrected C7 list (the escape shell is proved). -/
theorem t18F4ObligationsC7b_of_open16 (p : Parameters) (h : Theorem12OpenInputs16 p) :
    T18F4ObligationsC7b p :=
  ⟨h.o1, escC7_holds p, h.o13, h.o16⟩

/-- Recount 16 gives recount 9 (cubical form). -/
theorem theorem12OpenInputs9Q_of_16 (p : Parameters) (h : Theorem12OpenInputs16 p) :
    Theorem12OpenInputs9Q p where
  prelimitCoreMoments := fun hQ => s01_prelimitCoreMomentsQ_of_Q_margin0 p hQ
  pairPredecessors := fun hQ =>
    s18_asm5PairPredecessorField_of_obligationsC7b p hQ (t18F4ObligationsC7b_of_open16 p h)
  transferCount := fun hQ => s20mod_field3_holds p hQ

/-- **Theorem 1.2 (the frozen conclusion, verbatim) from recount 16.** -/
theorem sv01_21_frozen_theorem12_open16 (p : Parameters)
    (hQ : 0 < STMTREC.upperExponent p) (h : Theorem12OpenInputs16 p) :
    type_of% (sv01_21_frozen_theorem12_open9Q p hQ (theorem12OpenInputs9Q_of_16 p h)) :=
  sv01_21_frozen_theorem12_open9Q p hQ (theorem12OpenInputs9Q_of_16 p h)

end PositiveQMetric

#print axioms PositiveQMetric.sv01_21_frozen_theorem12_open16
