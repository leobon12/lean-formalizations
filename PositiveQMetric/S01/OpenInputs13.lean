import PositiveQMetric.S01.OpenInputs12
import PositiveQMetric.S21.F3Tail
import PositiveQMetric.S18.T18F4Obligations

/-!
# Recount 13: fields 3 and 4 as explicit lists (orchestrator, 12-11)

Field 3 rests on `T21R5F3Remaining` (two fields: Lemma 13.39 in local form; Proposition 13.42 at labels with the plateau bound and
the locality of the construction events; F3-Tail, 5afdea00e). Field 4 rests on its eleven open obligations of QAUDIT-9 §I10 (O6, O7, O8, O10,
O14 proved; R8-F4Final, f9383e2bc). Several are false as typed (O2, O3, O5) and have proved corrected forms; the gate pass replaces them. Fields 1 and 2 are closed.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric LQGMetric.MetricGeometry S01

/-- **Recount 13: Theorem 1.2's remaining inputs, field by field.** -/
structure Theorem12OpenInputs13 (p : Parameters) : Prop where
  /-- Field 3: the two remaining inputs (`T21R5F3Remaining`). -/
  field3 : 0 < Q p → T21R5F3Remaining p
  /-- Field 4, O1: Lemma 13.28. -/
  o1 : 0 < Q p → T18Lemma1328 p
  /-- Field 4, O2: the arm environment's marginal. -/
  o2 : 0 < Q p → T18F4O2 p
  /-- Field 4, O3: locality of the working predicate. -/
  o3 : 0 < Q p → T18F4O3 p
  /-- Field 4, O4: the bad-label bound for a local working predicate. -/
  o4 : 0 < Q p → T18F4O4 p
  /-- Field 4, O5: the arms (`harms`). -/
  o5 : 0 < Q p → T18F4O5 p
  /-- Field 4, O9: the chain event (density form). -/
  o9 : 0 < Q p → T18F4O9 p
  /-- Field 4, O11: survivor outputs in event 4. -/
  o11 : 0 < Q p → T18F4O11 p
  /-- Field 4, O12: the span fields. -/
  o12 : 0 < Q p → T18F4O12 p
  /-- Field 4, O13: the core builder. -/
  o13 : 0 < Q p → T18F4O13 p
  /-- Field 4, O15: the common event's bound. -/
  o15 : 0 < Q p → T18F4O15 p
  /-- Field 4, O16: the record's assembly. -/
  o16 : 0 < Q p → T18F4O16 p

/-- Recount 13 gives recount 9 (cubical form). -/
theorem theorem12OpenInputs9Q_of_13 (p : Parameters) (h : Theorem12OpenInputs13 p) :
    Theorem12OpenInputs9Q p where
  prelimitCoreMoments := fun hQ => s01_prelimitCoreMomentsQ_of_Q_margin0 p hQ
  pairPredecessors := fun hQ =>
    s18_asm5PairPredecessorField_of_openObligations p hQ (h.o1 hQ) (h.o2 hQ) (h.o3 hQ) (h.o4 hQ) (h.o5 hQ)
      (h.o9 hQ) (h.o11 hQ) (h.o12 hQ) (h.o13 hQ) (h.o15 hQ) (h.o16 hQ)
  transferCount := fun hQ =>
    Interfaces.t21r5r4f_asm6TransferCountField_of_tailFieldBandsR4F p
      (t21r5r4f_tailFieldBands_of_inputs p hQ (h.field3 hQ))

/-- **Theorem 1.2 (the frozen conclusion, verbatim) from recount 13.** -/
theorem sv01_21_frozen_theorem12_open13 (p : Parameters)
    (hQ : 0 < STMTREC.upperExponent p) (h : Theorem12OpenInputs13 p) :
    type_of% (sv01_21_frozen_theorem12_open9Q p hQ (theorem12OpenInputs9Q_of_13 p h)) :=
  sv01_21_frozen_theorem12_open9Q p hQ (theorem12OpenInputs9Q_of_13 p h)

end PositiveQMetric

#print axioms PositiveQMetric.sv01_21_frozen_theorem12_open13
