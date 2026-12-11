import PositiveQMetric.S01.OpenInputs14
import PositiveQMetric.S20.S20cModuli

/-!
# Recount 15: fields 1, 2 and 3 closed (orchestrator, 12-11)

Field 3 (`transferCount`) follows from `0 < Q p` alone (`s20mod_field3_holds`, S20c-Moduli, 3fe0ea754). Theorem 1.2 rests only on field 4's
open obligations of the C5 design listed below (O4 proved); the C7 redesign (in progress) will replace this list.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric LQGMetric.MetricGeometry S01

/-- **Recount 15: Theorem 1.2's remaining inputs, field by field.** -/
structure Theorem12OpenInputs15 (p : Parameters) : Prop where
  /-- Field 4, O1: Lemma 13.28. -/
  o1 : 0 < Q p → T18Lemma1328 p
  /-- Field 4, O2: the arm environment's marginal. -/
  o2 : 0 < Q p → T18F4O2 p
  /-- Field 4, O3: locality of the working predicate. -/
  o3 : 0 < Q p → T18F4O3 p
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

/-- Recount 15 gives recount 9 (cubical form). -/
theorem theorem12OpenInputs9Q_of_15 (p : Parameters) (h : Theorem12OpenInputs15 p) :
    Theorem12OpenInputs9Q p where
  prelimitCoreMoments := fun hQ => s01_prelimitCoreMomentsQ_of_Q_margin0 p hQ
  pairPredecessors := fun hQ =>
    s18_asm5PairPredecessorField_of_openObligations p hQ (h.o1 hQ) (h.o2 hQ) (h.o3 hQ) (t18F4_o4 p) (h.o5 hQ)
      (h.o9 hQ) (h.o11 hQ) (h.o12 hQ) (h.o13 hQ) (h.o15 hQ) (h.o16 hQ)
  transferCount := fun hQ => s20mod_field3_holds p hQ

/-- **Theorem 1.2 (the frozen conclusion, verbatim) from recount 13.** -/
theorem sv01_21_frozen_theorem12_open15 (p : Parameters)
    (hQ : 0 < STMTREC.upperExponent p) (h : Theorem12OpenInputs15 p) :
    type_of% (sv01_21_frozen_theorem12_open9Q p hQ (theorem12OpenInputs9Q_of_15 p h)) :=
  sv01_21_frozen_theorem12_open9Q p hQ (theorem12OpenInputs9Q_of_15 p h)

end PositiveQMetric

#print axioms PositiveQMetric.sv01_21_frozen_theorem12_open15
