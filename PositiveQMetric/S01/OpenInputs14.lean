import PositiveQMetric.S01.OpenInputs13
import PositiveQMetric.S20.S20AnnularExport
import PositiveQMetric.S18.O4BadL

/-!
# Recount 14: field 3 down to Lemma 13.39 (orchestrator, 12-11)

Field 3's `familyLocal` holds outright (`s20Prop1342LocalExport_holds`, S20-Annular, 8373a3f1f), so field 3 rests only on Lemma 13.39 in
local form. Field 4's O4 is proved (`t18F4_o4`, 2aa09dd30). Field 4's remaining obligations are those of the C5 design (several false as
typed, with proved corrections; the C6 redesign will replace this list).
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric LQGMetric.MetricGeometry S01

/-- **Recount 14: Theorem 1.2's remaining inputs, field by field.** -/
structure Theorem12OpenInputs14 (p : Parameters) : Prop where
  /-- Field 3: Lemma 13.39 in local form (its construction core rests on three named inputs, S20-CoreSplit). -/
  l1339 : 0 < Q p → S20NormalizedLocalDetourTemplateInput p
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

/-- Recount 14 gives recount 9 (cubical form). -/
theorem theorem12OpenInputs9Q_of_14 (p : Parameters) (h : Theorem12OpenInputs14 p) :
    Theorem12OpenInputs9Q p where
  prelimitCoreMoments := fun hQ => s01_prelimitCoreMomentsQ_of_Q_margin0 p hQ
  pairPredecessors := fun hQ =>
    s18_asm5PairPredecessorField_of_openObligations p hQ (h.o1 hQ) (h.o2 hQ) (h.o3 hQ) (t18F4_o4 p) (h.o5 hQ)
      (h.o9 hQ) (h.o11 hQ) (h.o12 hQ) (h.o13 hQ) (h.o15 hQ) (h.o16 hQ)
  transferCount := fun hQ =>
    Interfaces.t21r5r4f_asm6TransferCountField_of_tailFieldBandsR4F p
      (t21r5r4f_tailFieldBands_of_inputs p hQ ⟨h.l1339 hQ, s20Prop1342LocalExport_holds p⟩)

/-- **Theorem 1.2 (the frozen conclusion, verbatim) from recount 13.** -/
theorem sv01_21_frozen_theorem12_open14 (p : Parameters)
    (hQ : 0 < STMTREC.upperExponent p) (h : Theorem12OpenInputs14 p) :
    type_of% (sv01_21_frozen_theorem12_open9Q p hQ (theorem12OpenInputs9Q_of_14 p h)) :=
  sv01_21_frozen_theorem12_open9Q p hQ (theorem12OpenInputs9Q_of_14 p h)

end PositiveQMetric

#print axioms PositiveQMetric.sv01_21_frozen_theorem12_open14
