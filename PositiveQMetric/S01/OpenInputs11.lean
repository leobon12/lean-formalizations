import PositiveQMetric.S01.OpenInputs10
import PositiveQMetric.S08.Prop82CubeExtMargin0Field2

/-!
# Recount 11: field 2 closed (orchestrator, 12-11)

Field 2 (`T131MPrelimitCoreMomentsQ`) is proved from `0 < Q p` alone (`s01_prelimitCoreMomentsQ_of_Q_margin0`, P2b0-Margin0,
e327285d8), so Theorem 1.2 rests on three open inputs: field 3's guarded tail, field 4's repaired record at T1's collar menus, and the
null-measurability of field 4's shifted crossing event.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric LQGMetric.MetricGeometry S01

/-- **Recount 11: the remaining open inputs of Theorem 1.2** (field 2 closed). -/
structure Theorem12OpenInputs11 (p : Parameters) : Prop where
  /-- Field 3: the guarded R4 tail (density of certified labels and the step clauses). -/
  transferTail : 0 < Q p → T21R5TailFieldBandsR4G p
  /-- Field 4: the repaired predecessor record at T1's collar menus. -/
  predecessorRecord : 0 < Q p → T12F4RecordData p
  /-- Field 4: null-measurability of the shifted middle-shell crossing event. -/
  shiftedCrossingNullMeas : 0 < Q p → S18ShiftedCrossingNullMeas p

/-- Recount 11 gives recount 9 (cubical form), with field 2 discharged by `s01_prelimitCoreMomentsQ_of_Q_margin0`. -/
theorem theorem12OpenInputs9Q_of_11 (p : Parameters) (h : Theorem12OpenInputs11 p) :
    Theorem12OpenInputs9Q p where
  prelimitCoreMoments := fun hQ => s01_prelimitCoreMomentsQ_of_Q_margin0 p hQ
  pairPredecessors := fun hQ =>
    s18_asm5PairPredecessorField_of_pathMenusPdC4 p (h.shiftedCrossingNullMeas hQ)
      (I13CanonicalBoundedBallsInput_holdsA (t18pdbc_xferA p hQ))
      (S15.t13acm_pairCor139A p (t18pdbc_xferA p hQ) (s09_uniformEstimates_holds p hQ))
      (t08gaPt₁ p) (t08gaPt₂ p) (t08gaU₁ p) (t08gaU₂ p) (t08ga_hmenu p hQ) (h.predecessorRecord hQ)
  transferCount := fun hQ => t21r5r4g_asm6TransferCountField_of_tailFieldBandsR4G p (h.transferTail hQ)

/-- **Theorem 1.2 (the frozen conclusion, verbatim) from recount 11's three open inputs.** -/
theorem sv01_21_frozen_theorem12_open11 (p : Parameters)
    (hQ : 0 < STMTREC.upperExponent p) (h : Theorem12OpenInputs11 p) :
    type_of% (sv01_21_frozen_theorem12_open9Q p hQ (theorem12OpenInputs9Q_of_11 p h)) :=
  sv01_21_frozen_theorem12_open9Q p hQ (theorem12OpenInputs9Q_of_11 p h)

end PositiveQMetric

#print axioms PositiveQMetric.sv01_21_frozen_theorem12_open11
