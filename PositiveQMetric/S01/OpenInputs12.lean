import PositiveQMetric.S01.OpenInputs11
import PositiveQMetric.S18.T18NullMeasC4

/-!
# Recount 12: field 4's measurability discharged (orchestrator, 12-11)

`S18ShiftedCrossingNullMeas` is proved (`s18ShiftedCrossingNullMeas_holds`, F4-NullMeas), so Theorem 1.2 rests on two open inputs: field 3's
guarded tail and field 4's repaired record at T1's collar menus.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric LQGMetric.MetricGeometry S01

/-- **Recount 12: the remaining open inputs of Theorem 1.2** (fields 1 and 2 closed). -/
structure Theorem12OpenInputs12 (p : Parameters) : Prop where
  /-- Field 3: the guarded R4 tail (density of certified labels and the step clauses). -/
  transferTail : 0 < Q p → T21R5TailFieldBandsR4G p
  /-- Field 4: the repaired predecessor record at T1's collar menus. -/
  predecessorRecord : 0 < Q p → T12F4RecordData p

/-- Recount 12 gives recount 11. -/
theorem theorem12OpenInputs11_of_12 (p : Parameters) (h : Theorem12OpenInputs12 p) :
    Theorem12OpenInputs11 p where
  transferTail := h.transferTail
  predecessorRecord := h.predecessorRecord
  shiftedCrossingNullMeas := fun _ => s18ShiftedCrossingNullMeas_holds p

/-- **Theorem 1.2 (the frozen conclusion, verbatim) from recount 12's two open inputs.** -/
theorem sv01_21_frozen_theorem12_open12 (p : Parameters)
    (hQ : 0 < STMTREC.upperExponent p) (h : Theorem12OpenInputs12 p) :
    type_of% (sv01_21_frozen_theorem12_open11 p hQ (theorem12OpenInputs11_of_12 p h)) :=
  sv01_21_frozen_theorem12_open11 p hQ (theorem12OpenInputs11_of_12 p h)

end PositiveQMetric

#print axioms PositiveQMetric.sv01_21_frozen_theorem12_open12
