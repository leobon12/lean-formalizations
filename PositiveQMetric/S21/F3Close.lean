import PositiveQMetric.S20.S20CoreAssembly
import PositiveQMetric.S20.S20cBallMarks
import PositiveQMetric.S20.S20AnnularExport
import PositiveQMetric.S21.F3Tail
import PositiveQMetric.S21.T21R5R4FTransfer

/-!
# F3-Close: field 3's closing assembly

Pure assembly; no new mathematics.

* `s20_l1339_of_two`: Lemma 13.39 in local form (`S20NormalizedLocalDetourTemplateInput p`) from the
  two remaining inputs of its construction core: piece 1, `S20cObstacleClassInput p` (the compact
  obstacle class with the moduli event), and piece 5's residual, `S20cSupBorelInput p` (the Borel
  joint relation). The route is S20-CoreSplit's `s20L1339ACore_of_residuals` with the proved ball marks
  `s20cBallMarksInput_holds` (S20c-BallMarks), then route A's
  `s20NormalizedLocalDetourTemplateInput_of_core` (S20-L1339A).
* `t21r5_field3_of_two`: field 3 (`Asm6TransferCountField p`) from `0 < Q p` and the same two inputs,
  through F3-Tail's `t21r5r4f_tailFieldBands_of_inputs` with `familyLocal := s20Prop1342LocalExport_holds p`
  (S20-Annular) and R7-F3Final's `Interfaces.t21r5r4f_asm6TransferCountField_of_tailFieldBandsR4F`.

See `planning/reports/F3-Close.md`.
-/

set_option autoImplicit false
noncomputable section

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-- **F3-Close (1): Lemma 13.39 in local form from the two remaining core inputs.** -/
theorem s20_l1339_of_two (p : Parameters) (hObs : S20cObstacleClassInput p)
    (hSup : S20cSupBorelInput p) : S20NormalizedLocalDetourTemplateInput p :=
  s20NormalizedLocalDetourTemplateInput_of_core p
    (s20L1339ACore_of_residuals p hObs (s20cBallMarksInput_holds p) hSup)

/-- **F3-Close (2): field 3 (`transferCount`) from `0 < Q p` and the two remaining core inputs.** -/
theorem t21r5_field3_of_two (p : Parameters) (hQ : 0 < Q p) (hObs : S20cObstacleClassInput p)
    (hSup : S20cSupBorelInput p) : Asm6TransferCountField p :=
  Interfaces.t21r5r4f_asm6TransferCountField_of_tailFieldBandsR4F p
    (t21r5r4f_tailFieldBands_of_inputs p hQ ⟨s20_l1339_of_two p hObs hSup, s20Prop1342LocalExport_holds p⟩)

end PositiveQMetric

#print axioms PositiveQMetric.s20_l1339_of_two
#print axioms PositiveQMetric.t21r5_field3_of_two
