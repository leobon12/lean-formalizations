import PositiveQMetric.S21.MenuTransfer
import PositiveQMetric.S21.BinFields

/-!
# SV-21.6: the attachment input from a canonical-only contact class

Every competitor good contact lies in its region `V` (`S21GoodContact`), so by
`s21_attachment_mono` the attachment input for good contacts follows from S18's input
for **all points of `V`** — a statement about the canonical metric alone.
-/

set_option autoImplicit false
noncomputable section
open Set

namespace PositiveQMetric

/-- **SV-21.6's attachment input from the all-points (canonical-only) version.** -/
theorem s21_attachment_of_region {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (D E : Ω → ExtMetric (Space d)) (K V U : Set (Space d))
    (C : ℝ) (s : Ω → ℝ)
    (h : S18LocalCoreAttachmentInput P E U s (fun _ x => x ∈ V)) :
    S18LocalCoreAttachmentInput P E U s (fun ω x => S21GoodContact (D ω) (E ω) K V C x) :=
  s21_attachment_mono P E U s (fun _ _ hx => hx.1) h

end PositiveQMetric

#print axioms PositiveQMetric.s21_attachment_of_region
