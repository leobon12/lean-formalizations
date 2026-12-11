import GMCTilings.Spec.Anchors

/-!
# Provider of the frozen theorem `aemeasurable_firstPassageShift`

Implementation module of the theorem anchor `GMCTilings/Frozen/AemeasurableFirstPassageShift.lean` (packet GST-FROZEN). It declares
`GMCTilings.aemeasurable_firstPassageShift_impl` with the frozen statement verbatim (copied from `GMCTilings/Prototype/Statement.lean` by
`planning/tools/gen_frozen.py`), proved by `GMCTilings.aemeasurable_firstPassageShift_proof` (`GMCTilings.Spec.Anchors`, GST-SPEC (GST-W2)). It imports library modules only, never the anchor.
Sealing (orchestrator): the anchor's body becomes `by exact GMCTilings.aemeasurable_firstPassageShift_impl`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
variable {d : ℕ}

/-- F′ (GST-SA SA#08): the first-passage recentring is a.e. measurable, so `firstPassageLaw d κ b` is a genuine push-forward and not a
Dirac junk value (T2 Lemma 2.J(b); T2C "Level averages"). -/
theorem aemeasurable_firstPassageShift_impl (hd : 3 ≤ d) {κ : ℝ} (hκ : 0 < κ) (b : ℝ) :
    AEMeasurable (fun S : C(ℝ, ℝ) => pathShift (firstPassage κ S b) S) (lgfRadialLaw d) :=
  by apply GMCTilings.aemeasurable_firstPassageShift_proof <;> assumption

end GMCTilings
