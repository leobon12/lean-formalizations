import GMCTilings.Clock.Anchors

/-!
# Provider of the frozen theorem `lbmClock_spec`

Implementation module of the theorem anchor `GMCTilings/Frozen/LbmClockSpec.lean` (packet GST-FROZEN). It declares
`GMCTilings.lbmClock_spec_impl` with the frozen statement verbatim (copied from `GMCTilings/Prototype/Statement.lean` by
`planning/tools/gen_frozen.py`), proved by `GMCTilings.lbmClock_spec_proof` (`GMCTilings.Clock.Anchors`, GST-W9). It imports library modules only, never the anchor.
Sealing (orchestrator): the anchor's body becomes `by exact GMCTilings.lbmClock_spec_impl`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
variable {d : ℕ}

/-- Lemma 5.1 and the identification of the clock (T1 Definition 1.P(c)): for a.e. cone field, from `0` the clock is a.s. continuous,
starts at `0`, is strictly increasing and tends to `∞`. -/
theorem lbmClock_spec_impl {γ : ℝ} (hγ : InRange d γ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistRd d} (H : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P) :
    ∀ᵐ ω ∂P, ∀ᵐ w ∂euclideanWienerLaw d,
      let F := clock (gmc (alpha d γ) (h ω)) w
      F 0 = 0 ∧ Continuous F ∧ StrictMono F ∧ Tendsto F atTop atTop :=
  by apply GMCTilings.lbmClock_spec_proof <;> assumption

end GMCTilings
