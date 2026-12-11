import LBMHigherDim.DMS.Lateral.Anchors

/-!
# Provider of the frozen theorem `regularFieldSet_spec`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/RegularFieldSetSpec.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.regularFieldSet_spec_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/DMS.lean` by `planning/tools/gen_frozen.py`), proved by `LBMHigherDim.regularFieldSet_spec'` (`LBMHigherDim.DMS.Lateral.Anchors`, LBM-DMS2 (L61)).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.regularFieldSet_spec_impl` applied to the explicit binder names.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
variable {d : ℕ}

/-- **Lemma L5B.20(a)**: `E` is a Borel linear subspace; on `E` the radial profile is the limit, continuous, and `conePath β`
agrees with a Borel map `T_β`. -/
theorem regularFieldSet_spec_impl (hd : 2 ≤ d) (β : ℝ) :
    MeasurableSet (regularFieldSet d) ∧
    (∀ g ∈ regularFieldSet d, ∀ g' ∈ regularFieldSet d, g + g' ∈ regularFieldSet d) ∧
    (∀ g ∈ regularFieldSet d, ∀ c : ℝ, c • g ∈ regularFieldSet d) ∧
    (∀ g ∈ regularFieldSet d, (∀ r : ℝ, 0 < r → Tendsto (fun n => Copy.sphereAvgSeq g r 0 n) atTop (𝓝 (sphereAvg g r 0))) ∧
      ContinuousOn (fun r => sphereAvg g r 0) (Set.Ioi 0) ∧ Continuous (GMCTilings.radialProfile g)) ∧
    ∃ T : DistRd d → C(ℝ, ℝ), Measurable T ∧ ∀ g ∈ regularFieldSet d, T g = GMCTilings.conePath β g :=
  by exact LBMHigherDim.regularFieldSet_spec' hd β

end LBMHigherDim
