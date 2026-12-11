import LBMHigherDim.DMS.Lateral.Anchors

/-!
# Provider of the frozen theorem `radialDist_add_mem_regularFieldSet`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/RadialDistAddMemRegularFieldSet.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.radialDist_add_mem_regularFieldSet_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/DMS.lean` by `planning/tools/gen_frozen.py`), proved by `LBMHigherDim.radialDist_add_mem_regularFieldSet'` (`LBMHigherDim.DMS.Lateral.Anchors`, LBM-DMS2 (L61)).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.radialDist_add_mem_regularFieldSet_impl` applied to the explicit binder names.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
variable {d : ℕ}

/-- **Lemma L5B.20(b)**: adding a radial `𝖵^β[ω]` with `ω` sublinear keeps a field in `E`, and its sphere averages add. -/
theorem radialDist_add_mem_regularFieldSet_impl (hd : 2 ≤ d) (β : ℝ) {ω : C(ℝ, ℝ)} (hω : IsSublinearPath ω)
    {g : DistRd d} (hg : g ∈ regularFieldSet d) :
    Copy.radialDist β ω + g ∈ regularFieldSet d ∧ ∀ r : ℝ, 0 < r →
      sphereAvg (Copy.radialDist β ω + g) r 0 = ω (-Real.log r) - β * Real.log r + sphereAvg g r 0 :=
  by exact LBMHigherDim.radialDist_add_mem_regularFieldSet' hd β hω hg

end LBMHigherDim
