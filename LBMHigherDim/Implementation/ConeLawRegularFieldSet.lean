import LBMHigherDim.DMS.Lateral.Anchors

/-!
# Provider of the frozen theorem `coneLaw_regularFieldSet`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/ConeLawRegularFieldSet.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.coneLaw_regularFieldSet_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/DMS.lean` by `planning/tools/gen_frozen.py`), proved by `LBMHigherDim.coneLaw_regularFieldSet'` (`LBMHigherDim.DMS.Lateral.Anchors`, LBM-DMS2 (L61)).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.coneLaw_regularFieldSet_impl` applied to the explicit binder names.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
variable {d : ℕ}

/-- **Lemma L5B.20(d)**: the law of Definition 2.11's cone gives full measure to `E`. -/
theorem coneLaw_regularFieldSet_impl (hd : 2 ≤ d) (β : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ((GMCTilings.coneRadialLaw d κ).prod (GMCTilings.sphericalLaw d)).map (Copy.coneMap β) (regularFieldSet d)ᶜ = 0 :=
  by exact LBMHigherDim.coneLaw_regularFieldSet' hd β hκ

end LBMHigherDim
