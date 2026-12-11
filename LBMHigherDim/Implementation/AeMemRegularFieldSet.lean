import LBMHigherDim.DMS.Lateral.Anchors

/-!
# Provider of the frozen theorem `ae_mem_regularFieldSet`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/AeMemRegularFieldSet.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.ae_mem_regularFieldSet_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/DMS.lean` by `planning/tools/gen_frozen.py`), proved by `LBMHigherDim.ae_mem_regularFieldSet'` (`LBMHigherDim.DMS.Lateral.Anchors`, LBM-DMS2 (L61)).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.ae_mem_regularFieldSet_impl` applied to the explicit binder names.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
variable {d : ℕ}

/-- **Lemma L5B.20(c)**: a whole-space LGF (any additive constant) and its spherical part are a.s. in `E`, and the spherical part
has zero sphere averages around `0`. -/
theorem ae_mem_regularFieldSet_impl {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistRd d} (hd : 2 ≤ d) (hh : IsWholeSpaceLGF h P) :
    ∀ᵐ ω ∂P, h ω ∈ regularFieldSet d ∧ GMCTilings.sphericalPart (h ω) ∈ regularFieldSet d ∧
      ∀ r : ℝ, 0 < r → sphereAvg (GMCTilings.sphericalPart (h ω)) r 0 = 0 :=
  by exact LBMHigherDim.ae_mem_regularFieldSet' hd hh

end LBMHigherDim
