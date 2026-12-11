import LBMHigherDim.Cone.TheoremC

/-!
# Provider of the frozen theorem `exists_isAlphaQuantumCone_even`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/ExistsIsAlphaQuantumConeEven.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.exists_isAlphaQuantumCone_even_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/TierC.lean` by `planning/tools/gen_frozen.py`), proved by `LBMHigherDim.exists_isAlphaQuantumCone_even'` (`LBMHigherDim.Cone.TheoremC`, LBM-CONE (L52)).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.exists_isAlphaQuantumCone_even_impl` applied to the explicit binder names.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)
variable {d : ℕ}

/-- Non-vacuity of the `β`-cone for every even `d ≥ 2` (Lemma L5.15/L5.16; GST `exists_isAlphaQuantumCone` for `d ≥ 3`). -/
theorem exists_isAlphaQuantumCone_even_impl (hd : Even d) (hd2 : 2 ≤ d) {β κ : ℝ} (hκ : 0 < κ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (h : Ω → DistRd d),
      GMCTilings.IsAlphaQuantumCone d β κ h P :=
  by exact LBMHigherDim.exists_isAlphaQuantumCone_even' hd hd2 hκ

end LBMHigherDim
