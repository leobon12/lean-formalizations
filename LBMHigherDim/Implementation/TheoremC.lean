import LBMHigherDim.Cone.TheoremC

/-!
# Provider of the frozen theorem `theoremC`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/TheoremC.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.theoremC_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/TierC.lean` by `planning/tools/gen_frozen.py`), proved by `LBMHigherDim.theoremC'` (`LBMHigherDim.Cone.TheoremC`, LBM-CONE (L52)).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.theoremC_impl` applied to the explicit binder names.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)
variable {d : ℕ}

/-- **Theorem C** (LBM-C): (C1) a.s. every first passage is attained; (C2)+(C3) `coneRadialLaw d κ` is the total-variation
limit on every `[T,∞)` of the first-passage recentrings, for every even `d ≥ 2` (`κ = Q − β`). -/
theorem theoremC_impl (hd : Even d) (hd2 : 2 ≤ d) {γ : ℝ} (hγ : Subcritical d γ) {β : ℝ} (hβ : β < GMCTilings.coupling d γ) :
    (∀ᵐ S ∂(GMCTilings.lgfRadialLaw d), ∀ b : ℝ, 0 < b →
      S (GMCTilings.firstPassage (GMCTilings.coupling d γ - β) S b) -
          (GMCTilings.coupling d γ - β) * GMCTilings.firstPassage (GMCTilings.coupling d γ - β) S b = -b ∧
        ∀ t < GMCTilings.firstPassage (GMCTilings.coupling d γ - β) S b, -b < S t - (GMCTilings.coupling d γ - β) * t) ∧
    IsProbabilityMeasure (GMCTilings.coneRadialLaw d (GMCTilings.coupling d γ - β)) ∧
    GMCTilings.IsFirstPassageLimit d (GMCTilings.coupling d γ - β) (GMCTilings.coneRadialLaw d (GMCTilings.coupling d γ - β)) :=
  by exact LBMHigherDim.theoremC' hd hd2 hγ hβ

end LBMHigherDim
