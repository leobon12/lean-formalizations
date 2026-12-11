import LBMHigherDim.ConeLBM.CovPalm.Main
import LBMHigherDim.ConeLBM.CovPalm.Flow

/-!
# Theorem E with no named input

`CovPalmInput d` holds for every `d` (`covPalmInput`: the good pairs, the Campbell formula and the suspension for
`covGMC α δ` along a sequence `δ` of Lemma L6.5 (c)), so LBM-CLBM4's `theoremE_of_covPalm` with LBM-CONEGMC/CLBM3's
`coneClockInputs_proved` gives **Theorem E** with exactly the frozen statement (`theoremE_proved`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LBMHigherDim

universe u

/-- **`CovPalmInput d`** (Propositions L6.11, L6.14 (a) for `covGMC`), for every `d`. -/
theorem covPalmInput (d : ℕ) : CovPalmInput.{u} d := covPalmInput_of_flow suspFlowInput

-- (LBM-FROZEN2, switch to the frozen layer: `LBMHigherDim.theoremE_proved` moved to `LBMHigherDim/Audit/Statements.lean`; they name frozen theorem anchors, which no library module sees)

end LBMHigherDim
