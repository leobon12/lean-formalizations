import LBMHigherDim.ConeLBM.Coupling.Main
import LBMHigherDim.ConeGMC.Cone

/-!
# Proposition L6.8 (the cone clock) with no input

CLBM3's `coneClock_of_gmc` gives Proposition L6.8 with exactly the type of its approved prototype `coneClock` from `ConeGMCInputs`, which
LBM-CONEGMC proves (`coneGMCInput_field`, ruling L58).
-/

namespace LBMHigherDim

/-- CLBM1's inputs of the cone clock, all proved (rulings L56, L58). -/
theorem coneClockInputs_proved : ConeClockInputs := coneClockInputs_of_gmc coneGMCInput_field

-- (LBM-FROZEN2, switch to the frozen layer: `LBMHigherDim.coneClock_proved` moved to `LBMHigherDim/Audit/Statements.lean`; they name frozen theorem anchors, which no library module sees)

end LBMHigherDim
