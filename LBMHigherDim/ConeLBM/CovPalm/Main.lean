import LBMHigherDim.ConeLBM.CovPalm.Campbell
import LBMHigherDim.ConeLBM.CovPalm.Susp
import LBMHigherDim.ConeLBM.CovPalm.ConeIdent
import LBMHigherDim.ConeLBM.CovPalm.FieldSusp

/-!
# `CovPalmInput` and Theorem E from the cone-level suspension statements

* `covPalmInput_of_susp`: `CovPalmInput d` from `SuspFieldInput d`, `SuspFlowInput d`, `SuspIdentInput d` (the good pairs,
  `ae_brownSusp_goodM`, and the Campbell formula, `covCampbellInput`, are proved);
* `theoremE_of_susp`: **Theorem E** (the frozen statement) from the three;
* `covPalmInput_of_flow`, `theoremE_of_flow`: from `SuspFlowInput` alone (`suspFieldInput`, `suspIdentInput` are proved).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LBMHigherDim

universe u

variable {d : ℕ}

/-- **`CovPalmInput d`** from the three cone-level suspension statements. -/
theorem covPalmInput_of_susp (h1 : SuspFieldInput d) (h2 : SuspFlowInput d) (h3 : SuspIdentInput d) :
    CovPalmInput.{u} d :=
  covPalmInput_of covCampbellInput (covSuspInput_of h1 h2 h3)

-- (LBM-FROZEN2, switch to the frozen layer: `LBMHigherDim.theoremE_of_susp` moved to `LBMHigherDim/Audit/Statements.lean`; they name frozen theorem anchors, which no library module sees)

/-- **`CovPalmInput d`** from `SuspFlowInput d` alone. -/
theorem covPalmInput_of_flow (h2 : SuspFlowInput d) : CovPalmInput.{u} d :=
  covPalmInput_of_susp suspFieldInput h2 suspIdentInput

-- (LBM-FROZEN2, switch to the frozen layer: `LBMHigherDim.theoremE_of_flow` moved to `LBMHigherDim/Audit/Statements.lean`; they name frozen theorem anchors, which no library module sees)

end LBMHigherDim
