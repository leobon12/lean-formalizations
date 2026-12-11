import LBMHigherDim.LBM.Main
import LBMHigherDim.LBM.Bridge.Main
import LBMHigherDim.GMC.Mart.Input

/-!
# Liouville Brownian motion for every subcritical γ in every dimension d ≥ 2, with no input

The two inputs of `lbm_exists_all_subcritical` are proved: `MartApproxInput` by LBM-GMC3 (`martApproxInput_of_subcritical`, ruling L50) and
`BridgeClockInput` (Theorem 5.15) by LBM-ASM2 (`bridgeClockInput`, ruling L51). Each target below has exactly the type of its statement prototype
in `LBMHigherDim/Prototype/TierA.lean` (blueprint L0, LBM-a (a1)–(a10)).
-/

universe u

namespace LBMHigherDim

/-- The inputs of `lbm_exists_all_subcritical`, all proved (rulings L50, L51). -/
theorem lbmAsmInputs : LBMAsmInputs.{u} where
  martApprox := fun _ _ hγ => martApproxInput_of_subcritical hγ
  bridgeClock := fun _ hd => bridgeClockInput hd

-- (LBM-FROZEN2, switch to the frozen layer: `LBMHigherDim.lbm_exists_all_subcritical_proved`, `LBMHigherDim.lbm_a1_proved`, `LBMHigherDim.lbm_a2_proved`, `LBMHigherDim.lbm_a3_proved`, `LBMHigherDim.lbm_a3_gs_proved`, `LBMHigherDim.lbm_a3_moll_proved`, `LBMHigherDim.lbm_a3_mart_proved`, `LBMHigherDim.lbm_a4_proved`, `LBMHigherDim.lbm_a5_proved`, `LBMHigherDim.lbm_a6_proved`, `LBMHigherDim.lbm_a7_proved`, `LBMHigherDim.lbm_a7_canonical_proved`, `LBMHigherDim.lbm_a8_proved`, `LBMHigherDim.lbm_a9_proved`, `LBMHigherDim.lbm_a10_proved` moved to `LBMHigherDim/Audit/Statements.lean`; they name frozen theorem anchors, which no library module sees)

end LBMHigherDim
