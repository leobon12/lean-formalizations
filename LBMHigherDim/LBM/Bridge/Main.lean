import LBMHigherDim.LBM.Bridge.Approx
import LBMHigherDim.LBM.Bridge.Cont

/-!
# Theorem 5.15: the LBM clock along Brownian bridges (`BridgeClockInput d`, target (a10))

**`bridgeClockInput`**: for every `d ≥ 2`, `BridgeClockInput d` (blueprint L2, Theorem 5.15 (D1)–(D3) under Hypothesis
L2A.1), with the limsup clock `pcafClock` (ruling L16 (1)):
* (D1) `bridge_D1` (`Bridge/Approx.lean`);
* (D2) `bridge_D2` (`Bridge/Good.lean`);
* (D3) `bridge_D3` (`Bridge/Cont.lean`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory

namespace LBMHigherDim

open BridgeClock

variable {d : ℕ}

/-- **Theorem 5.15** (D1)–(D3) (blueprint L2, §Brownian bridges): `BridgeClockInput d` holds for every `d ≥ 2`. -/
theorem bridgeClockInput (hd : 2 ≤ d) : BridgeClockInput d := by
  intro ν hν t ht
  exact ⟨fun x y ϱs hc hpos hv hu η hη => bridge_D1 hd hν ht x y ϱs hc hpos hv hu hη,
    fun x y => bridge_D2 hd hν ht x y, fun Ψ => bridge_D3 hd hν ht Ψ⟩

end LBMHigherDim
