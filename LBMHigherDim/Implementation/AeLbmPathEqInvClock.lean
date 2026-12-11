import LBMHigherDim.TimeChange.Law

/-!
# Provider of the frozen theorem `ae_lbmPath_eq_invClock`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/AeLbmPathEqInvClock.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.ae_lbmPath_eq_invClock_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/LBM.lean` by `planning/tools/gen_frozen.py`), proved by `LBMHigherDim.ae_lbmPath_eq_invClock'` (`LBMHigherDim.TimeChange.Law`, LBM-TC (L35)).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.ae_lbmPath_eq_invClock_impl` applied to the explicit binder names.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk
variable {d : ℕ}

/-- On the defining set: the LBM path is `B_{C_t}` with the inverse of `pcafClock` (Definition L0.8(d) vs GST `lbmPath`). -/
theorem ae_lbmPath_eq_invClock_impl (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsKatoPB ν)
    (hinc : ∀ x, ∀ᵐ ω ∂(bm x), StrictMono (pcafClock ν ω) ∧ Tendsto (pcafClock ν ω) atTop (𝓝 ⊤)) (x : Euc d) :
    ∀ᵐ ω ∂(bm x), ∀ t, invClock (pcafClock ν) ω t ≠ ⊤ ∧
      (GMCTilings.lbmPath ν ω).path t = ω (invClock (pcafClock ν) ω t).toNNReal :=
  by exact LBMHigherDim.ae_lbmPath_eq_invClock' hd hν hinc x

end LBMHigherDim
