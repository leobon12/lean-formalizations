import ChargeContinuity.A4Pin
import ChargeContinuity.SkelA

/-!
# Locality in the form used

`main : Skel.StA4 d K` is the step; `StA3` is not used. Parts: `A4Core.lean` (measurability for the Borel structure of lsc functions, clauses 0 and (c)), `A4Pin.lean` (clauses (a), (b), forms for the users).
-/

set_option autoImplicit false
noncomputable section
open PositiveQMetric

namespace ChargeContinuity.A4

/-- **`StA4`** -/
theorem main {d : ℕ} [NeZero d] (K : NoiseKernel d) : Skel.StA4 d K := fun _ _ _ _ _ hD =>
  ⟨fun P _ _ hg F hF => (ae_code_apply hD P hg).mono fun _ h => h F hF, fun S _ hc k _ _ hF hFU => Xk_local hD S hc k hF hFU,
    fun P _ _ hg _ _ hF hFU η z _ hr hη => pinned_local hD P hg hF hFU η z hr hη, fun P _ _ hg => ae_intDist_add hD P hg⟩

end ChargeContinuity.A4
