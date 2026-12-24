import ChargeContinuity.SkelRJoin1
import ChargeContinuity.SkelRJoin7
import ChargeContinuity.SkelB2

/-!
# Section 7 as a whole: `StR9` (Theorem 7.2) from the statements `StR1`, `StR2`, `StR2b`, `StR3`, `StR4`, `StR5`, `StR6` and `StP7`, `StB7`
-/

set_option autoImplicit false
noncomputable section

namespace ChargeContinuity.SkelR
open ChargeContinuity.Skel PositiveQMetric

variable {d : ℕ} [NeZero d]

/-- the clause of `StB7` used here is `StB7`(a) -/
theorem needB7a_of (hd : 2 ≤ d) (h : ∀ K, StB7 d K) : NeedB7a d := fun K χ D hD t s ht hs => by
  rw [abs_sub_comm, abs_sub_comm t s]; exact (h K hd χ D hD).1 t s ht hs

theorem stR9_all (hd : 2 ≤ d) (h7 : ∀ K, StB7 d K) (hP : ∀ K : NoiseKernel d, StP7 K) (h1 : StR1 d) (h2 : StR2 d) (h2b : StR2b d) (h3 : StR3 d) (h4 : StR4 d) (h5 : StR5 d) (h6 : StR6 d) : StR9 d :=
  stR9_of (needB7a_of hd h7) (fun K => (hP K).1) (fun K => (hP K).2) (stR8_of hd h1 h2 h2b h3 h4 h5 h6)

end ChargeContinuity.SkelR
