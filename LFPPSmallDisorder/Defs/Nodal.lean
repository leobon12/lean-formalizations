import LFPPSmallDisorder.Defs.Profile
import HigherDimLFPP.Frozen.Vg
import HigherDimLFPP.Frozen.Energy
import LQGDimension.Statement.Defs
import Mathlib.Data.EReal.Basic

/-!
# Interface definitions: `Defs/Nodal` (packet P-LS-W0)

SD §4–5, l. 881–890: the smooth nodal model and its expected supremum `S_ε`.

Definitions only, copied character for character from the "Wave 0" section of the plan probe
`planning/drafts/PLAN-LS/Probe.lean` (plan `planning/PACKETS-LS.md` §1; rulings LS1–LS12).
Every other packet imports this module and never redefines these names.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal

namespace LFPPSmallDisorder

open HigherDimLFPP (Rd Vg energy)
open LQGDimension (gaussianExpectedMax)

/-- SD l. 881–890: the smooth nodal model. -/
def nodalCov (m n : ℕ) (ε : ℝ) (f g : ℝ → Rd m) : ℝ :=
  ∑ j ∈ Finset.Ioo (0 : ℕ) (2 ^ n), (m : ℝ) * (2 : ℝ)⁻¹ ^ n *
    Beps ε (‖f ((j : ℝ) / 2 ^ n) - g ((j : ℝ) / 2 ^ n)‖ ^ 2 / m)

def Seps (m n : ℕ) (ε a : ℝ) : EReal :=
  ⨆ F : Finset (Vg (Rd m) n),
    ((gaussianExpectedMax F (fun f g => nodalCov m n ε (f : ℝ → Rd m) g)
      (fun f => -(a * energy (f : ℝ → Rd m))) : ℝ) : EReal)

end LFPPSmallDisorder
