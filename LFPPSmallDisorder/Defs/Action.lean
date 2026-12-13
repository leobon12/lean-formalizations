import HigherDimLFPP.Frozen.Rd
import LQGDimension.Statement.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Data.EReal.Operations

/-!
# Interface definitions: `Defs/Action` (packet P-LS-W0)

SD (1.21), LS-L2 §7 (route S1): pinned dyadic paths, the path covariance `X_{T,C}`, the kinetic term, the expected supremum of the action and the mean maximal action per unit time.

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

open HigherDimLFPP (Rd)
open LQGDimension (gaussianExpectedMax)

/-- Pinned dyadic piecewise-affine paths on `[0,T]`. -/
def DyPath (m : ℕ) (T : ℝ) : Set (ℝ → Rd m) :=
  {f | f 0 = 0 ∧ f T = 0 ∧ (∀ t, t ∉ Set.Icc 0 T → f t = 0) ∧ ∃ n : ℕ, ∀ k : ℕ, k < 2 ^ n →
    ∃ α β : Rd m, ∀ t ∈ Set.Icc (k * T / 2 ^ n) ((k + 1) * T / 2 ^ n), f t = t • α + β}

def pathCov (m : ℕ) (C : Rd m → ℝ) (T : ℝ) (f g : ℝ → Rd m) : ℝ := ∫ t in (0 : ℝ)..T, C (f t - g t)

def kinetic (m : ℕ) (a T : ℝ) (f : ℝ → Rd m) : ℝ := a / 2 * ∫ t in (0 : ℝ)..T, ‖deriv f t‖ ^ 2

/-- `E sup` over pinned paths of `X_{T,C}(f) − (a/2)∫|f'|²`, as a sup over finite families. -/
def actionSup (m : ℕ) (C : Rd m → ℝ) (a T : ℝ) : EReal :=
  ⨆ F : Finset (DyPath m T),
    ((gaussianExpectedMax F (fun f g => pathCov m C T (f : ℝ → Rd m) g)
      (fun f => -kinetic m a T (f : ℝ → Rd m)) : ℝ) : EReal)

/-- SD (1.21): the mean maximal action per unit time (sup form). -/
def meanMaxAction (m : ℕ) (a : ℝ) (C : Rd m → ℝ) : EReal :=
  ⨆ (T : ℝ) (_ : 0 < T), actionSup m C a T / (T : EReal)

end LFPPSmallDisorder
