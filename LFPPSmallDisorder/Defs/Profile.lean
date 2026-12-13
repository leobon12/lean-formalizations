import HigherDimLFPP.Frozen.Rd
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Convex.Function

/-!
# Interface definitions: `Defs/Profile` (packet P-LS-W0)

SD (1.8), (1.20), (2.16): `C∞`, the heat-line profile `B_ε`, `B_ε''`, the compact mixture class, the trial functions of SD Proposition 2.1, and `C_ε(x) = B_ε(|x|²)`.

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

/-- `C∞ = 3 π^{2/3} / 2^{7/3}` (SD (1.8)). -/
def Cinf : ℝ := 3 * Real.pi ^ (2 / 3 : ℝ) / 2 ^ (7 / 3 : ℝ)

/-- SD (1.20): `B_ε(s) = √(π/2) ∫_{ε²}^1 u^{-1/2} e^{-s/(2u)} du`, for all real `s`. -/
def Beps (ε s : ℝ) : ℝ :=
  Real.sqrt (Real.pi / 2) * ∫ u in ε ^ 2..1, u ^ (-(1 / 2 : ℝ)) * Real.exp (-s / (2 * u))

/-- SD (2.16): `B_ε''(s) = (√(π/2)/4) ∫_{ε²}^1 u^{-5/2} e^{-s/(2u)} du`. -/
def Bpp (ε s : ℝ) : ℝ :=
  Real.sqrt (Real.pi / 2) / 4 * ∫ u in ε ^ 2..1, u ^ (-(5 / 2 : ℝ)) * Real.exp (-s / (2 * u))

/-- The compact mixture class (RU:U0): `B(s) = ∫ e^{-sλ} ν(dλ)` for all real `s`, `ν` finite on `[0, L]`.
Such `B` is entire, convex on all of `ℝ`, completely monotone on `[0, ∞)`. -/
def IsCompactMixture (B : ℝ → ℝ) : Prop :=
  ∃ (ν : Measure ℝ) (L : ℝ), IsFiniteMeasure ν ∧ ν (Set.Icc 0 L)ᶜ = 0 ∧
    ∀ s : ℝ, B s = ∫ l, Real.exp (-s * l) ∂ν

/-- The trial functions of SD Proposition 2.1 (extended to a `C¹` function on `ℝ`). -/
structure IsTrialH (H : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 1 H
  mono : MonotoneOn H (Set.Ici 0)
  concave : ConcaveOn ℝ (Set.Ici 0) H
  pos : 0 < H 0
  slope : ∃ l : ℝ, 0 < l ∧ ∀ z ∈ Set.Ici (0 : ℝ), l ≤ deriv H z

/-- SD (1.20): `C_ε(x) = B_ε(|x|²)` on `ℝ^m`. -/
def heatLineCov (m : ℕ) (ε : ℝ) (x : Rd m) : ℝ := Beps ε (‖x‖ ^ 2)

end LFPPSmallDisorder
