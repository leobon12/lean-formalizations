import HigherDimLFPP.Frozen.Rd
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Interface definitions: `Defs/Periodic` (packet P-LS-W0)

The periodic `m`-component model: covariance, drift, the polynomial model, products of spheres, and the coefficients of `ξ(p) = h B_ε(2q − 2p)`.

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

/-- Covariance of the periodic `m`-component model: `Σ_j m h B(|u_j − w_j|²/m)`. -/
def perCov (m M : ℕ) (h : ℝ) (B : ℝ → ℝ) (u w : Fin M → Rd m) : ℝ :=
  ∑ j, (m : ℝ) * h * B (‖u j - w j‖ ^ 2 / m)

/-- SD (2.2): minus the periodic energy `(a/2h) Σ|u_{j+1} − u_j|² + (µ₀h/2) Σ|u_j|²`. -/
def perDrift (m M : ℕ) (h a μ0 : ℝ) (u : Fin M → Rd m) : ℝ :=
  -(a / (2 * h)) * ∑ j, ‖u (finRotate M j) - u j‖ ^ 2 - μ0 * h / 2 * ∑ j, ‖u j‖ ^ 2

/-- Covariance of the degree-`K` polynomial model with coefficients `c` (LS-HESS Lemma S3). -/
def polyCov (m M : ℕ) (c : ℕ → ℝ) (K : ℕ) (u w : Fin M → Rd m) : ℝ :=
  ∑ j, (m : ℝ) * ∑ k ∈ Finset.range (K + 1), c k * (inner ℝ (u j) (w j) / m) ^ k

/-- The product of spheres `Π_j {|u_j|² = q m}`. -/
def sphereProd (m M : ℕ) (q : ℝ) : Set (Fin M → Rd m) := {u | ∀ j, ‖u j‖ ^ 2 = q * m}

/-- LS-HESS Lemma S1: the coefficients of `ξ(p) = h B_ε(2q − 2p) = Σ_k c_k p^k`. -/
def xiCoeff (ε h q : ℝ) (k : ℕ) : ℝ :=
  h * Real.sqrt (Real.pi / 2) *
    ∫ u in ε ^ 2..1, u ^ (-(1 / 2 : ℝ)) * Real.exp (-q / u) * (u ^ k * (k.factorial : ℝ))⁻¹

end LFPPSmallDisorder
