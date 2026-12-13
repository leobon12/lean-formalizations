import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Interface definitions: `Defs/Guerra` (packet P-LS-W0)

Finite-index Guerra interpolation: nested averages, weighted log-sum-exp, and the configuration quadratic forms on the `M`-cycle.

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

/-- One nested-average step: `f ↦ (y ↦ m⁻¹ log E exp (m f(y + Y)))`, `Y ~ N(0, Γ)`; `E f(y + Y)` if `m = 0`. -/
def nestStep {ι : Type} [Fintype ι] [DecidableEq ι] (mm : ℝ) (Γ : Matrix ι ι ℝ)
    (f : EuclideanSpace ℝ ι → ℝ) (y : EuclideanSpace ℝ ι) : ℝ :=
  if mm = 0 then ∫ z, f (y + z) ∂(multivariateGaussian 0 Γ)
  else mm⁻¹ * Real.log (∫ z, Real.exp (mm * f (y + z)) ∂(multivariateGaussian 0 Γ))

/-- The nested functional of a list of levels (outermost first). -/
def nestList {ι : Type} [Fintype ι] [DecidableEq ι] :
    List (ℝ × Matrix ι ι ℝ) → (EuclideanSpace ℝ ι → ℝ) → EuclideanSpace ℝ ι → ℝ
  | [], f => f
  | p :: L, f => nestStep p.1 p.2 (nestList L f)

/-- `log Σ_i w_i e^{x_i}`. -/
def logSumExpW {ι : Type} [Fintype ι] (w : ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  Real.log (∑ i, w i * Real.exp (x i))

/-- `|v|²` and `⟨v, (µ' + tL) v⟩` for a configuration `v : Fin M → Fin n → ℝ` (`n` components per site). -/
def sqCfg {M n : ℕ} (v : Fin M → Fin n → ℝ) : ℝ := ∑ a, ∑ c, v a c ^ 2

def quadCyc (M : ℕ) {n : ℕ} (t μ' : ℝ) (v : Fin M → Fin n → ℝ) : ℝ :=
  μ' * sqCfg v + t * ∑ a, ∑ c, (v (finRotate M a) c - v a c) ^ 2

end LFPPSmallDisorder
