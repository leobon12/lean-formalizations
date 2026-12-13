import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Interface definitions: `Defs/Cycle` (packet P-LS-W0)

The `M`-cycle Laplacian and the resolvent functions of Route U (BAK normalization): `R`, `K = R⁻¹`, `Γ`, `Λ`, and the edge `𝖾(g)` of LS-HESS HD1.

Definitions only, copied character for character from the "Wave 0" section of the plan probe
`planning/drafts/PLAN-LS/Probe.lean` (plan `planning/PACKETS-LS.md` §1; rulings LS1–LS12).
Every other packet imports this module and never redefines these names.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set

namespace LFPPSmallDisorder

/-- The Laplacian of the `M`-cycle. -/
def cycleLap (M : ℕ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j => (if i = j then (2 : ℝ) else 0) - (if j = finRotate M i then 1 else 0)
    - (if i = finRotate M j then 1 else 0)

/-- SD (2.5): `R(v) = M⁻¹ tr (v + tL)⁻¹` (`t = a/h`). -/
def Rres (M : ℕ) (t v : ℝ) : ℝ :=
  (M : ℝ)⁻¹ * ((v • (1 : Matrix (Fin M) (Fin M) ℝ) + t • cycleLap M)⁻¹).trace

/-- SD (2.6): `K = R⁻¹` on `(0, ∞)`. -/
def Kres (M : ℕ) (t s : ℝ) : ℝ := sInf {v : ℝ | 0 < v ∧ Rres M t v ≤ s}

/-- `Γ(v) = M⁻¹ log det (v + tL)` (concave, `Γ' = R`). -/
def GamFn (M : ℕ) (t v : ℝ) : ℝ :=
  (M : ℝ)⁻¹ * Real.log (v • (1 : Matrix (Fin M) (Fin M) ℝ) + t • cycleLap M).det

/-- SD (2.6): `Λ(s) = s K(s) − Γ(K(s)) = min_w [s w − Γ(w)]`. -/
def LamFn (M : ℕ) (t s : ℝ) : ℝ := s * Kres M t s - GamFn M t (Kres M t s)

/-- LS-HESS HD1: the edge `𝖾(g) = inf_{v>0} [v + g R(v)]` (infimum over the subtype, ruling LS7). -/
def edgeFn (M : ℕ) (t g : ℝ) : ℝ := ⨅ v : Set.Ioi (0 : ℝ), (v : ℝ) + g * Rres M t v

end LFPPSmallDisorder
