import LFPPSmallDisorder.Defs.Cycle
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Interface definitions: `Defs/Hess` (packet P-LS-W0)

LS-HESS: the block matrix `σ ⊕_j G_j − t L ⊗ I_m`, `GOE_m` blocks from standard Gaussian coordinates, the standard Gaussian law on coordinates, and the eigenvalue count above a threshold on a subspace.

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

/-- `σ ⊕_j G_j − t L ⊗ I_m` on `Fin M × Fin m`. -/
def blockA (m M : ℕ) (σ t : ℝ) (G : Fin M → Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin M × Fin m) (Fin M × Fin m) ℝ :=
  Matrix.of fun x y => (if x.1 = y.1 then σ * G x.1 x.2 y.2 else 0)
    - (if x.2 = y.2 then t * cycleLap M x.1 y.1 else 0)

/-- `M` independent `GOE_m` blocks (off-diagonal variance `1/m`, diagonal `2/m`) from standard Gaussian coordinates. -/
def goeBlocks (m M : ℕ) (ζ : Fin M × Fin m × Fin m → ℝ) : Fin M → Matrix (Fin m) (Fin m) ℝ :=
  fun j => Matrix.of fun a b => (ζ (j, a, b) + ζ (j, b, a)) / Real.sqrt (2 * m)

/-- The standard Gaussian law on the coordinates. -/
def stdCoord (κ : Type) [Fintype κ] : Measure (κ → ℝ) := Measure.pi fun _ => gaussianReal 0 1

/-- The largest dimension of a subspace of `V` on which the quadratic form of `X` is `≥ thr |x|²`
(= number of eigenvalues `≥ thr` of the compression of `X` to `V`). -/
def edgeCountOn {κ : Type} [Fintype κ] (V : Submodule ℝ (κ → ℝ)) (X : Matrix κ κ ℝ) (thr : ℝ) : ℕ :=
  sSup {k : ℕ | ∃ W : Submodule ℝ (κ → ℝ), W ≤ V ∧ Module.finrank ℝ W = k ∧
    ∀ x ∈ W, thr * (x ⬝ᵥ x) ≤ x ⬝ᵥ X.mulVec x}

end LFPPSmallDisorder
