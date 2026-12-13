import LocalMeasureNonexistence.Shell.ScaleSystem
import LocalMeasureNonexistence.Shell.Transfer

/-!
# SH-COC, unconditional

`exists_scaleSystem` (probe l. 333–339) from `exists_scaleSystem_of` (P-LM-SH-COC) with SH-TRANS's landed `exists_shellTransfer`;
the term checked in `planning/drafts/P-LM-SH-COC/PlugCheck.lean`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal
open HigherDimLQGMetric
open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace LocalMeasureNonexistence.Shell

variable {d : ℕ}

/-- SH-COC (Lemma 2.1(iv) in scale-system form): iid marks `Z ∼ N(0,1)` and a whole-space LGF `H` with the cocycle (5). -/
theorem exists_scaleSystem (hd : 2 ≤ d) :
    ∃ (E : Type) (_ : MeasurableSpace E) (μ : Measure E) (_ : IsProbabilityMeasure μ) (Z : E → ℝ)
      (H : (ℤ → E) → DistRd d), Measurable Z ∧ μ.map Z = gaussianReal 0 1 ∧
      IsWholeSpaceLGF H (Measure.infinitePi fun _ : ℤ => μ) ∧
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℤ => μ),
        affineComp (Real.exp (-1)) 0 (H ω) = addConst (H (shiftZ ω)) (Z (ω 0)) := by
  exact exists_scaleSystem_of exists_shellTransfer hd

end LocalMeasureNonexistence.Shell
