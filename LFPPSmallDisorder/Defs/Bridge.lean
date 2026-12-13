import HigherDimLQGMetric.Frozen.TestRd
import HigherDimLQGMetric.Frozen.DistRd
import HigherDimLQGMetric.Frozen.NormLGFLaw
import HigherDimLQGMetric.Frozen.TestAffinePull
import HigherDimLQGMetric.LGF.Exists
import HigherDimLFPP.Frozen.WN
import HigherDimLFPP.Frozen.IsWhiteNoise
import LQGDimension.Existence.AssemblyAux1

/-!
# Interface definitions: `Defs/Bridge` (packet P-LS-W0)

SD (1.2): the mollified field, and white-noise couplings of SD's normalized field.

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
open HigherDimLQGMetric (TestRd DistRd normLGFLaw testAffinePull)

/-- SD (1.2): `h*_ε(x) = ε^{-d} ⟨h, φ((x − ·)/ε)⟩`, the frozen expression. -/
def sdField {d : ℕ} (φ : TestRd d) (ε : ℝ) (h : DistRd d) (x : Rd d) : ℝ :=
  (ε ^ d)⁻¹ * h (testAffinePull (-ε) x φ)

/-- A white-noise coupling of SD's normalized field: the law of `hn` is `normLGFLaw d`, and on mean-zero test
functions `hn` is the white-noise integral of the host Gram vector (`HigherDimLQGMetric.exists_wn_realization`). -/
def IsSDCoupling (d : ℕ) (W : HigherDimLFPP.WN d → (ℕ → ℝ) → ℝ) (hn : (ℕ → ℝ) → DistRd d) : Prop :=
  HigherDimLFPP.IsWhiteNoise LQGDimension.ExistAsm.stdP W ∧ Measurable hn ∧
    Measure.map hn LQGDimension.ExistAsm.stdP = normLGFLaw d ∧
    ∀ φ : TestRd d, ∫ x : Rd d, φ x = 0 →
      (fun ω => hn ω φ) =ᵐ[LQGDimension.ExistAsm.stdP]
        W (HigherDimLQGMetric.gramVec (HigherDimLQGMetric.subTheta φ))

end LFPPSmallDisorder
