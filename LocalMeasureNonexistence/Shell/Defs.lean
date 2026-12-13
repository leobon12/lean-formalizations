import LocalMeasureNonexistence.Defs.Basic
import HigherDimLFPP.Frozen.BandVec
import HigherDimLQGMetric.LGF.Density
import ConformalDimension.Field.Residual
import MinkowskiContent.Field.Defs

/-!
# DEF-SHELL: the shell definitions (packet P-LM-DEFS; consumed by SH-BAND, SH-TRANS, SH-COC only)

LM: `source/higher-dimensional-local-measure-nonexistence.pdf`, (7)–(8) (l. 101–105: the shells `F_n` as bands of the white
noise), l. 169–182 (the representative `H = X + Y` on a white noise).

Copied verbatim from section DEF-SHELL of the normative probe `planning/drafts/PLAN-LM/Probe.lean` (l. 163–172; namespace
`LocalMeasureNonexistence` instead of `LocalMeasureNonexistence.Plan`). Definitions only. The two library objects with junk
branches (`bandVec` if not L², `coarsePt` if not a white noise) appear only here; every consumer assumes `IsWhiteNoise`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal
open HigherDimLQGMetric
open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace LocalMeasureNonexistence

variable {d : ℕ}

/-- The white-noise vector of the shell `F_n(y)`: band `(e^{-n-1}, e^{-n})` of `κ₀` at the point `e^{-n} y`
(LM (7)–(8): `F_n(e^n x)` is the band `(e^{-n-1}, e^{-n})` at `x`). -/
def shellVec (d : ℕ) (n : ℤ) (x : Rd d) : WN d :=
  HigherDimLFPP.bandVec (HigherDimLQGMetric.kappa0 d) (Real.exp (-(n : ℝ) - 1)) (Real.exp (-(n : ℝ)))
    (Real.exp (-(n : ℝ)) • x)

/-- LM's representative `H = X + Y` on a white noise: the white-noise LGF minus the coarse field at `0`
(LM-A §4.2). -/
def fieldHW [NeZero d] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ) (ω : Ω) : DistRd d :=
  addConst (ConformalDimension.Field.lgfReal P W ω) (-(MinkowskiContent.Field.coarsePt P W 1 0 ω))

end LocalMeasureNonexistence
