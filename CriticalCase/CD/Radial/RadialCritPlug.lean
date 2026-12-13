import CriticalCase.CD.Radial.MarksCrit
import CriticalCase.CD.Radial.EnvelopeCrit
import CriticalCase.CD.Radial.ThinBandCrit

/-!
# The radial chain at `critMark`, unconditional (PLAN-CD-ENDGAME steps ENV44, TB46)

`envelope_critMark` (Proposition 4.4 for `critMark`) and `thinBand_critMark` (Proposition 4.6 for `critMark`), the probe's
`-- STEP ENV44` / `-- STEP TB46` statements, from the conditional theorems of P-CD-E-ENV44 / P-CD-E-TB46 with M43's landed
`marksBuffered_critMark` (P-CD-E-M43).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric ProbabilityTheory
open scoped ENNReal NNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.CD.Radial

open ConformalDimension ConformalDimension.Radial ConformalDimension.Graph HigherDimLQGMetric

variable {d : ℕ} [NeZero d] {ξ : ℝ} {D L : DistRd d → ContMetric d}

/-- STEP ENV44: Proposition 4.4 at `a = 0` for the marks `critMark`. -/
theorem envelope_critMark (hd : 2 ≤ d) (hξ : 0 < ξ)
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    (hL : Covariant.IsCovariantVersion d ξ (Real.sqrt (2 * d)) D L) :
    EnvelopeStatementM d ξ (critMark hL hD (Real.sqrt (2 * d))) :=
  envelope_critMark_of hd hξ hD hL (marksBuffered_critMark hd hξ hD hL)

/-- STEP TB46: Proposition 4.6 at `a = 0` for the marks `critMark`. -/
theorem thinBand_critMark (hd : 2 ≤ d) (hξ : 0 < ξ)
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    (hL : Covariant.IsCovariantVersion d ξ (Real.sqrt (2 * d)) D L) :
    ThinBandStatementM d ξ (critMark hL hD (Real.sqrt (2 * d))) :=
  thinBand_critMark_of hd hξ hD hL (marksBuffered_critMark hd hξ hD hL) (envelope_critMark hd hξ hD hL)

end CriticalCase.CD.Radial
