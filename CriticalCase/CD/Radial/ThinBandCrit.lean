import CriticalCase.CD.Radial.InterfacesMark
import CriticalCase.CD.Radial.ThinBand

/-!
# Proposition 4.6 for the repaired marks `critMark` (PLAN-CD-ENDGAME step TB46)

CD Proposition 4.6 (l. 689–746) at `a = 0` in the mark-generic interface `ThinBandStatementM` of
`InterfacesMark.lean` (ruling CR21/CR26/CR28), instantiated at `mk = critMark hL hD (√(2d))`.

* `thinBandStatementM_of`: for ANY mark process `mk`, Lemma 4.3 and Proposition 4.4 for `mk` give
  Proposition 4.6 for `mk`. This is the landed definition-free core `ThinBand.thinBand_core` (R10) with
  `Renv := envRM ξ mk`, `hR6 := measure_short_buffers_le_crit`, `hR7 := lintegral_exp_occupation_le_crit`
  and the family data of `IsEnvMetricFamilyM`; it is the `M`-copy of the landed `ThinBand.thinBandStatementCrit_of`.
* `thinBand_critMark_of`: the step statement under the early-start rule D-6, with the probe statements of the
  predecessors M43 (`marksBuffered_critMark`) and ENV44 (`envelope_critMark`) as hypotheses. Once both have landed,
  the unconditional `thinBand_critMark` is `thinBand_critMark_of hd hξ hD hL (marksBuffered_critMark hd hξ hD hL)
  (envelope_critMark hd hξ hD hL)`.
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

/-- **Proposition 4.6 for an abstract mark process** (`M`-copy of `ThinBand.thinBandStatementCrit_of`): Lemma 4.3
and Proposition 4.4 for `mk` give Proposition 4.6 for `mk`, through the landed core `ThinBand.thinBand_core`. -/
theorem thinBandStatementM_of (hd : 2 ≤ d) (hξ : 0 < ξ) {mk : ℝ → envSpace d → ℝ≥0∞}
    (hMB : MarksBufferedStatementM d ξ mk) (hEnv : EnvelopeStatementM d ξ mk) :
    ThinBandStatementM d ξ mk := by
  intro D' Dm hF
  obtain ⟨hCount, cE, hcE, hG⟩ := hEnv
  exact ThinBand.thinBand_core (mk := mk) (Renv := envRM ξ mk) hd hξ hCount hMB
    (measure_short_buffers_le_crit hξ Field.isDilationInvariant_residualLaw)
    (lintegral_exp_occupation_le_crit hξ Field.isDilationInvariant_residualLaw) hcE hF.mark_eq hF.isLength
    (hG D' hF.toIsCellMarkMetricM)
    hF.weyl hF.isLength_pert hF.proper_pert

/-- **TB46 (early start, rule D-6)**: Proposition 4.6 for `critMark`, given the probe statements of M43
(Lemma 4.3 for `critMark`) and ENV44 (Proposition 4.4 for `critMark`). The proof does not use `hD`, `hL` beyond
the definition of the marks. -/
theorem thinBand_critMark_of (hd : 2 ≤ d) (hξ : 0 < ξ)
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    (hL : Covariant.IsCovariantVersion d ξ (Real.sqrt (2 * d)) D L)
    (hM43 : MarksBufferedStatementM d ξ (critMark hL hD (Real.sqrt (2 * d))))
    (hENV44 : EnvelopeStatementM d ξ (critMark hL hD (Real.sqrt (2 * d)))) :
    ThinBandStatementM d ξ (critMark hL hD (Real.sqrt (2 * d))) :=
  thinBandStatementM_of hd hξ hM43 hENV44

end CriticalCase.CD.Radial
