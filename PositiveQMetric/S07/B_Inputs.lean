import PositiveQMetric.S07.BoundedGaps
import PositiveQMetric.S07.Envelopes
import HigherDimLQGMetric.DGZ.FunctionalsMeas
import LQGMetric.Prob.Quantile

/-!
# Same-section inputs of the backward §7 prover (PR-SV-07-B)

These are conclusions of EARLIER steps of `blueprint/SV-07.md` which the
forward prover (PR-SV-07) had not yet finished when the backward prover
needed them. Each is stated for the literal envelopes (7.1) of the actual
reference variables: `Aₙ` is `referencePointMoment` (the `p`-th moment root
of the actual reference point distance `Dₙ(0,e₁;B₂)`), `cₙ` is the actual
lower `p₀`-quantile of the actual wide-shell crossing at radius `R`
(`acrossDist ξ Xₙ 0 (2R) R`, i.e. `S07.shellCrossing ξ R Xₙ`), and
`Cₙ, Rₙ, Bₙ` are `crossingEnvelope c a`, `recordRatio A C`,
`combinedEnvelope A C` with `a = χ - η`, `χ = 1 - ξQ`. They are to be
discharged by the forward prover's theorems when those land.
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace PositiveQMetric

/-- Producing step **SV-07.11** (`blueprint/SV-07.md`), Lemma 7.3 / (7.5),
paper text lines 1564–1612 (PDF pp. 29–30): "For every `ε>0` there is
`Kε>0` such that `A_(j+m) ≤ Kε B_j pow2(−(χ−ε)m)` for all `j,m≥0`."
Here `χ = 1 - ξQ`, `a = χ - η`, and `A, c, C, B` are the literal envelopes
(7.1) of the actual reference variables of the field `X`. -/
def S0711UpperComparisonInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Space d → Ω → ℝ) (ξ p Q R η : ℝ) (p0 : ℝ≥0∞) : Prop :=
  let A := referencePointMoment P ξ p X
  let c := fun n => LQGMetric.lowerQuantile
    (P.map (fun ω => HigherDimLQGMetric.DGZ.acrossDist ξ (fun z => X n z ω)
      0 (2*R) R)) p0
  let B := combinedEnvelope A (crossingEnvelope c (1 - ξ * Q - η))
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ j m : ℕ,
    A (j + m) ≤ K * B j * pow2 (-((1 - ξ * Q) - ε) * m)

end PositiveQMetric
