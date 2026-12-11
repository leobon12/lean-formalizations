import PositiveQMetric.S05.TameAttachment
import PositiveQMetric.S05.FieldLaws

/-!
# SV-05.14 and SV-05.15 for the actual sharp field of (2.1)

Specializations of `center_value_tail`, `center_barrier_tail` and
`tame_points_attach_deterministic_center` to continuous sharp versions of the
F-0 field `H_k = W(bandVector K 2^-k 1 ·)`. The Gaussian point and band laws
are proved (`FieldLaws`), so SV-05.14 holds here with no input, and SV-05.15
keeps only the (4.12) raw-chain and (2.14) tube-oscillation inputs.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace PositiveQMetric

/-- **SV-05.14 (first bound), F-0 sharp field, no input.** -/
theorem center_value_tail_sharp {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) (H : ℕ → Space d → Ω → ℝ)
    (hH : ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (H k)) (z : Space d) {m : ℕ} (hm : 1 ≤ m)
    {a : ℝ} (ha : 0 < a) :
    P.real {ω | a * m < |H m z ω|} ≤ 2 * Real.exp (-a ^ 2 * m / (2 * Real.log 2)) :=
  center_value_tail (centerPointLaw_sharp hW K H hH) z hm ha

/-- **SV-05.14 (second bound), F-0 sharp field, no input.** -/
theorem center_barrier_tail_sharp {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) (H : ℕ → Space d → Ω → ℝ)
    (hH : ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (H k)) (z : Space d) (m : ℕ)
    {alpha : ℝ} (halpha : 0 < alpha) {u : ℝ} (hu : 0 < u) :
    P.real {ω | ∃ j : ℕ, u < H (m + j) z ω - H m z ω - alpha * j * Real.log 2} ≤
      centerBarrierConst alpha * Real.exp (-alpha * u) :=
  center_barrier_tail (centerBandLaw_sharp hW K H hH) z m halpha hu

/-- **SV-05.15, F-0 sharp field.** Only the (4.12) and (2.14) inputs remain. -/
theorem tame_points_attach_sharp {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) (H : ℕ → Space d → Ω → ℝ)
    (hH : ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (H k))
    {Dn : ℕ → Ω → Space d → Space d → ℝ} {Bn : ℝ → ℕ → ℝ} (hBn : ∀ e n, 0 ≤ Bn e n)
    {S : ℕ → Ω → Space d → Space d → ℝ} {near : ℕ → Space d → Space d → Prop}
    {xi Qp alpha eps1 : ℝ} (hxi : 0 < xi) (halpha : 0 < alpha) (halphaQ : alpha < Qp)
    (heps1 : 0 < eps1)
    (hchain : RawChainInput P Dn Bn S near xi Qp) (htube : TubeOscillationInput P H S near) :
    ∃ etaP0 : ℝ, 0 < etaP0 ∧ ∀ etaP : ℝ, 0 < etaP → etaP ≤ etaP0 →
      ∀ pe : ℝ, 0 < pe → ∃ M : ℕ, ∀ m ≥ M, ∀ n ≥ m, ∀ z : Space d,
        ∃ E : Set Ω, MeasurableSet E ∧ 1 - pe ≤ P.real E ∧
          ∀ ω ∈ E, ∀ x, near m x z → ∀ u : ℝ, 0 ≤ u →
            barrier alpha m n (fun k y => H k y ω) z x ≤ u →
              Dn n ω x z ≤ Bn etaP n *
                Real.exp (-(xi * Qp * Real.log 2 - eps1) * m + xi * u) :=
  tame_points_attach_deterministic_center (centerPointLaw_sharp hW K H hH)
    (centerBandLaw_sharp hW K H hH) hBn hxi halpha halphaQ heps1 hchain htube

end PositiveQMetric

#print axioms PositiveQMetric.center_value_tail_sharp
#print axioms PositiveQMetric.center_barrier_tail_sharp
#print axioms PositiveQMetric.tame_points_attach_sharp
