import PositiveQMetric.Prelim.E21SupMean
import HigherDimLQGMetric.KernelIndep.GenericSup

/-! The abstract Gaussian part of Lemma 2.6: a uniformly bounded-variance
regularization error with cutoff-scale kernel increments has supremum
O_P(sqrt(log(1/a)+1)). The analytic kernel estimates are explicit inputs,
so this can be used by F-0 for either regularization. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set
open HigherDimLFPP

namespace PositiveQMetric

/-- Quantitative regularization comparison on a fixed box. The only
probabilistic inputs on the difference are an isonormal representation,
bounded point variance, and a squared kernel-increment bound. -/
theorem gaussian_regularization_comparison
    {d : ℕ} [NeZero d] {L V R : ℝ} (hL : 0 < L) (hV : 0 < V) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ},
      IsWhiteNoise P W → ∀ {a : ℝ}, 0 < a → a ≤ 1 →
      ∀ v : Rd d → WN d,
      (∀ z, ‖v z‖ ^ 2 ≤ V) →
      (∀ z w, ‖v z - v w‖ ^ 2 ≤ L * ‖z - w‖ ^ 2 / a ^ 2) →
      ∀ F G : Rd d → Ω → ℝ,
      (∀ ω, Continuous fun z => F z ω) →
      (∀ ω, Continuous fun z => G z ω) →
      (∀ z, Measurable (F z)) → (∀ z, Measurable (G z)) →
      (∀ z, (fun ω => F z ω - G z ω) =ᵐ[P] W (v z)) →
      ∀ (x₀ : Rd d) {u : ℝ}, 0 ≤ u →
      P {ω | C * Real.sqrt (Real.log (1 / a) + 1) + u <
        ⨆ z : Osc.box x₀ R, |F z ω - G z ω|} ≤
        ENNReal.ofReal (2 * Real.exp (-u ^ 2 / (2 * V))) := by
  obtain ⟨C, hC, hmean⟩ := supMean_le_sqrt_log d (L := L) (V := V) hR
  refine ⟨C, hC, fun {Ω} _ {P W} hW {a} ha ha1 v hvV hvL F G hFc hGc hFm hGm
    hrepr x₀ {u} hu => ?_⟩
  have htail := HigherDimLQGMetric.vecSup_tail hW v ha hL hV hvV hvL
    (fun ω => (hFc ω).sub (hGc ω)) (fun z => (hFm z).sub (hGm z))
    hrepr x₀ hR hu
  refine (measure_mono fun ω hω => ?_).trans htail
  exact ((add_le_add (hmean ha ha1) le_rfl).trans_lt hω).le

end PositiveQMetric

#print axioms PositiveQMetric.gaussian_regularization_comparison
