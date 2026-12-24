import ChargeContinuity.StatementCheckAssignment
import ChargeContinuity.CanHiChaosThick
import ChargeContinuity.CanHiMetric

/-!
# Definition 1.1 for the canonical metrics in dimension `d ≥ 3`, every sign of the charge (paper, Section 9.2)

`canonical_isMetricAssignment_higher`: `canonical_isMetricAssignment` for the constructor `IsCanonicalMetric.higher`. All clauses except (iii) are `ST.isMetricAssignment_of_strong`.
Clause (iii) holds with `β = max(0, √(2d) - 1/(2ψ))`: almost every point of the chaos has thickness `-β` (`ae_ae_thick`), so it is a finite point, and all pairs of finite points are treated at once by `ae_finite_points`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set
open PositiveQMetric AllChargeCovariance StrongConfluence
open NonposCharge (Setup)
open scoped ENNReal

namespace ChargeContinuity.CanHi

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
theorem intDist_eq (D : ExtMetric (Space d)) (U : Set (Space d)) (x y : Space d) : AllChargeCovariance.intDist D U x y = NonposCharge.intDist D U x y := rfl

/-- **Clause (iii) of Definition 1.1**, `d ≥ 3`, every sign of the charge. -/
theorem sampled_of_strong (hd : 3 ≤ d) (K : NoiseKernel d) {ψ : ℝ} (hψ : 0 < ψ) {D : Distr d → LSCMetric (Space d)} (hD : IsStrongMetric ψ (setCharge K ψ) D) :
    ∃ β : ℝ, 0 ≤ β ∧ β < √(2 * d) ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setup K P) (U : Opens (Space d)) (z₁ z₂ : Space d) (r₁ r₂ : ℝ), BallPair U z₁ z₂ r₁ r₂ →
      ∀ᵐ ω ∂P, ∀ᵐ p ∂((chaos S β ω)[|Metric.closedBall z₁ r₁]).prod ((chaos S β ω)[|Metric.closedBall z₂ r₂]), AllChargeCovariance.intDist (D (S.Hfine ω)).toExtMetric U p.1 p.2 < ∞ := by
  obtain ⟨h0, h1, h2⟩ := beta_choice hd K hψ
  refine ⟨_, h0, h1, fun P S U z₁ z₂ r₁ r₂ hb => ?_⟩
  filter_upwards [ae_finite_points hd K hψ hD S, ae_ae_thick S (max 0 (√(2 * d) - 1 / (2 * ψ)))] with ω hf ht
  have key : ∀ z r, Metric.closedBall z r ⊆ (U : Set (Space d)) → ∀ᵐ x ∂((chaos S (max 0 (√(2 * d) - 1 / (2 * ψ))) ω)[|Metric.closedBall z r]),
      x ∈ (U : Set (Space d)) ∧ NonposCharge.IsFinitePt ψ (NonposCharge.charge K ψ) (S.levels ω) x := fun z r hU => by
    filter_upwards [ae_cond_mem Metric.isClosed_closedBall.measurableSet, cond_absolutelyContinuous.ae_le ht] with x h3 h4
    exact ⟨hU h3, isFinitePt_of_thick hψ h4 (by linarith)⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (key z₁ r₁ hb.subset₁), Measure.quasiMeasurePreserving_snd.ae (key z₂ r₂ hb.subset₂)] with p h3 h4
  exact hf U U.isOpen hb.connected.isPreconnected _ h3.1 _ h4.1 h3.2 h4.2

/-- **`canonical_isMetricAssignment` for the constructor `IsCanonicalMetric.higher`**: in dimension `d ≥ 3`, for every `ψ > 0` and every sign of the charge, a strong metric at its set charge `setCharge K' ψ` satisfies Definition 1.1 with `χ = ψ q`, for every kernel `K` of the
noise (`K'` may be another one). -/
theorem canonical_isMetricAssignment_higher (K : NoiseKernel d) {ψ : ℝ} (hψ : 0 < ψ) (hd : 3 ≤ d) (K' : NoiseKernel d) {D : Distr d → LSCMetric (Space d)} (hD : IsStrongMetric ψ (setCharge K' ψ) D) :
    IsMetricAssignment K ψ (ψ * setCharge K' ψ) D := by
  rw [AllChargeCovariance.ST.setCharge_kernel hd K K' hψ] at hD ⊢
  exact ST.isMetricAssignment_of_strong hd K hψ hD (sampled_of_strong hd K hψ hD)

/-- The same for `3 ≤ d`. -/
theorem canonical_isMetricAssignment_of_three_le (hd : 3 ≤ d) (K : NoiseKernel d) {ψ q : ℝ} {D : Distr d → LSCMetric (Space d)} (hD : IsCanonicalMetric ψ d q D) :
    IsMetricAssignment K ψ (ψ * q) D := by
  cases hD with
  | plane => omega
  | higher hψ hd K' hD => exact canonical_isMetricAssignment_higher K hψ hd K' hD

end ChargeContinuity.CanHi
