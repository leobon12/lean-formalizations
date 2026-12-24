import ChargeContinuity.CanPlClauses

/-!
# Definition 1.1 for the canonical metrics in the plane

`canonical_isMetricAssignment_plane`: `canonical_isMetricAssignment` for the constructor `IsCanonicalMetric.plane`. Each clause is proved on `ℂ` and carried to `ℝ²` along `planeIso`. Clause (iii) holds with `β = 0`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter
open PositiveQMetric AllChargeCovariance StrongConfluence StrongConfluence.Plane
open NonposCharge (Setup)
open SupercriticalLQGUniqueness (IsStrongLQGMetric IsLFPPExponent)
open LQGMetric (DistC IsGFFPlusCont)
open scoped Distributions ENNReal

namespace ChargeContinuity.CanPl

/-- Clause (iii) with `β = 0`: Lebesgue almost all pairs of points of the two balls. -/
theorem sampled {ξ : Set.Ioi (0 : ℝ)} {Q : ℝ} (hQ : IsLFPPExponent ξ Q) {D : DistC → SupercriticalLQGUniqueness.LSCMetric} (hD : IsStrongLQGMetric ξ Q D) [NeZero 2] {K : NoiseKernel 2}
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setup K P) {U : Opens (Space 2)} {z₁ z₂ : Space 2} {r₁ r₂ : ℝ} (hb : BallPair U z₁ z₂ r₁ r₂) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂((chaos S 0 ω)[|Metric.closedBall z₁ r₁]).prod ((chaos S 0 ω)[|Metric.closedBall z₂ r₂]), AllChargeCovariance.intDist (ofPlane D (S.Hfine ω)).toExtMetric U p.1 p.2 < ∞ := by
  have := S.isProbabilityMeasure
  obtain ⟨V, hVo, hVc, hVb, hVU, h₁, h₂⟩ := exists_bounded_connected hb
  have hX : IsAdmissible (E := Space 2) S.Hfine P := ST.isAdmissible_X S
  have hM : Measurable fun ω => ofPlane D (S.Hfine ω) := Measurable.comp (measurable_ofPlane hD.1) hX.1
  have h0 : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → ∀ᵐ ω ∂P, AllChargeCovariance.intDist (ofPlane D (S.Hfine ω)).toExtMetric V x y < ∞ :=
    fun x hx y hy hxy => fixed_finite hQ hD P hX (U := ⟨V, hVo⟩) hVc hx hy hxy
  have h := ae_ae_finite hM hVo hVb h0 (A := Metric.closedBall z₁ r₁) (B := Metric.closedBall z₂ r₂) Metric.isClosed_closedBall.measurableSet Metric.isClosed_closedBall.measurableSet h₁ h₂ hb.disjoint
  filter_upwards [h] with ω hω
  rw [ST.chaos_zero]
  refine (ST.ae_cond_prod_iff measure_closedBall_lt_top.ne measure_closedBall_lt_top.ne _).2 (hω.mono fun p hp => ?_)
  exact (intDist_anti _ hVU _ _).trans_lt hp

theorem toExtMetric_ofPlane (D : DistC → SupercriticalLQGUniqueness.LSCMetric) (g : Distr 2) :
    (ofPlane D g).toExtMetric = pullE planeIso.symm (LSCMetric.ofPlanar (D (rot planeIso g))).toExtMetric := rfl

section
variable {ξ : Set.Ioi (0 : ℝ)} {Q : ℝ} {D : DistC → SupercriticalLQGUniqueness.LSCMetric} (hD : IsStrongLQGMetric ξ Q D) {Ω : Type} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] {g : Ω → Distr 2} (hg : IsAdmissible g P)
include hD hg

theorem length : ∀ᵐ ω ∂P, (ofPlane D (g ω)).toExtMetric.IsLength := by
  filter_upwards [ae_length hD P (isGFFPlusCont_planeIso hg)] with ω hω
  rw [toExtMetric_ofPlane]
  exact isLength_pullE planeIso.symm (M := (LSCMetric.ofPlanar (D (rot planeIso (g ω)))).toExtMetric) hω

theorem curves : ∀ᵐ ω ∂P, ∀ (γ : ℝ → Space 2) (a b : ℝ), (ofPlane D (g ω)).toExtMetric.IsCurve γ a b → (ofPlane D (g ω)).toExtMetric.len γ a b ≠ ∞ → ContinuousOn γ (Icc a b) := by
  filter_upwards [ae_curves hD P (isGFFPlusCont_planeIso hg)] with ω hω
  rw [toExtMetric_ofPlane]
  exact curves_pullE planeIso.symm (M := (LSCMetric.ofPlanar (D (rot planeIso (g ω)))).toExtMetric) fun γ a b hγ _ => hω γ a b hγ

end

/-- **Definition 1.1 for the canonical metrics in the plane**: `canonical_isMetricAssignment` for the constructor `IsCanonicalMetric.plane`. -/
theorem canonical_isMetricAssignment_plane [NeZero 2] (K : NoiseKernel 2) {ψ : ℝ} (hψ : ψ ∈ Set.Ioi (0 : ℝ)) {Q : ℝ} (hQ : IsLFPPExponent ⟨ψ, hψ⟩ Q) {D : DistC → SupercriticalLQGUniqueness.LSCMetric}
    (hD : IsStrongLQGMetric ⟨ψ, hψ⟩ Q D) : IsMetricAssignment K ψ (ψ * Q) (ofPlane D) := by
  constructor
  case measurable => exact measurable_ofPlane hD.1
  case length => intro Ω _ P _ g hg; exact length hD P hg
  case curves => intro Ω _ P _ g hg; exact curves hD P hg
  case ball_finite => intro Ω _ P _ g hg U z₁ z₂ r₁ r₂ hb; exact ball_finite hD P hg hb
  case locality => intro Ω _ P _ g hg U; exact locality hD P hg U
  case weyl => intro Ω _ P _ g hg; exact weyl hD P hg
  case similarity => intro Ω _ P _ g hg z r hr O; exact similarity hQ hD P hg z r hr O
  case sampled => exact ⟨0, le_rfl, by positivity, fun P S U z₁ z₂ r₁ r₂ hb => sampled hQ hD P S hb⟩

/-- The same, as the case of `IsCanonicalMetric` with `d = 2`. -/
theorem canonical_isMetricAssignment_two [NeZero 2] (K : NoiseKernel 2) {ψ q : ℝ} {D : Distr 2 → LSCMetric (Space 2)} (hD : IsCanonicalMetric ψ 2 q D) : IsMetricAssignment K ψ (ψ * q) D := by
  cases hD with
  | plane hψ hQ hD => exact canonical_isMetricAssignment_plane K hψ hQ hD
  | higher _ hd => omega

end ChargeContinuity.CanPl
