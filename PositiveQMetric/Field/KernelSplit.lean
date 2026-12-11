import PositiveQMetric.Field.KernelVectors
import PositiveQMetric.Field.Realization
import HigherDimLQGMetric.WNSplit.Split

/-! # The arbitrary-kernel fine field and its same-noise coarse correction -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace
namespace PositiveQMetric
namespace KernelBand
open HigherDimLQGMetric
variable {d : ℕ} (K : NoiseKernel d)

theorem wnsPt_sub_origin (b : Scale) (x : Space d) :
    wnsPt K b.1 x - wnsPt K b.1 0 = coarseVector K b x := by
  obtain ⟨M, hθ⟩ := wns_exists_isBddSupp_theta (d := d)
  have := isFiniteMeasure_posM hθ
  rw [wnsPt, wnsPt, sub_sub_sub_cancel_right,
    HigherDimLFPP.bandVecM_sub_bandVecM K.2 (wns_isPairable_pt K b.2 x)
      (wns_isPairable_pt K b.2 0),
    add_comm (posM (theta d)) (Measure.dirac (0 : Space d)),
    HigherDimLFPP.bandVecM_add_right K.2, coarseVector_eq_bandVecM]

theorem wnsPt_locally_bounded (b : Scale) :
    ∀ R : ℝ, ∃ C : ℝ, ∀ x : Space d, ‖x‖ ≤ R → ‖wnsPt K b.1 x‖ ^ 2 ≤ C := by
  intro R
  obtain ⟨C, hC⟩ := coarseVector_locally_bounded K b R
  refine ⟨2 * C + 2 * ‖wnsPt K b.1 0‖ ^ 2, fun x hx => ?_⟩
  have he : wnsPt K b.1 x = coarseVector K b x + wnsPt K b.1 0 := by
    rw [← wnsPt_sub_origin K b, sub_add_cancel]
  rw [he]
  have htri := norm_add_le (coarseVector K b x) (wnsPt K b.1 0)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [hC x hx, sq_nonneg (‖coarseVector K b x‖ - ‖wnsPt K b.1 0‖)]

theorem testNoiseVector_smoothPinned_eq [NeZero d] (φ : Test d) :
    testNoiseVector K (smoothPinnedTest φ) = allScaleVector K (subTheta φ) := by
  rw [testNoiseVector_eq_bandVecM]
  rfl

/-- Stochastic Fubini identifies the fine random-distribution pairings. -/
theorem ae_fine_apply [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    {H : Ω → Distribution d}
    (hp : ∀ φ : Test d,
      (fun ω => H ω φ) =ᵐ[P] W (testNoiseVector K (smoothPinnedTest φ)))
    (b : Scale) {Y : Space d → Ω → ℝ}
    (hYc : ∀ ω, Continuous fun x => Y x ω) (hYm : ∀ x, Measurable (Y x))
    (hYW : ∀ x, Y x =ᵐ[P] W (wnsPt K b.1 x)) (φ : Test d) :
    (fun ω => (H ω - ofCont ⟨fun x => Y x ω, hYc ω⟩) φ) =ᵐ[P]
      W (wnsFine K b.1 φ) := by
  have hint : (fun ω => ∫ x, φ x * Y x ω) =ᵐ[P] W (wnsCoarse K b.1 φ) :=
    wns_ae_integral_mul_eq hW hYc hYm hYW (wnsPt_locally_bounded K b)
      φ.continuous φ.hasCompactSupport fun v =>
        wns_integral_mul_inner (measurable_wnsPtRep K b.1) (coeFn_wnsPt K b.2)
          (wnsPt_locally_bounded K b) φ.continuous φ.hasCompactSupport
          (coeFn_wnsCoarse K b.2 φ) v
  have he : wnsFine K b.1 φ = testNoiseVector K (smoothPinnedTest φ) - wnsCoarse K b.1 φ := by
    rw [testNoiseVector_smoothPinned_eq, wnsCoarse, sub_sub_cancel]
  filter_upwards [hp φ, hint,
    hW.sub_ae (testNoiseVector K (smoothPinnedTest φ)) (wnsCoarse K b.1 φ)] with ω h1 h2 h3
  rw [he, h3, ← h1, ← h2, sub_apply, ofCont_apply]
  rfl

end KernelBand
end PositiveQMetric
