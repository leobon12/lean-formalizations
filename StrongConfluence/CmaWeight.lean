import HigherDimLQGMetric.LogEnergy.CM

/-!
# The Fourier side of the covariance of the log-correlated field

`wt d` is the measure `|ζ|^{-d} dζ` on `ℝ^d`. For a test function `φ` of integral zero the Fourier transform `FT φ` lies in `L²(wt d)`, and its norm there is a constant times the covariance norm `logNorm φ`.

* `ae_wt_iff`: `wt d` and Lebesgue measure have the same null sets;
* `locallyIntegrable_of_memLp`: `L²(wt d) ⊆ L¹_loc(dζ)`;
* `eq_zero_of_memLp`: a continuous function in `L²(wt d)` vanishes at `0`, because `|ζ|^{-d}` is not integrable there. This replaces the shifts which are constant, but not zero, near the compact set.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology FourierTransform
open HigherDimLFPP (Rd)
open HigherDimLQGMetric
open scoped ENNReal

namespace StrongConfluence.Cma

variable {d : ℕ}

/-- The Fourier transform of a real function. -/
def FT (f : Rd d → ℝ) : Rd d → ℂ := 𝓕 (fun x => (f x : ℂ))

/-- The density `|ζ|^{-d}`. -/
def dens (d : ℕ) (ζ : Rd d) : ℝ≥0∞ := ENNReal.ofReal (‖ζ‖ ^ (-(d : ℝ)))

/-- The measure `|ζ|^{-d} dζ`. -/
def wt (d : ℕ) : Measure (Rd d) := volume.withDensity (dens d)

theorem measurable_dens : Measurable (dens d) := by unfold dens; fun_prop

theorem dens_pos {ζ : Rd d} (h : ζ ≠ 0) : 0 < dens d ζ := ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (norm_pos_iff.2 h) _)

theorem ae_ne_zero (hd : 1 ≤ d) : ∀ᵐ ζ : Rd d, ζ ≠ 0 := by
  have : NeZero d := ⟨Nat.ne_of_gt hd⟩
  exact Measure.ae_ne volume 0

/-- `|ζ|^{-d} dζ` and `dζ` have the same null sets. -/
theorem ae_wt_iff (hd : 1 ≤ d) {p : Rd d → Prop} : (∀ᵐ ζ ∂wt d, p ζ) ↔ ∀ᵐ ζ, p ζ := by
  rw [wt, ae_withDensity_iff measurable_dens]
  refine ⟨fun h => ?_, fun h => h.mono fun ζ hζ _ => hζ⟩
  filter_upwards [h, ae_ne_zero hd] with ζ h1 h2 using h1 (dens_pos h2).ne'

theorem wt_ac : wt d ≪ volume := withDensity_absolutelyContinuous _ _

theorem ac_wt (hd : 1 ≤ d) : (volume : Measure (Rd d)) ≪ wt d :=
  Measure.ae_le_iff_absolutelyContinuous.1 fun _ h => (ae_wt_iff hd).1 h

theorem lintegral_wt (f : Rd d → ℝ≥0∞) : ∫⁻ ζ, f ζ ∂wt d = ∫⁻ ζ, dens d ζ * f ζ := by
  rw [wt, lintegral_withDensity_eq_lintegral_mul_non_measurable _ measurable_dens (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]; rfl

theorem integral_wt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Rd d → F) : ∫ ζ, f ζ ∂wt d = ∫ ζ, ‖ζ‖ ^ (-(d : ℝ)) • f ζ := by
  rw [wt, integral_withDensity_eq_integral_toReal_smul measurable_dens (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  simp only [dens, ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]

theorem integrable_wt_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Rd d → F} : Integrable f (wt d) ↔ Integrable (fun ζ => ‖ζ‖ ^ (-(d : ℝ)) • f ζ) := by
  rw [wt, integrable_withDensity_iff_integrable_smul' measurable_dens (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr (ae_of_all _ fun ζ => ?_)
  simp only [dens, ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]

/-- On a ball `dζ ≤ R^d |ζ|^{-d} dζ`. -/
theorem restrict_le_wt (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R) :
    (volume : Measure (Rd d)).restrict (Metric.ball 0 R) ≤ ENNReal.ofReal (R ^ (d : ℝ)) • wt d := by
  refine Measure.le_iff.2 fun s hs => ?_
  rw [Measure.restrict_apply hs, Measure.smul_apply, wt, withDensity_apply _ hs, smul_eq_mul, ← lintegral_const_mul _ measurable_dens,
    ← lintegral_indicator_one (hs.inter Metric.isOpen_ball.measurableSet), ← lintegral_indicator hs]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_ne_zero hd] with ζ hζ
  by_cases h : ζ ∈ s ∩ Metric.ball 0 R
  · rw [indicator_of_mem h, indicator_of_mem h.1, dens, ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _), Pi.one_apply]
    refine ENNReal.one_le_ofReal.2 ?_
    have hn : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
    have hle : ‖ζ‖ ≤ R := (mem_ball_zero_iff.1 h.2).le
    rw [Real.rpow_neg hn.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hn _)]
    exact Real.rpow_le_rpow hn.le hle (Nat.cast_nonneg d)
  · rw [indicator_of_notMem h]; exact bot_le

theorem locallyIntegrable_of_memLp (hd : 1 ≤ d) {w : Rd d → ℂ} (hw : MemLp w 2 (wt d)) : LocallyIntegrable w := by
  refine (locallyIntegrable_iff).2 fun K hK => ?_
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_ball_lt 0 0
  have h1 : MemLp w 2 ((volume : Measure (Rd d)).restrict (Metric.ball 0 R)) :=
    (hw.smul_measure ENNReal.ofReal_ne_top).mono_measure (restrict_le_wt hd hR)
  have : IsFiniteMeasure ((volume : Measure (Rd d)).restrict (Metric.ball 0 R)) := ⟨by simpa using Metric.isBounded_ball.measure_lt_top⟩
  exact IntegrableOn.mono_set (h1.integrable one_le_two) hKR

theorem not_integrableOn_ball (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) :
    ¬ IntegrableOn (fun ζ : Rd d => ‖ζ‖ ^ (-(d : ℝ))) (Metric.ball 0 r) := by
  have : NeZero d := ⟨Nat.ne_of_gt hd⟩
  intro h
  have h1 : Integrable (fun ζ : Rd d => (Iio r).indicator (fun t : ℝ => t ^ (-(d : ℝ))) ‖ζ‖) := by
    refine ((integrable_indicator_iff Metric.isOpen_ball.measurableSet).2 h).congr (ae_of_all _ fun ζ => ?_)
    beta_reduce
    by_cases hζ : ‖ζ‖ < r
    · rw [indicator_of_mem (mem_ball_zero_iff.2 hζ), indicator_of_mem (mem_Iio.2 hζ)]
    · rw [indicator_of_notMem (fun h => hζ (mem_ball_zero_iff.1 h)), indicator_of_notMem (fun h => hζ (mem_Iio.1 h))]
  rw [integrable_fun_norm_addHaar volume (f := (Iio r).indicator (fun t : ℝ => t ^ (-(d : ℝ))))] at h1
  have h2 : IntegrableOn (fun t : ℝ => t ^ (-1 : ℝ)) (Ioo 0 r) := by
    refine (h1.mono_set (fun t ht => ht.1 : Ioo 0 r ⊆ Ioi 0)).congr_fun (fun t ht => ?_) measurableSet_Ioo
    simp only [indicator_of_mem (mem_Iio.2 ht.2), finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
    rw [← Real.rpow_natCast, ← Real.rpow_add ht.1, Nat.cast_sub hd]
    congr 1; push_cast; ring
  exact absurd ((intervalIntegral.integrableOn_Ioo_rpow_iff hr).1 h2) (lt_irrefl _)

/-- A continuous function which is square integrable for `|ζ|^{-d} dζ` vanishes at `0`. -/
theorem eq_zero_of_memLp (hd : 1 ≤ d) {f : Rd d → ℂ} (hf : Continuous f) (h2 : MemLp f 2 (wt d)) : f 0 = 0 := by
  by_contra h0
  have hpos : 0 < ‖f 0‖ / 2 := half_pos (norm_pos_iff.2 h0)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hf.norm.continuousAt.eventually_const_lt (half_lt_self (norm_pos_iff.2 h0)))
  have hi := integrable_wt_iff.1 ((memLp_two_iff_integrable_sq_norm h2.1).1 h2)
  refine not_integrableOn_ball hd hr ?_
  refine Integrable.mono' ((hi.const_mul ((‖f 0‖ / 2) ^ 2)⁻¹).integrableOn) (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with ζ hζ
  have hw : 0 ≤ ‖ζ‖ ^ (-(d : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
  have h3 : (‖f 0‖ / 2) ^ 2 ≤ ‖f ζ‖ ^ 2 := pow_le_pow_left₀ hpos.le (hball ζ hζ).le 2
  simp only [smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hw]
  rw [mul_left_comm]
  refine le_mul_of_one_le_right hw ?_
  rw [← div_eq_inv_mul, one_le_div (by positivity)]
  exact h3

/-! ## Test functions of integral zero -/

theorem continuous_FT {f : Rd d → ℝ} (hf : Integrable f) : Continuous (FT f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by exact continuous_inner) hf.ofReal

theorem norm_FT_le (f : Rd d → ℝ) (ζ : Rd d) : ‖FT f ζ‖ ≤ ∫ x, ‖f x‖ := by
  refine (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _).trans_eq ?_
  simp

theorem FT_zero (f : Rd d → ℝ) : FT f 0 = ((∫ x, f x : ℝ) : ℂ) := by
  rw [FT, Real.fourier_eq]; simp [integral_complex_ofReal]

theorem FT_sub {f g : Rd d → ℝ} (hf : Integrable f) (hg : Integrable g) (ζ : Rd d) : FT (fun x => f x - g x) ζ = FT f ζ - FT g ζ := by
  simp only [FT, Real.fourier_eq]
  rw [← integral_sub ((Real.fourierIntegral_convergent_iff ζ).2 hf.ofReal) ((Real.fourierIntegral_convergent_iff ζ).2 hg.ofReal)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Complex.ofReal_sub, smul_sub]

theorem integrable_test (φ : TestRd d) : Integrable (φ : Rd d → ℝ) := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport

theorem memLp_test (hd : 1 ≤ d) (φ : TestRd0 d) : MemLp (FT φ.1) 2 (wt d) := by
  refine (memLp_two_iff_integrable_sq_norm (continuous_FT (integrable_test φ.1)).aestronglyMeasurable).2 ?_
  exact integrable_wt_iff.2 (integrable_test_fourier_weight hd φ)

/-- The transform of a test function of integral zero as an element of `L²(|ζ|^{-d}dζ)`. -/
def J (hd : 1 ≤ d) (φ : TestRd0 d) : Lp ℂ 2 (wt d) := (memLp_test hd φ).toLp _

end StrongConfluence.Cma
