import ThickPoints.QcDefs
import HigherDimLQGMetric.Kernel.OneVarFourier

/-! Step M3, part 1: the mixtures `κ(y) = ∫_r^1 β(s) k(y/s) ds` and their Fourier transforms. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric
open scoped SchwartzMap FourierTransform RealInnerProductSpace ContDiff

namespace ThickPoints.Qc

variable {m : ℕ} {r : ℝ} {k : Space m → ℝ} {β : ℝ → ℝ}

/-- `κ(y) = ∫_r^1 β(s) k(y/s) ds` (the maximum changes nothing on `[r,1]` and makes the integrand continuous). -/
def kap (r : ℝ) (k : Space m → ℝ) (β : ℝ → ℝ) (y : Space m) : ℝ := ∫ s in Icc r 1, β s * k ((max s r)⁻¹ • y)

lemma cont_scale (hr : 0 < r) (hk : Continuous k) (hβ : Continuous β) :
    Continuous fun p : Space m × ℝ => β p.2 * k ((max p.2 r)⁻¹ • p.1) := by
  have h : Continuous fun p : Space m × ℝ => (max p.2 r)⁻¹ :=
    (continuous_snd.max continuous_const).inv₀ fun p => (hr.trans_le (le_max_right _ _)).ne'
  exact (hβ.comp continuous_snd).mul (hk.comp (h.smul continuous_fst))

lemma continuous_kap (hr : 0 < r) (hk : Continuous k) (hβ : Continuous β) : Continuous (kap r k β) :=
  continuous_parametric_integral_of_continuous (f := fun y s => β s * k ((max s r)⁻¹ • y)) (cont_scale hr hk hβ) isCompact_Icc

lemma scale_zero {R : ℝ} (hr : 0 < r) (hR : ∀ x, k x ≠ 0 → ‖x‖ ≤ R) {s : ℝ} (hs : s ∈ Icc r 1) {y : Space m}
    (hy : R < ‖y‖) : k ((max s r)⁻¹ • y) = 0 := by
  by_contra h
  have h1 := hR _ h
  rw [max_eq_left hs.1, norm_smul, norm_inv, Real.norm_of_nonneg (hr.le.trans hs.1)] at h1
  have h2 : ‖y‖ ≤ s⁻¹ * ‖y‖ := le_mul_of_one_le_left (norm_nonneg _) ((one_le_inv₀ (hr.trans_le hs.1)).2 hs.2)
  linarith

lemma exists_radius (hc : HasCompactSupport k) : ∃ R : ℝ, ∀ x, k x ≠ 0 → ‖x‖ ≤ R := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  exact ⟨R, fun x hx => by simpa using hR (subset_tsupport k hx)⟩

lemma compact_kap (hr : 0 < r) (hc : HasCompactSupport k) : HasCompactSupport (kap r k β) := by
  obtain ⟨R, hR⟩ := exists_radius hc
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Space m) R) fun y hy => ?_
  have hy' : R < ‖y‖ := by simpa using hy
  refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
  rw [scale_zero hr hR hs hy', mul_zero]

/-- **Fubini**: `∫ κ g = ∫_r^1 β(s) ∫ k(y/s) g(y) dy ds`. -/
lemma integral_kap (hr : 0 < r) (hr1 : r ≤ 1) (hk : Continuous k) (hc : HasCompactSupport k) (hβ : Continuous β)
    {g : Space m → ℂ} (hg : Continuous g) :
    ∫ y, (kap r k β y : ℂ) * g y = ∫ s in r..1, (β s : ℂ) * ∫ y, (k (s⁻¹ • y) : ℂ) * g y := by
  obtain ⟨R, hR⟩ := exists_radius hc
  have hF : Continuous fun p : Space m × ℝ => ((β p.2 * k ((max p.2 r)⁻¹ • p.1) : ℝ) : ℂ) * g p.1 :=
    (Complex.continuous_ofReal.comp (cont_scale hr hk hβ)).mul (hg.comp continuous_fst)
  have hint : IntegrableOn (fun p : Space m × ℝ => ((β p.2 * k ((max p.2 r)⁻¹ • p.1) : ℝ) : ℂ) * g p.1)
      (univ ×ˢ Icc r 1) (volume.prod volume) := by
    refine IntegrableOn.of_forall_sdiff_eq_zero (s := Metric.closedBall 0 R ×ˢ Icc r 1)
      (hF.continuousOn.integrableOn_compact ((isCompact_closedBall _ _).prod isCompact_Icc)) (MeasurableSet.univ.prod measurableSet_Icc) ?_
    rintro ⟨y, s⟩ ⟨⟨-, hs⟩, hn⟩
    have hy : R < ‖y‖ := by
      by_contra h
      exact hn ⟨by simpa using not_lt.1 h, hs⟩
    simp only [scale_zero hr hR hs hy, mul_zero, Complex.ofReal_zero, zero_mul]
  have hint' : Integrable (Function.uncurry fun (y : Space m) (s : ℝ) => ((β s * k ((max s r)⁻¹ • y) : ℝ) : ℂ) * g y)
      (volume.prod (volume.restrict (Icc r 1))) := by
    rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at hint
    exact hint
  calc ∫ y, (kap r k β y : ℂ) * g y
      = ∫ y, ∫ s in Icc r 1, ((β s * k ((max s r)⁻¹ • y) : ℝ) : ℂ) * g y := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [kap]
        rw [integral_mul_const, integral_complex_ofReal]
    _ = ∫ s in Icc r 1, ∫ y, ((β s * k ((max s r)⁻¹ • y) : ℝ) : ℂ) * g y := integral_integral_swap hint'
    _ = _ := by
        rw [intervalIntegral.integral_of_le hr1, ← integral_Icc_eq_integral_Ioc]
        refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
        simp only [max_eq_left hs.1]
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        push_cast
        ring

/-- The transform of `κ`. -/
lemma fourier_kap (hr : 0 < r) (hr1 : r ≤ 1) (hk : Continuous k) (hc : HasCompactSupport k) (hβ : Continuous β) (ζ : Space m) :
    𝓕 (fun y => (kap r k β y : ℂ)) ζ = ∫ s in r..1, (β s : ℂ) * ((s : ℂ) ^ m * 𝓕 (fun y => (k y : ℂ)) (s • ζ)) := by
  have h := integral_kap (g := fun y => Complex.exp (((-2 * Real.pi * ⟪y, ζ⟫ : ℝ) : ℂ) * Complex.I)) hr hr1 hk hc hβ (by fun_prop)
  rw [Real.fourier_eq']
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y => ?_)) h |>.trans ?_
  · simp only [smul_eq_mul, mul_comm]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le hr1] at hs
  have hs0 : 0 < s := hr.trans_le hs.1
  have h2 := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Space m))
    (fun y => (k y : ℂ) * Complex.exp (((-2 * Real.pi * ⟪y, s • ζ⟫ : ℝ) : ℂ) * Complex.I)) hs0.le
  have h3 : ∀ y : Space m, ⟪s⁻¹ • y, s • ζ⟫ = ⟪y, ζ⟫ := fun y => by
    rw [real_inner_smul_left, real_inner_smul_right]; field_simp
  simp only [h3] at h2
  rw [h2, Real.fourier_eq']
  simp only [smul_eq_mul, finrank_euclideanSpace, Fintype.card_fin, Complex.real_smul, Complex.ofReal_pow]
  congr 2
  exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)

lemma contDiff_fourier_kap (hr : 0 < r) (hk : Continuous k) (hc : HasCompactSupport k) (hβ : Continuous β) :
    ContDiff ℝ ∞ (𝓕 fun y => (kap r k β y : ℂ)) := by
  refine Real.contDiff_fourier (N := ⊤) fun n _ => ?_
  have h1 := continuous_kap hr hk hβ
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
  exact ((compact_kap hr hc).comp_left (g := fun t : ℝ => ‖(t : ℂ)‖) (by simp)).mul_left

/-- For every frequency some mixture has a transform which does not vanish there. -/
lemma exists_kap_ne (hr : 0 < r) (hr1 : r < 1) (hk : Continuous k) (hc : HasCompactSupport k) (h0 : ∫ x, k x ≠ 0) (ζ : Space m) :
    ∃ β : ℝ → ℝ, Continuous β ∧ 𝓕 (fun y => (kap r k β y : ℂ)) ζ ≠ 0 := by
  set g : Space m → ℂ := fun y => (k y : ℂ) with hg
  have hgc : Continuous g := by fun_prop
  have hgs : HasCompactSupport g := hc.comp_left Complex.ofReal_zero
  have hG : Continuous (𝓕 g) := by
    have : ContDiff ℝ ((0 : ℕ∞) : WithTop ℕ∞) (𝓕 g) := Real.contDiff_fourier fun n _ =>
      Continuous.integrable_of_hasCompactSupport (by fun_prop) hgs.norm.mul_left
    exact this.continuous
  have hf : Continuous fun s : ℝ => 𝓕 g (s • ζ) := hG.comp (by fun_prop)
  -- a point of `[r,1]` where the transform does not vanish
  obtain ⟨s₀, hs₀, hne⟩ : ∃ s ∈ Icc r 1, 𝓕 g (s • ζ) ≠ 0 := by
    by_contra! hall
    have han : AnalyticOnNhd ℂ (HigherDimLQGMetric.fourierLine g 0 ζ) univ := fun z _ =>
      (HigherDimLQGMetric.differentiable_fourierLine hgc hgs 0 ζ).analyticAt z
    set c : ℝ := (r + 1) / 2 with hcdef
    have hlim : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] c) (𝓝[≠] (c : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun t ht => by simpa using ht⟩
    have hev : ∀ᶠ t : ℝ in 𝓝[≠] c, HigherDimLQGMetric.fourierLine g 0 ζ t = 0 := by
      refine nhdsWithin_le_nhds ?_
      filter_upwards [Icc_mem_nhds (show r < c by linarith) (show c < 1 by linarith)] with t ht
      rw [HigherDimLQGMetric.fourierLine_ofReal, zero_add]
      exact hall t ht
    have hz := han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ _)
      (hlim.frequently hev.frequently) (mem_univ ((0 : ℝ) : ℂ))
    rw [HigherDimLQGMetric.fourierLine_ofReal, zero_smul, add_zero, Real.fourier_eq'] at hz
    simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul, Pi.zero_apply, hg] at hz
    rw [integral_complex_ofReal, Complex.ofReal_eq_zero] at hz
    exact h0 hz
  by_contra! hall
  have hre := hall (fun s => (𝓕 g (s • ζ)).re) (Complex.continuous_re.comp hf)
  have him := hall (fun s => (𝓕 g (s • ζ)).im) (Complex.continuous_im.comp hf)
  rw [fourier_kap hr hr1.le hk hc (β := fun s => (𝓕 g (s • ζ)).re) (Complex.continuous_re.comp hf)] at hre
  rw [fourier_kap hr hr1.le hk hc (β := fun s => (𝓕 g (s • ζ)).im) (Complex.continuous_im.comp hf)] at him
  have hpos : 0 < ∫ s in r..1, s ^ m * ‖𝓕 g (s • ζ)‖ ^ 2 := by
    refine intervalIntegral.integral_pos hr1 (by fun_prop) (fun s hs => ?_) ⟨s₀, hs₀, ?_⟩
    · have := hr.trans hs.1; positivity
    · have := hr.trans_le hs₀.1; have := norm_pos_iff.2 hne; positivity
  have hsum : ((∫ s in r..1, s ^ m * ‖𝓕 g (s • ζ)‖ ^ 2 : ℝ) : ℂ) = 0 := by
    have e : ((∫ s in r..1, s ^ m * ‖𝓕 g (s • ζ)‖ ^ 2 : ℝ) : ℂ) =
        (∫ s in r..1, ((𝓕 g (s • ζ)).re : ℂ) * ((s : ℂ) ^ m * 𝓕 g (s • ζ))) -
          Complex.I * ∫ s in r..1, ((𝓕 g (s • ζ)).im : ℂ) * ((s : ℂ) ^ m * 𝓕 g (s • ζ)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub, ← intervalIntegral.integral_ofReal]
      · refine intervalIntegral.integral_congr fun s _ => ?_
        generalize 𝓕 g (s • ζ) = z
        have hz : ((‖z‖ ^ 2 : ℝ) : ℂ) = (z.re - Complex.I * z.im) * z := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
          congr 1
          apply Complex.ext <;> simp
        rw [Complex.ofReal_mul, hz]
        push_cast
        ring
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
    rw [e, hre, him]; simp
  exact hpos.ne' (Complex.ofReal_eq_zero.1 hsum)

end ThickPoints.Qc
