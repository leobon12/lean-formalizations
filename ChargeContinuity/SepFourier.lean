import HigherDimLQGMetric.LogEnergy.QuantDeriv

/-!
# Kernels which depend on `x - y`: the bound by the two logarithmic norms

`conv_bound`: for `F` smooth with support in a fixed set `S` of finite volume, `|F| ≤ M` and `|∇^{2m} F| ≤ M` (`m = d/2 + 1`), and test functions `φ, ψ` of integral zero,
`|∬ φ(x) F(x-y) ψ(y)| ≤ C M ‖φ‖ ‖ψ‖`, `‖φ‖² = ∬ φ(x) φ(y) log(1/|x-y|)`.

Proof: `‖φ‖² = κ ∫ |ξ|^{-d} |φ^(ξ)|²` and `|ξ|^d |F^(ξ)| ≤ ‖F‖₁ + ‖Δ^m F‖₁`. This replaces the two-variable Sobolev argument in the proof of Lemma 1.2.
-/

set_option autoImplicit false
noncomputable section
open FourierTransform MeasureTheory
open scoped SchwartzMap FourierTransform Laplacian ENNReal
open HigherDimLFPP (Rd)
open HigherDimLQGMetric

namespace ChargeContinuity.Sep

variable {d : ℕ}

theorem fourier_laplacian (f : 𝓢(Rd d, ℂ)) (ζ : Rd d) : 𝓕 (Δ f) ζ = (-(2 * Real.pi) ^ 2 * ‖ζ‖ ^ 2 : ℝ) • 𝓕 f ζ := by
  rw [SchwartzMap.laplacian_eq_fourierMultiplierCLM, SchwartzMap.fourierMultiplierCLM_apply, fourier_smul, fourier_fourierInv_eq]
  have hg : (fun x : Rd d => ‖x‖ ^ 2).HasTemperateGrowth := by fun_prop
  change (-(2 * Real.pi) ^ 2 : ℝ) • ((SchwartzMap.smulLeftCLM ℂ (fun x : Rd d => ‖x‖ ^ 2)) (𝓕 f) ζ) = _
  rw [SchwartzMap.smulLeftCLM_apply_apply hg]
  simp [mul_smul]

theorem fourier_iterLap (m : ℕ) (f : 𝓢(Rd d, ℂ)) (ζ : Rd d) : 𝓕 (iterLap m f) ζ = (-(2 * Real.pi) ^ 2 * ‖ζ‖ ^ 2 : ℝ) ^ m • 𝓕 f ζ := by
  induction m with
  | zero => simp [iterLap]
  | succ m ih =>
    change 𝓕 (Δ (iterLap m f)) ζ = _
    rw [fourier_laplacian, ih, smul_smul, ← pow_succ']

theorem norm_fourier_le (f : 𝓢(Rd d, ℂ)) (ζ : Rd d) : ‖𝓕 f ζ‖ ≤ ∫ x, ‖f x‖ := by
  rw [SchwartzMap.fourier_coe]
  exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _

theorem pow_mul_fourier_le (f : 𝓢(Rd d, ℂ)) (m : ℕ) (hm : d ≤ 2 * m) (ζ : Rd d) :
    ‖ζ‖ ^ d * ‖𝓕 f ζ‖ ≤ (∫ x, ‖f x‖) + ∫ x, ‖iterLap m f x‖ := by
  have h1 := norm_fourier_le f ζ
  have h2 := norm_fourier_le (iterLap m f) ζ
  have hπ : 1 ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.one_le_pi_div_two, Real.pi_pos]
  have h3 : ‖ζ‖ ^ (2 * m) * ‖𝓕 f ζ‖ ≤ ‖𝓕 (iterLap m f) ζ‖ := by
    rw [fourier_iterLap, norm_smul, Real.norm_eq_abs, abs_pow, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _), pow_mul]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) ?_ m) (norm_nonneg _)
    nlinarith [sq_nonneg ‖ζ‖]
  have h4 : ‖ζ‖ ^ d ≤ 1 + ‖ζ‖ ^ (2 * m) := by
    rcases le_total ‖ζ‖ 1 with h | h
    · exact (pow_le_one₀ (norm_nonneg _) h).trans (le_add_of_nonneg_right (by positivity))
    · exact (pow_le_pow_right₀ h hm).trans (le_add_of_nonneg_left zero_le_one)
  calc _ ≤ (1 + ‖ζ‖ ^ (2 * m)) * ‖𝓕 f ζ‖ := mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
    _ = ‖𝓕 f ζ‖ + ‖ζ‖ ^ (2 * m) * ‖𝓕 f ζ‖ := by ring
    _ ≤ _ := by linarith

/-- the double integral as an integral over frequencies -/
theorem abs_conv_le {F : Rd d → ℝ} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (hc : HasCompactSupport F) (φ ψ : TestRd d) :
    |∫ x, ∫ y, φ x * F (x - y) * ψ y| ≤ ∫ ζ : Rd d, ‖𝓕 (compactComplexSchwartz hF hc) ζ‖ * (‖𝓕 (testComplexSchwartz φ) ζ‖ * ‖𝓕 (testComplexSchwartz ψ) ζ‖) := by
  let f := compactComplexSchwartz hF hc
  let a := testComplexSchwartz φ
  let b := testComplexSchwartz ψ
  let g : 𝓢(Rd d, ℂ) := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) b f
  have hg : ∀ x, g x = ((∫ y, F (x - y) * ψ y : ℝ) : ℂ) := by
    intro x
    rw [← integral_complex_ofReal]
    simp only [g, SchwartzMap.convolution_apply]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change (ψ y : ℂ) * (F (x - y) : ℂ) = _
    push_cast; ring
  have h1 : ((∫ x, ∫ y, φ x * F (x - y) * ψ y : ℝ) : ℂ) = ∫ x, inner ℂ (a x) (g x) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change ((∫ y, φ x * F (x - y) * ψ y : ℝ) : ℂ) = inner ℂ (φ x : ℂ) (g x)
    rw [hg]
    simp only [mul_assoc, integral_const_mul]
    simp [mul_comm]
  have h2 : ∀ ζ, 𝓕 g ζ = 𝓕 b ζ * 𝓕 f ζ := by
    intro ζ
    simp only [g, SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply']
  calc |∫ x, ∫ y, φ x * F (x - y) * ψ y| = ‖((∫ x, ∫ y, φ x * F (x - y) * ψ y : ℝ) : ℂ)‖ := by simp
    _ = ‖∫ ζ, inner ℂ (𝓕 a ζ) (𝓕 g ζ)‖ := by rw [h1, SchwartzMap.integral_inner_fourier_fourier a g]
    _ ≤ ∫ ζ, ‖inner ℂ (𝓕 a ζ) (𝓕 g ζ)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ ζ, ‖𝓕 f ζ‖ * (‖𝓕 a ζ‖ * ‖𝓕 b ζ‖) := by
      have hab : Integrable fun ζ => ‖𝓕 a ζ‖ * ‖𝓕 b ζ‖ := ((𝓕 a).memLp 2 volume).norm.integrable_mul ((𝓕 b).memLp 2 volume).norm
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) ?_ (ae_of_all _ fun ζ => ?_)
      · refine Integrable.mono' (hab.const_mul (∫ x, ‖f x‖)) (by fun_prop) (ae_of_all _ fun ζ => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (norm_fourier_le f ζ) (by positivity)
      · refine (norm_inner_le_norm _ _).trans (le_of_eq ?_)
        rw [h2, norm_mul]; ring

theorem exists_energy (hd : 1 ≤ d) : ∃ κ : ℝ, 0 < κ ∧ ∀ φ : TestRd0 d, Integrable (fun ζ : Rd d => ‖ζ‖ ^ (-(d : ℝ)) * ‖𝓕 (testComplexSchwartz φ.1) ζ‖ ^ 2) ∧
    logNorm φ.1 ^ 2 = κ * ∫ ζ : Rd d, ‖ζ‖ ^ (-(d : ℝ)) * ‖𝓕 (testComplexSchwartz φ.1) ζ‖ ^ 2 := by
  obtain ⟨κ, hκ, h⟩ := logCovRd_eq_fourier hd
  refine ⟨κ, hκ, fun φ => ⟨?_, ?_⟩⟩
  · have := integrable_test_fourier_weight hd φ
    simp only [SchwartzMap.fourier_coe]
    exact this
  · have e := h φ
    have h0 : 0 ≤ logCovRd φ.1 φ.1 := by
      rw [e]; exact mul_nonneg hκ.le (integral_nonneg fun ζ => by positivity)
    rw [logNorm, Real.sq_sqrt h0, e]
    simp only [SchwartzMap.fourier_coe]
    rfl

theorem integral_mul_le_sqrt {X : Type*} [MeasurableSpace X] {μ : Measure X} {a b : X → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x) :
    ∫ x, a x * b x ∂μ ≤ Real.sqrt (∫ x, a x ^ 2 ∂μ) * Real.sqrt (∫ x, b x ^ 2 ∂μ) := by
  have hh : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hh (ae_of_all μ ha0) (ae_of_all μ hb0) (by simpa using ha) (by simpa using hb)
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using h

/-- **The bound for kernels of the form `F(x-y)`.** -/
theorem conv_bound (hd : 1 ≤ d) {S : Set (Rd d)} (hS : MeasurableSet S) (hfin : volume S ≠ ∞) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : Rd d → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F → HasCompactSupport F → tsupport F ⊆ S → ∀ {M : ℝ}, 0 ≤ M → (∀ x, |F x| ≤ M) →
      (∀ x, ‖iteratedFDeriv ℝ (2 * (d / 2 + 1)) F x‖ ≤ M) → ∀ φ ψ : TestRd0 d, |∫ x, ∫ y, φ.1 x * F (x - y) * ψ.1 y| ≤ C * M * (logNorm φ.1 * logNorm ψ.1) := by
  have : NeZero d := ⟨Nat.ne_of_gt hd⟩
  obtain ⟨κ, hκ, hen⟩ := exists_energy hd
  set m := d / 2 + 1 with hm
  set V : ℝ := (volume S).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨(V * (1 + (d : ℝ) ^ m) + 1) / κ, by positivity, ?_⟩
  intro F hF hc hs M hM h0 hder φ ψ
  let f := compactComplexSchwartz hF hc
  have hts : tsupport (f : Rd d → ℂ) ⊆ S := by
    refine (closure_mono ?_).trans hs
    intro x hx
    simp only [Function.mem_support, f, compactComplexSchwartz_apply] at hx ⊢
    exact fun h => hx (by rw [h]; simp)
  have hL1 : ∀ (g : 𝓢(Rd d, ℂ)) {N : ℝ}, tsupport (g : Rd d → ℂ) ⊆ S → (∀ x, ‖g x‖ ≤ N) → ∫ x, ‖g x‖ ≤ V * N := by
    intro g N hg hN
    have e : ∫ x, ‖g x‖ = ∫ x in S, ‖g x‖ := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (hg h), norm_zero]
    rw [e]
    calc _ ≤ ∫ _ in S, N := setIntegral_mono_on g.integrable.norm.integrableOn (integrableOn_const hfin) hS fun x _ => hN x
      _ = V * N := by simp [hV, Measure.real]
  have hmul : ∀ ζ : Rd d, ‖ζ‖ ^ d * ‖𝓕 f ζ‖ ≤ V * (1 + (d : ℝ) ^ m) * M := by
    intro ζ
    have h1 := hL1 f hts (N := M) fun x => by
      simp only [f, compactComplexSchwartz_apply, Complex.norm_real, Real.norm_eq_abs]; exact h0 x
    have h2 := hL1 (iterLap m f) ((tsupport_iterLap_subset m f).trans hts) (N := (d : ℝ) ^ m * M) fun x =>
      (iterLap_compactComplexSchwartz_norm_le hF hc m x).trans (mul_le_mul_of_nonneg_left (hder x) (by positivity))
    have := pow_mul_fourier_le f m (by omega) ζ
    nlinarith
  set c : ℝ := V * (1 + (d : ℝ) ^ m) * M with hcdef
  have hc0 : 0 ≤ c := by positivity
  let w : TestRd0 d → Rd d → ℝ := fun φ ζ => Real.sqrt (‖ζ‖ ^ (-(d : ℝ))) * ‖𝓕 (testComplexSchwartz φ.1) ζ‖
  have hw0 : ∀ φ ζ, 0 ≤ w φ ζ := fun φ ζ => by positivity
  have hwm : ∀ φ, Measurable (w φ) := by
    intro φ
    simp only [w, Real.rpow_neg (norm_nonneg _), Real.rpow_natCast]
    fun_prop
  have hw2 : ∀ φ ζ, w φ ζ ^ 2 = ‖ζ‖ ^ (-(d : ℝ)) * ‖𝓕 (testComplexSchwartz φ.1) ζ‖ ^ 2 := fun φ ζ => by
    simp only [w, mul_pow, Real.sq_sqrt (Real.rpow_nonneg (norm_nonneg _) _)]
  have hwL : ∀ φ, MemLp (w φ) 2 volume := fun φ => (memLp_two_iff_integrable_sq (hwm φ).aestronglyMeasurable).2 (by simp only [hw2]; exact (hen φ).1)
  have hwn : ∀ φ : TestRd0 d, Real.sqrt (∫ ζ, w φ ζ ^ 2) = logNorm φ.1 / Real.sqrt κ := by
    intro φ
    have h : ∫ ζ, w φ ζ ^ 2 = logNorm φ.1 ^ 2 / κ := by
      simp only [hw2]; rw [(hen φ).2]; field_simp
    rw [h, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (logNorm_nonneg _)]
  have hpt : ∀ᵐ ζ : Rd d, ‖𝓕 f ζ‖ * (‖𝓕 (testComplexSchwartz φ.1) ζ‖ * ‖𝓕 (testComplexSchwartz ψ.1) ζ‖) ≤ c * (w φ ζ * w ψ ζ) := by
    filter_upwards [Measure.ae_ne volume (0 : Rd d)] with ζ hζ
    have hr : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
    have e : w φ ζ * w ψ ζ = (‖ζ‖ ^ d)⁻¹ * (‖𝓕 (testComplexSchwartz φ.1) ζ‖ * ‖𝓕 (testComplexSchwartz ψ.1) ζ‖) := by
      have : Real.sqrt (‖ζ‖ ^ (-(d : ℝ))) * Real.sqrt (‖ζ‖ ^ (-(d : ℝ))) = (‖ζ‖ ^ d)⁻¹ := by
        rw [Real.mul_self_sqrt (Real.rpow_nonneg hr.le _), Real.rpow_neg hr.le, Real.rpow_natCast]
      rw [← this]; ring
    have h1 : ‖𝓕 f ζ‖ ≤ c * (‖ζ‖ ^ d)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hr d), mul_comm]
      exact hmul ζ
    rw [e, ← mul_assoc c]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hwi : Integrable fun ζ => w φ ζ * w ψ ζ := (hwL φ).integrable_mul (hwL ψ)
  calc _ ≤ _ := abs_conv_le hF hc φ.1 ψ.1
    _ ≤ ∫ ζ, c * (w φ ζ * w ψ ζ) := integral_mono_of_nonneg (ae_of_all _ fun ζ => by positivity) (hwi.const_mul c) hpt
    _ = c * ∫ ζ, w φ ζ * w ψ ζ := integral_const_mul _ _
    _ ≤ c * (Real.sqrt (∫ ζ, w φ ζ ^ 2) * Real.sqrt (∫ ζ, w ψ ζ ^ 2)) := mul_le_mul_of_nonneg_left (integral_mul_le_sqrt (hwL φ) (hwL ψ) (hw0 φ) (hw0 ψ)) hc0
    _ = V * (1 + (d : ℝ) ^ m) / κ * M * (logNorm φ.1 * logNorm ψ.1) := by
      rw [hwn, hwn]
      have hs : Real.sqrt κ * Real.sqrt κ = κ := Real.mul_self_sqrt hκ.le
      have hs0 : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.2 hκ).ne'
      rw [hcdef, div_mul_div_comm, hs]; ring
    _ ≤ _ := by
      have : V * (1 + (d : ℝ) ^ m) / κ ≤ (V * (1 + (d : ℝ) ^ m) + 1) / κ := by gcongr; linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hM) (mul_nonneg (logNorm_nonneg _) (logNorm_nonneg _))

end ChargeContinuity.Sep
