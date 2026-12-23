import NonposCharge.Proofs.S13ResPsiA

/-!
# Lemma 13.1(a): the function `Ψ`
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set FourierTransform
open PositiveQMetric HigherDimLQGMetric
open scoped ContDiff Nat RealInnerProductSpace

namespace NonposCharge.Proofs.S13Res

variable {d : ℕ} [NeZero d] (K : NoiseKernel d)

/-- `Ψ̂`. -/
def m0 (ζ : Space d) : ℝ := residHat K ‖ζ‖

omit [NeZero d] in
theorem ne_zero_eq (ζ : Space d) : ne 0 ζ = ‖ζ‖ := by rw [ne_eq]; simp

theorem continuous_m0 : Continuous (m0 K) := (continuous_residHat K).comp continuous_norm

omit [NeZero d] in
theorem mc_zero (ζ : Space d) : mc K 0 ζ = (m0 K ζ : ℂ) := by rw [mc, me, ne_zero_eq, m0]

/-- Bound of the symbols themselves, also for `ε = 0`. -/
theorem exists_mc_zero_bound (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℝ) (v : Space d), ∀ p ≤ k, ‖v‖ ^ p * ‖mc K ε v‖ ≤ C * ((1 + ‖v‖) ^ (d + 1))⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := residHat_decay K (k + d + 1)
  refine ⟨C, hC0, fun ε v p hp => ?_⟩
  have hr := norm_le_ne ε v
  have hs := norm_nonneg v
  have hR := residHat_nonneg K (hs.trans hr)
  have h := hC _ (hs.trans hr)
  rw [mc, me, Complex.norm_real, Real.norm_of_nonneg hR, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  set r := ne ε v
  set s := ‖v‖
  have hr0 : 0 ≤ r := hs.trans hr
  calc s ^ p * residHat K r * (1 + s) ^ (d + 1) = s ^ p * (1 + s) ^ (d + 1) * residHat K r := by ring
    _ ≤ (1 + r) ^ p * (1 + r) ^ (d + 1) * residHat K r := by gcongr; linarith
    _ ≤ (1 + r) ^ k * (1 + r) ^ (d + 1) * residHat K r := by gcongr; linarith
    _ = (1 + r) ^ (k + d + 1) * residHat K r := by ring
    _ ≤ C := h

theorem continuous_mc (ε : ℝ) : Continuous (mc K ε) := by
  have h : (ne ε : Space d → ℝ) = fun ζ => √(ε ^ 2 + ‖ζ‖ ^ 2) := funext (ne_eq ε)
  refine Complex.continuous_ofReal.comp ((continuous_residHat K).comp ?_)
  rw [h]; fun_prop

theorem integrable_pow_mc (ε : ℝ) (p : ℕ) : Integrable fun v : Space d => ‖v‖ ^ p * ‖mc K ε v‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_mc_zero_bound K p
  exact (integrable_pow_inv.const_mul C).mono' ((continuous_norm.pow p).mul (continuous_mc K ε).norm).aestronglyMeasurable
    (Eventually.of_forall fun v => by rw [Real.norm_of_nonneg (by positivity)]; exact hC ε v p le_rfl)

theorem tendsto_mc (v : Space d) : Tendsto (fun n : ℕ => mc K (1 / ((n : ℝ) + 1)) v) atTop (𝓝 (mc K 0 v)) := by
  have h : Continuous fun ε : ℝ => mc K ε v := by
    refine Complex.continuous_ofReal.comp ((continuous_residHat K).comp ?_)
    rw [show (fun ε : ℝ => ne ε v) = fun ε => √(ε ^ 2 + ‖v‖ ^ 2) from funext fun ε => ne_eq ε v]; fun_prop
  exact (h.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat

theorem tendsto_iteratedFDeriv_fourier (k : ℕ) (w : Space d) :
    Tendsto (fun n : ℕ => iteratedFDeriv ℝ k (𝓕 (mc K (1 / ((n : ℝ) + 1)))) w) atTop (𝓝 (iteratedFDeriv ℝ k (𝓕 (mc K 0)) w)) := by
  obtain ⟨C, hC0, hC⟩ := exists_mc_zero_bound K k
  have h1 : ∀ ε : ℝ, iteratedFDeriv ℝ k (𝓕 (mc K ε)) w = ∫ v, Real.fourierChar (-⟪v, w⟫) • VectorFourier.fourierPowSMulRight (innerSL ℝ) (mc K ε) v k := fun ε => by
    rw [Real.iteratedFDeriv_fourier (N := (k : ℕ)) (fun p _ => integrable_pow_mc K ε p) (continuous_mc K ε).aestronglyMeasurable le_rfl, Real.fourier_eq]
  simp only [h1]
  refine tendsto_integral_of_dominated_convergence (fun v => (2 * Real.pi * ‖innerSL (E := Space d) ℝ‖) ^ k * (C * ((1 + ‖v‖) ^ (d + 1))⁻¹)) (fun n => ?_)
    ((integrable_pow_inv.const_mul C).const_mul _) (fun n => Eventually.of_forall fun v => ?_) (Eventually.of_forall fun v => ?_)
  · have h2 : Continuous fun v : Space d => Real.fourierChar (-⟪v, w⟫) := Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg
    exact (h2.smul ((continuous_mc K _).fourierPowSMulRight (innerSL ℝ) k)).aestronglyMeasurable
  · rw [Circle.norm_smul]
    refine (VectorFourier.norm_fourierPowSMulRight_le _ _ _ _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC _ v k le_rfl) (by positivity)
  · refine Tendsto.const_smul ?_ _
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h2 : ∀ n : ℕ, VectorFourier.fourierPowSMulRight (innerSL ℝ) (mc K (1 / ((n : ℝ) + 1))) v k - VectorFourier.fourierPowSMulRight (innerSL ℝ) (mc K 0) v k =
        VectorFourier.fourierPowSMulRight (innerSL ℝ) (mc K (1 / ((n : ℝ) + 1)) - mc K 0) v k := fun n => by
      ext a
      rw [sub_apply, VectorFourier.fourierPowSMulRight_apply, VectorFourier.fourierPowSMulRight_apply, VectorFourier.fourierPowSMulRight_apply,
        Pi.sub_apply, smul_sub, smul_sub]
    simp only [h2]
    have h3 := (tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_mc K v)).const_mul ((2 * Real.pi * ‖innerSL (E := Space d) ℝ‖) ^ k * ‖v‖ ^ k)
    rw [mul_zero] at h3
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => VectorFourier.norm_fourierPowSMulRight_le _ _ _ _) h3

theorem fourier_decay (hd : 2 ≤ d) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Space d, (1 + ‖w‖) ^ (d + 1) * ‖iteratedFDeriv ℝ k (𝓕 (mc K 0)) w‖ ≤ C := by
  have key : ∀ n ≤ d + 1, ∃ C : ℝ, ∀ w : Space d, ‖w‖ ^ n * ‖iteratedFDeriv ℝ k (𝓕 (mc K 0)) w‖ ≤ C := fun n hn => by
    obtain ⟨C, hC⟩ := exists_fourier_mc_bound K hd k n hn
    refine ⟨C, fun w => le_of_tendsto ((tendsto_iteratedFDeriv_fourier K k w).norm.const_mul _) (Eventually.of_forall fun n => hC _ (by positivity) w)⟩
  obtain ⟨A, hA⟩ := key 0 (by omega)
  obtain ⟨B, hB⟩ := key (d + 1) le_rfl
  refine ⟨2 ^ (d + 1) * (max A 0 + max B 0), by positivity, fun w => ?_⟩
  have h1 := hA w
  have h2 := hB w
  rw [pow_zero, one_mul] at h1
  set X := ‖iteratedFDeriv ℝ k (𝓕 (mc K 0)) w‖
  have h3 : (1 + ‖w‖) ^ (d + 1) ≤ 2 ^ (d + 1) * (1 + ‖w‖ ^ (d + 1)) := by
    have h := add_pow_le (zero_le_one (α := ℝ)) (norm_nonneg w) (d + 1)
    rw [one_pow] at h
    refine h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity))
  calc (1 + ‖w‖) ^ (d + 1) * X ≤ 2 ^ (d + 1) * (1 + ‖w‖ ^ (d + 1)) * X := by gcongr
    _ = 2 ^ (d + 1) * (X + ‖w‖ ^ (d + 1) * X) := by ring
    _ ≤ _ := by gcongr; exacts [h1.trans (le_max_left _ _), h2.trans (le_max_left _ _)]

theorem integrable_m0 : Integrable (m0 K) := by
  have h := integrable_pow_mc K 0 0
  simp only [pow_zero, one_mul, mc_zero, Complex.norm_real] at h
  exact (integrable_norm_iff (continuous_m0 K).aestronglyMeasurable).1 h

/-- `Ψ`. -/
def psi (x : Space d) : ℝ := cpi d * cosHat (m0 K) x

theorem psi_eq (x : Space d) : psi K x = Complex.reCLM ((cpi d : ℝ) • 𝓕 (mc K 0) ((2 * Real.pi)⁻¹ • x)) := by
  have hp : (2 * Real.pi) ≠ 0 := by positivity
  have h : 𝓕 (mc K 0) ((2 * Real.pi)⁻¹ • x) = (cosHat (m0 K) x : ℂ) := by
    rw [show mc K 0 = fun ζ : Space d => (m0 K ζ : ℂ) from funext (mc_zero K), fourier_eq_cosHat (integrable_m0 K) (fun y => by rw [m0, m0, norm_neg]), smul_inv_smul₀ hp]
  rw [h, psi, Complex.reCLM_apply, Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem contDiff_fourier_mc : ContDiff ℝ ∞ (𝓕 (mc K 0)) := Real.contDiff_fourier (N := ⊤) fun n _ => integrable_pow_mc K 0 n

theorem psi_decay (hd : 2 ≤ d) (k : ℕ) : ∃ C : ℝ, ∀ x : Space d, ‖iteratedFDeriv ℝ k (psi K) x‖ ≤ C * (1 + ‖x‖) ^ (-((d : ℝ) + 1)) := by
  obtain ⟨C, hC0, hC⟩ := fourier_decay K hd k
  have hp : (1 : ℝ) ≤ 2 * Real.pi := by nlinarith [Real.pi_gt_three]
  set c : ℝ := (2 * Real.pi)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hcp := cpi_pos d
  refine ⟨‖Complex.reCLM‖ * (cpi d * (c ^ k * (C * (2 * Real.pi) ^ (d + 1)))), fun x => ?_⟩
  have h1 : ContDiff ℝ k (fun x : Space d => 𝓕 (mc K 0) (c • x)) := ((contDiff_fourier_mc K).comp (contDiff_const_smul c)).of_le (by exact_mod_cast le_top)
  have h2 : psi K = Complex.reCLM ∘ (fun x : Space d => cpi d • 𝓕 (mc K 0) (c • x)) := funext (psi_eq K)
  rw [h2]
  refine (Complex.reCLM.norm_iteratedFDeriv_comp_left (h1.const_smul (cpi d)).contDiffAt le_rfl).trans ?_
  rw [iteratedFDeriv_const_smul_apply' h1.contDiffAt, iteratedFDeriv_comp_const_smul _ ((contDiff_fourier_mc K).of_le (by exact_mod_cast le_top)), norm_smul, norm_smul,
    Real.norm_of_nonneg hcp.le, Real.norm_of_nonneg (by positivity), mul_assoc, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hcp.le) (norm_nonneg _)
  have h3 := hC (c • x)
  rw [norm_smul, Real.norm_of_nonneg hc0.le] at h3
  have h4 : 1 + ‖x‖ ≤ 2 * Real.pi * (1 + c * ‖x‖) := by
    rw [mul_add, hc, mul_inv_cancel_left₀ (by positivity)]; linarith
  have h5 : (1 + ‖x‖) ^ (-((d : ℝ) + 1)) = ((1 + ‖x‖) ^ (d + 1))⁻¹ := by
    rw [Real.rpow_neg (by positivity), ← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
  rw [h5, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  set X := ‖iteratedFDeriv ℝ k (𝓕 (mc K 0)) (c • x)‖
  calc X * (1 + ‖x‖) ^ (d + 1) ≤ X * (2 * Real.pi * (1 + c * ‖x‖)) ^ (d + 1) := by gcongr
    _ = ((1 + c * ‖x‖) ^ (d + 1) * X) * (2 * Real.pi) ^ (d + 1) := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr

/-- **Lemma 13.1(a).** -/
theorem nonempty_residKernel (hd : 2 ≤ d) : Nonempty (ResidKernel K) := by
  have hs : ContDiff ℝ ∞ (psi K) := by
    rw [show psi K = Complex.reCLM ∘ (fun x : Space d => cpi d • 𝓕 (mc K 0) ((2 * Real.pi)⁻¹ • x)) from funext (psi_eq K)]
    have h : ContDiff ℝ ∞ fun x : Space d => 𝓕 (mc K 0) ((2 * Real.pi)⁻¹ • x) := (contDiff_fourier_mc K).comp (contDiff_const_smul _)
    exact Complex.reCLM.contDiff.comp (h.const_smul (cpi d))
  have hi : Integrable (psi K) := by
    obtain ⟨C, hC⟩ := psi_decay K hd 0
    refine ((integrable_one_add_norm (E := Space d) (μ := volume) (r := (d : ℝ) + 1) (by simp)).const_mul C).mono' hs.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    have := hC x
    rwa [norm_iteratedFDeriv_zero] at this
  have hcp := cpi_pos d
  have hh : Integrable (cosHat (m0 K)) := by
    refine (hi.const_mul (cpi d)⁻¹).congr (Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [psi, inv_mul_cancel_left₀ hcp.ne']
  have hF : ∀ ζ, cosHat (psi K) ζ = residHat K ‖ζ‖ := fun ζ => by
    have h := cosHat_inversion (continuous_m0 K) (integrable_m0 K) (fun y => by rw [m0, m0, norm_neg]) hh ζ
    rw [← m0, ← h]
    simp only [cosHat, psi, mul_assoc]
    rw [integral_const_mul]
  exact ⟨{ toFun := psi K
           smooth := hs
           radial := fun x y h => by rw [psi, psi, cosHat_radial (fun a b hab => by rw [m0, m0, hab]) h]
           decay := psi_decay K hd
           integral_eq_one := by
             have h := hF 0
             rw [norm_zero, residHat_zero] at h
             simpa [cosHat] using h
           fourier := hF }⟩

end NonposCharge.Proofs.S13Res
