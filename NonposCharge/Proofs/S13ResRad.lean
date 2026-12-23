import NonposCharge.Proofs.S13ResKHat

/-!
# The radial integrals `∫ u^{d-1} K̂(uζ)² du` and `Ψ̂` (for Lemma 13.1)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP (e₁)
open scoped RealInnerProductSpace

namespace NonposCharge.Proofs.S13Res

variable {d : ℕ} [NeZero d] (K : NoiseKernel d)

/-- `v^{d-1} K̂(v)²`. -/
def rad (v : ℝ) : ℝ := v ^ (d - 1) * cosHat K.1 (v • e₁ d) ^ 2

omit [NeZero d] in
theorem continuous_rad : Continuous (rad K) :=
  (continuous_pow _).mul (((continuous_cosHat_K K).comp (continuous_id.smul continuous_const)).pow 2)

theorem integrable_rad : Integrable (rad K) := by
  obtain ⟨C, hC0, hC⟩ := cosHat_K_decay K (d + 1)
  obtain ⟨B, hB0, hB⟩ := cosHat_K_decay K 0
  refine ((integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp)).const_mul (C * B)).mono'
    (continuous_rad K).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
  have h1 := hC (v • e₁ d)
  have h2 := hB (v • e₁ d)
  rw [norm_smul, norm_e₁, mul_one] at h1 h2
  rw [pow_zero, one_mul] at h2
  have hv : 0 < 1 + ‖v‖ := by positivity
  have h3 : ‖v‖ ^ (d - 1) ≤ (1 + ‖v‖) ^ (d - 1) := pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
  have h4 : (1 + ‖v‖) ^ (d + 1) = (1 + ‖v‖) ^ (d - 1) * (1 + ‖v‖) ^ 2 := by
    rw [← pow_add]; congr 1; have := NeZero.one_le (n := d); omega
  rw [Real.rpow_neg hv.le, ← div_eq_mul_inv, Real.rpow_two, le_div_iff₀ (by positivity), rad, norm_mul, norm_pow, norm_pow,
    Real.norm_eq_abs (cosHat _ _), sq (|_|)]
  rw [h4] at h1
  calc ‖v‖ ^ (d - 1) * (|cosHat K.1 (v • e₁ d)| * |cosHat K.1 (v • e₁ d)|) * (1 + ‖v‖) ^ 2
      ≤ (1 + ‖v‖) ^ (d - 1) * (|cosHat K.1 (v • e₁ d)| * |cosHat K.1 (v • e₁ d)|) * (1 + ‖v‖) ^ 2 := by gcongr
    _ = ((1 + ‖v‖) ^ (d - 1) * (1 + ‖v‖) ^ 2 * |cosHat K.1 (v • e₁ d)|) * |cosHat K.1 (v • e₁ d)| := by ring
    _ ≤ C * B := mul_le_mul h1 h2 (abs_nonneg _) hC0

omit [NeZero d] in
theorem rad_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ rad K v := by unfold rad; positivity

omit [NeZero d] in
theorem kapK_eq : kapK K = ∫ v in Ioi (0 : ℝ), rad K v := rfl

omit [NeZero d] in
theorem residHat_eq (r : ℝ) : residHat K r = (kapK K)⁻¹ * ∫ v in Ioi r, rad K v := rfl

omit [NeZero d] in
theorem kapK_nonneg : 0 ≤ kapK K := setIntegral_nonneg measurableSet_Ioi fun _ hv => rad_nonneg K (le_of_lt hv)

omit [NeZero d] in
theorem cosHat_K_zero_pos : 0 < cosHat K.1 0 := by
  have h : cosHat K.1 0 = ∫ y, K.1 y := by simp [cosHat]
  rw [h]
  refine lt_of_le_of_ne (integral_nonneg K.2.nonneg) fun h0 => ?_
  have h1 := (integral_eq_zero_iff_of_nonneg K.2.nonneg (integrable_K K)).1 h0.symm
  have h2 := K.2.integral_sq
  rw [integral_eq_zero_of_ae (by filter_upwards [h1] with z hz; simp [hz])] at h2
  exact zero_ne_one h2

theorem kapK_pos : 0 < kapK K := by
  rw [kapK_eq, setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun v hv => rad_nonneg K (le_of_lt hv))) (integrable_rad K).integrableOn]
  have hc : Continuous fun v : ℝ => cosHat K.1 (v • e₁ d) := (continuous_cosHat_K K).comp (continuous_id.smul continuous_const)
  have h1 : ∀ᶠ v in 𝓝 (0 : ℝ), 0 < cosHat K.1 (v • e₁ d) := by
    refine hc.continuousAt.eventually_mem (Ioi_mem_nhds ?_)
    simpa using cosHat_K_zero_pos K
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine lt_of_lt_of_le ?_ (measure_mono (s := Ioo 0 ε) fun v hv => ⟨?_, hv.1⟩)
  · simp [hε]
  · have h3 := h2 (y := v) (by rw [Real.dist_eq, sub_zero, abs_of_pos hv.1]; exact hv.2)
    have h4 := hv.1
    exact (mul_pos (pow_pos h4 _) (pow_pos h3 2)).ne'

theorem residHat_zero : residHat K 0 = 1 := by
  rw [residHat_eq, ← kapK_eq, inv_mul_cancel₀ (kapK_pos K).ne']

omit [NeZero d] in
theorem residHat_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ residHat K r :=
  mul_nonneg (inv_nonneg.2 (kapK_nonneg K)) (setIntegral_nonneg measurableSet_Ioi fun _ hv => rad_nonneg K (hr.trans (le_of_lt hv)))

theorem residHat_anti {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) : residHat K s ≤ residHat K r := by
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (kapK_nonneg K))
  exact setIntegral_mono_set (integrable_rad K).integrableOn
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun v hv => rad_nonneg K (hr.trans (le_of_lt hv))))
    (Ioi_subset_Ioi hrs).eventuallyLE

theorem residHat_le_one {r : ℝ} (hr : 0 ≤ r) : residHat K r ≤ 1 := (residHat_anti K le_rfl hr).trans_eq (residHat_zero K)

theorem residHat_eq_sub (r : ℝ) : residHat K r = 1 - (kapK K)⁻¹ * ∫ v in (0 : ℝ)..r, rad K v := by
  have h := intervalIntegral.integral_Ioi_sub_Ioi' (a := 0) (b := r) (f := rad K) (μ := volume)
    (integrable_rad K).integrableOn (integrable_rad K).integrableOn
  rw [← h, mul_sub, residHat_eq, ← kapK_eq, inv_mul_cancel₀ (kapK_pos K).ne']
  ring

theorem continuous_residHat : Continuous (residHat K) := by
  have h : residHat K = fun r => 1 - (kapK K)⁻¹ * ∫ v in (0 : ℝ)..r, rad K v := funext (residHat_eq_sub K)
  rw [h]
  exact continuous_const.sub (continuous_const.mul (intervalIntegral.continuous_primitive (fun _ _ => (integrable_rad K).intervalIntegrable) 0))

theorem rad_smul (ζ : Space d) {u : ℝ} (hu : 0 ≤ u) : u ^ (d - 1) * cosHat K.1 (u • ζ) ^ 2 * ‖ζ‖ ^ (d - 1) = rad K (u * ‖ζ‖) := by
  rw [cosHat_K_eq K (ζ := u • ζ), norm_smul, Real.norm_of_nonneg hu, rad, mul_pow]; ring

/-- `∫_a^∞ u^{d-1} K̂(uζ)² du = κ_K |ζ|^{-d} Ψ̂(aζ)`. -/
theorem integral_scale {ζ : Space d} (hζ : ζ ≠ 0) {a : ℝ} (ha : 0 ≤ a) :
    ∫ u in Ioi a, u ^ (d - 1) * cosHat K.1 (u • ζ) ^ 2 = kapK K * (‖ζ‖ ^ d)⁻¹ * residHat K (a * ‖ζ‖) := by
  have hn : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
  have h1 := integral_comp_mul_right_Ioi (rad K) a hn
  have h2 : ∫ u in Ioi a, rad K (u * ‖ζ‖) = (∫ u in Ioi a, u ^ (d - 1) * cosHat K.1 (u • ζ) ^ 2) * ‖ζ‖ ^ (d - 1) := by
    rw [← integral_mul_const]
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu => (rad_smul K ζ (ha.trans (le_of_lt hu))).symm
  have h3 : ‖ζ‖ ^ d = ‖ζ‖ ^ (d - 1) * ‖ζ‖ := by rw [← pow_succ]; congr 1; have := NeZero.one_le (n := d); omega
  rw [h2, smul_eq_mul] at h1
  rw [residHat_eq, h3, eq_div_of_mul_eq (by positivity) h1]
  have := (kapK_pos K).ne'
  field_simp

theorem integrableOn_scale {ζ : Space d} (hζ : ζ ≠ 0) :
    IntegrableOn (fun u : ℝ => u ^ (d - 1) * cosHat K.1 (u • ζ) ^ 2) (Ioi 0) := by
  have hn : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
  have h1 := (((integrable_rad K).comp_mul_right' hn.ne').integrableOn (s := Ioi (0 : ℝ))).mul_const (‖ζ‖ ^ (d - 1))⁻¹
  refine IntegrableOn.congr_fun h1 (fun u hu => ?_) measurableSet_Ioi
  beta_reduce
  rw [← rad_smul K ζ (le_of_lt hu), mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]

omit [NeZero d] in
/-- The transform of `Ψ_t`. -/
theorem cosHat_dil {K : NoiseKernel d} (Ψ : ResidKernel K) (t : ℝ) (ζ : Space d) :
    cosHat (Ψ.dil t) ζ = residHat K ((2 : ℝ) ^ (-t) * ‖ζ‖) := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ t := Real.rpow_pos_of_pos (by norm_num) _
  have h3 : (2 : ℝ) ^ (-t) * ‖ζ‖ = ‖((2 : ℝ) ^ t)⁻¹ • ζ‖ := by
    rw [norm_smul, Real.rpow_neg (by norm_num), Real.norm_of_nonneg (by positivity)]
  rw [h3, ← Ψ.fourier]
  have h4 := Measure.integral_comp_smul_of_nonneg volume (fun y : Space d => Ψ.toFun y * Real.cos ⟪y, ((2 : ℝ) ^ t)⁻¹ • ζ⟫) _ (hR := h2.le)
  have h5 : ∀ x : Space d, ⟪(2 : ℝ) ^ t • x, ((2 : ℝ) ^ t)⁻¹ • ζ⟫ = ⟪x, ζ⟫ := fun x => by
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, mul_inv_cancel_left₀ h2.ne']
  simp only [h5, finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] at h4
  simp only [cosHat, ResidKernel.dil, mul_assoc]
  rw [integral_const_mul, h4, Real.rpow_mul (by norm_num), Real.rpow_natCast, mul_inv_cancel_left₀ (pow_pos h2 _).ne']

end NonposCharge.Proofs.S13Res
