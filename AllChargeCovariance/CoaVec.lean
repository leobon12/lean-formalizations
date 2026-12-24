import AllChargeCovariance.CoaDefs
import NonposCharge.Proofs.S02IndLocal

/-!
# The coarse field against averages of the field: proof

`⟨H_{0,∞}, χ⟩ - H_{0,m}(x) = W(w)`, `w = κ_χ - k_x = κ_χ^{(0,r)} + (κ_χ^{(r,1)} - k_x)`, `r = 2^{-m}`. The fine part is bounded by Young's inequality at each scale (`norm_fine_sq_le`), the coarse part by
duality and the increment bound `‖k_y - k_x‖² ≤ L |y-x|²/r²` (`norm_coarse_le`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open PositiveQMetric HigherDimLQGMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP (bandVec bandKernel scaleKernel)
open scoped NNReal ENNReal RealInnerProductSpace

namespace AllChargeCovariance.Coa

variable {d : ℕ}

theorem continuous_scaleKernel (K : NoiseKernel d) (u : ℝ) : Continuous (scaleKernel K.1 u) :=
  continuous_const.mul (K.2.contDiff.continuous.comp (continuous_const_smul _))

theorem hasCompactSupport_scale (K : NoiseKernel d) {u : ℝ} (hu : 0 < u) : HasCompactSupport (scaleKernel K.1 u) :=
  (K.2.hasCompactSupport.comp_smul (inv_ne_zero hu.ne')).mul_left

/-- `∫ |K_u| = u^{(d-1)/2} ∫ |K|`, squared. -/
theorem lintegral_scale (K : NoiseKernel d) {u : ℝ} (hu : 0 < u) :
    (∫⁻ z, ‖scaleKernel K.1 u z‖ₑ) ^ 2 = ENNReal.ofReal (u ^ ((d : ℝ) - 1)) * (∫⁻ z, ‖K.1 z‖ₑ) ^ 2 := by
  have hi : Integrable K.1 := K.2.contDiff.continuous.integrable_of_hasCompactSupport K.2.hasCompactSupport
  have hi' : Integrable fun z : Space d => K.1 (u⁻¹ • z) := (integrable_comp_smul_iff volume _ (inv_ne_zero hu.ne')).2 hi
  have h1 : ∫⁻ z, ‖K.1 (u⁻¹ • z)‖ₑ = ENNReal.ofReal (u ^ d) * ∫⁻ z, ‖K.1 z‖ₑ := by
    rw [← ofReal_integral_norm_eq_lintegral_enorm hi, ← ofReal_integral_norm_eq_lintegral_enorm hi', ← ENNReal.ofReal_mul (by positivity),
      Measure.integral_comp_inv_smul_of_nonneg volume (fun z => ‖K.1 z‖) hu.le, finrank_euclideanSpace_fin, smul_eq_mul]
  have h2 : ∫⁻ z, ‖scaleKernel K.1 u z‖ₑ = ENNReal.ofReal (u ^ (((d : ℝ) - 1) / 2)) * ∫⁻ z, ‖K.1 z‖ₑ := by
    simp only [HigherDimLFPP.scaleKernel, enorm_mul]
    rw [lintegral_const_mul' _ _ enorm_ne_top, h1, ← mul_assoc, Real.enorm_eq_ofReal (Real.rpow_nonneg hu.le _), ← ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _), ← Real.rpow_natCast,
      ← Real.rpow_add hu]
    congr 3; ring
  rw [h2, mul_pow, ← ENNReal.ofReal_pow (Real.rpow_nonneg hu.le _), ← Real.rpow_natCast, ← Real.rpow_mul hu.le]
  congr 3; push_cast; ring

/-- Young's inequality at one scale. -/
theorem lintegral_conv_sq (K : NoiseKernel d) (χ : Test d) {M : ℝ} (hM : ∀ y, |χ y| ≤ M) {u : ℝ} (hu : 0 < u) :
    ∫⁻ y, ‖KernelBand.wnsConv K u y (χ : Space d → ℝ)‖ₑ ^ 2 ≤ ENNReal.ofReal M * (∫⁻ y, ‖χ y‖ₑ) * (∫⁻ z, ‖scaleKernel K.1 u z‖ₑ) ^ 2 := by
  set I := ∫⁻ z, ‖scaleKernel K.1 u z‖ₑ with hI
  have hc := continuous_scaleKernel K u
  have h0 : ∀ y, ‖KernelBand.wnsConv K u y (χ : Space d → ℝ)‖ₑ ≤ ∫⁻ z, ‖scaleKernel K.1 u (z - y)‖ₑ * ‖χ z‖ₑ := fun y =>
    (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun z => (enorm_mul _ _).le)
  have h1 : ∀ y, ‖KernelBand.wnsConv K u y (χ : Space d → ℝ)‖ₑ ≤ ENNReal.ofReal M * I := fun y => by
    refine (h0 y).trans ?_
    calc _ ≤ ∫⁻ z, ‖scaleKernel K.1 u (z - y)‖ₑ * ENNReal.ofReal M := lintegral_mono fun z => mul_le_mul_right (by
          rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hM z)) _
      _ = _ := by rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_sub_right_eq_self (fun z => ‖scaleKernel K.1 u z‖ₑ), mul_comm]
  have h2 : ∫⁻ y, ‖KernelBand.wnsConv K u y (χ : Space d → ℝ)‖ₑ ≤ I * ∫⁻ y, ‖χ y‖ₑ := by
    refine (lintegral_mono h0).trans ?_
    rw [lintegral_lintegral_swap (by
      have h3 : Continuous fun q : Space d × Space d => ‖scaleKernel K.1 u (q.2 - q.1)‖ₑ := (hc.comp (continuous_snd.sub continuous_fst)).enorm
      have h4 : Continuous fun q : Space d × Space d => ‖χ q.2‖ₑ := (χ.continuous.comp continuous_snd).enorm
      exact (h3.measurable.mul h4.measurable).aemeasurable)]
    rw [← lintegral_const_mul _ χ.continuous.enorm.measurable]
    refine lintegral_mono fun z => ?_
    rw [lintegral_mul_const' _ _ enorm_ne_top, lintegral_sub_left_eq_self (fun z => ‖scaleKernel K.1 u z‖ₑ) z]
  calc _ ≤ ∫⁻ y, ENNReal.ofReal M * I * ‖KernelBand.wnsConv K u y (χ : Space d → ℝ)‖ₑ := lintegral_mono fun y => by rw [sq]; exact mul_le_mul_left (h1 y) _
    _ ≤ ENNReal.ofReal M * I * (I * ∫⁻ y, ‖χ y‖ₑ) := by
      have hI0 : I ≠ ∞ := ((hc.integrable_of_hasCompactSupport (hasCompactSupport_scale K hu)).2).ne
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI0)]
      exact mul_le_mul_right h2 _
    _ = _ := by ring

variable [NeZero d]

/-- **The fine part.** `‖κ_χ^{(0,r)}‖² ≤ A² (∫|K|)²` for a bump at the scale `r`. -/
theorem norm_fine_sq_le (K : NoiseKernel d) {A : ℝ} (hA : 0 ≤ A) (b : Scale) {x : Space d} {χ : Test d} (hχ : IsBumpAt A b.1 x χ) :
    ‖fineVector K b χ‖ ^ 2 ≤ A ^ 2 * (∫ z, ‖K.1 z‖) ^ 2 := by
  obtain ⟨r, hr⟩ := b
  simp only at hχ
  have hi : Integrable K.1 := K.2.contDiff.continuous.integrable_of_hasCompactSupport K.2.hasCompactSupport
  have hd : 1 ≤ d := NeZero.one_le
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hd)
  have hχi : Integrable χ := χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport
  have hmass : ∫⁻ y, ‖χ y‖ₑ ≤ ENNReal.ofReal A := by
    rw [← ofReal_integral_norm_eq_lintegral_enorm hχi]; exact ENNReal.ofReal_le_ofReal hχ.mass
  have key : ‖fineVector K ⟨r, hr⟩ χ‖ₑ ^ 2 ≤ ENNReal.ofReal (A ^ 2 * (∫ z, ‖K.1 z‖) ^ 2) := by
    have e1 : ‖fineVector K ⟨r, hr⟩ χ‖ₑ ^ 2 = ∫⁻ p, ‖fineVector K ⟨r, hr⟩ χ p‖ₑ ^ 2 := by
      rw [Lp.enorm_def]
      have h := eLpNorm_nnreal_pow_eq_lintegral (μ := (volume : Measure (ℝ × Space d))) (f := fineVector K ⟨r, hr⟩ χ) (p := 2) two_ne_zero
      simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_ofNat] using h
    have hm : AEMeasurable (fun p : ℝ × Space d => ‖fineVector K ⟨r, hr⟩ χ p‖ₑ ^ 2) (volume.prod volume) :=
      (Lp.stronglyMeasurable (fineVector K ⟨r, hr⟩ χ)).measurable.enorm.pow_const 2 |>.aemeasurable
    have hs : ∀ᵐ u : ℝ, ∀ᵐ y : Space d, fineVector K ⟨r, hr⟩ χ (u, y) = KernelBand.wnsFn K (Ioo 0 r) (χ : Space d → ℝ) (u, y) :=
      Measure.ae_ae_of_ae_prod (coeFn_fineVector K ⟨r, hr⟩ χ)
    refine (e1.trans (lintegral_prod _ hm)).trans_le ?_
    calc _ ≤ ∫⁻ u, (Ioo 0 r).indicator (fun _ => ENNReal.ofReal (A * (r ^ d)⁻¹) * ENNReal.ofReal A * (ENNReal.ofReal (r ^ ((d : ℝ) - 1)) * (∫⁻ z, ‖K.1 z‖ₑ) ^ 2)) u := by
          refine lintegral_mono_ae (hs.mono fun u hu => ?_)
          rw [lintegral_congr_ae (hu.mono fun y hy => by rw [hy])]
          simp only [KernelBand.wnsFn]
          by_cases h : u ∈ Ioo 0 r
          · simp only [indicator_of_mem h]
            refine (lintegral_conv_sq K χ hχ.height h.1).trans ?_
            rw [lintegral_scale K h.1]
            exact mul_le_mul' (mul_le_mul_right hmass _) (mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow h.1.le h.2.le hd1)) _)
          · simp [indicator_of_notMem h]
      _ = ENNReal.ofReal (A ^ 2 * (∫ z, ‖K.1 z‖) ^ 2) := by
          rw [lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo, sub_zero, ← ofReal_integral_norm_eq_lintegral_enorm hi, ← ENNReal.ofReal_pow (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have e : r ^ ((d : ℝ) - 1) * r = r ^ d := by rw [← Real.rpow_natCast, ← Real.rpow_add_one hr.ne', sub_add_cancel]
          calc _ = A ^ 2 * (∫ z, ‖K.1 z‖) ^ 2 * ((r ^ d)⁻¹ * (r ^ ((d : ℝ) - 1) * r)) := by ring
            _ = _ := by rw [e, inv_mul_cancel₀ (by positivity), mul_one]
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)] at key
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 key

omit [NeZero d] in
theorem continuous_bandVec (K : NoiseKernel d) {a : ℝ} (ha : 0 < a) : Continuous fun y : Space d => bandVec K.1 a 1 y := by
  obtain ⟨L, hL, h⟩ := HigherDimLFPP.exists_norm_bandVec_sub_sq_le K.2
  refine (LipschitzWith.of_dist_le_mul (K := (√L / a).toNNReal) fun y z => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  refine le_of_sq_le_sq ((h a ha 1 y z).trans (le_of_eq ?_)) (by positivity)
  rw [mul_pow, div_pow, Real.sq_sqrt hL]; ring

/-- **The coarse part.** `‖(κ_χ^{(0,1)} - κ_χ^{(0,r)}) - k_{r,1,x}‖ ≤ A Λ` if `‖k_y - k_x‖ ≤ Λ` on the support of `χ`. -/
theorem norm_coarse_le (K : NoiseKernel d) {A : ℝ} (b : Scale) (hb : b.1 ≤ 1) {x : Space d} {χ : Test d} (hχ : IsBumpAt A b.1 x χ) {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ y, ‖y - x‖ ≤ A * b.1 → ‖bandVec K.1 b.1 1 y - bandVec K.1 b.1 1 x‖ ≤ Λ) :
    ‖fineVector K ⟨1, zero_lt_one⟩ χ - fineVector K b χ - bandVec K.1 b.1 1 x‖ ≤ A * Λ := by
  have hUm : Measurable fun q : Space d × (ℝ × Space d) => bandKernel K.1 b.1 1 q.1 q.2 := by
    simp only [HigherDimLFPP.bandKernel, indicator_apply, HigherDimLFPP.scaleKernel]
    apply Measurable.ite (measurableSet_Ioo.preimage measurable_snd.fst)
    · exact (measurable_snd.fst.pow_const _).mul (K.2.continuous.measurable.comp
        (measurable_snd.fst.inv.smul (measurable_fst.sub measurable_snd.snd)))
    · exact measurable_const
  have hv : ∀ R : ℝ, ∃ C : ℝ, ∀ u : Space d, ‖u‖ ≤ R → ‖bandVec K.1 b.1 1 u‖ ^ 2 ≤ C := fun R =>
    ⟨Real.log (1 / b.1), fun u _ => (HigherDimLFPP.norm_bandVec_sq K.2 b.2 hb u).le⟩
  have hin := wns_integral_mul_inner hUm (fun u => HigherDimLFPP.coeFn_bandVec K.2 b.2 1 u) hv χ.continuous χ.hasCompactSupport (fineVector_sub_rep K b hb χ)
  set V := fineVector K ⟨1, zero_lt_one⟩ χ - fineVector K b χ with hV
  set k : Space d → WhiteNoiseIndex d := fun y => bandVec K.1 b.1 1 y with hk
  set g := V - k x with hg
  have hχi : Integrable χ := χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport
  have hii : ∀ g : WhiteNoiseIndex d, Integrable fun y => χ y * ⟪k y, g⟫ := fun g =>
    ((χ.continuous.mul ((continuous_bandVec K b.2).inner continuous_const)).integrable_of_hasCompactSupport χ.hasCompactSupport.mul_right)
  have e1 : ⟪g, g⟫ = ∫ y, χ y * ⟪k y - k x, g⟫ := by
    simp only [inner_sub_left, mul_sub]
    rw [integral_sub (hii g) (hχi.mul_const _), hin g, integral_mul_const, hχ.integral, one_mul, ← inner_sub_left]
  have h2 : ‖g‖ ^ 2 ≤ A * Λ * ‖g‖ := by
    rw [← real_inner_self_eq_norm_sq, e1]
    calc _ ≤ ∫ y, |χ y| * (Λ * ‖g‖) := by
          refine (Real.le_norm_self _).trans (norm_integral_le_of_norm_le (hχi.abs.mul_const _) (Eventually.of_forall fun y => ?_))
          rw [norm_mul, Real.norm_eq_abs]
          by_cases hy : χ y = 0
          · simp [hy]
          · exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hΛ y (hχ.supp y hy)) (norm_nonneg _))) (abs_nonneg _)
      _ = (∫ y, |χ y|) * (Λ * ‖g‖) := integral_mul_const _ _
      _ ≤ A * (Λ * ‖g‖) := mul_le_mul_of_nonneg_right hχ.mass (by positivity)
      _ = _ := by ring
  have hA : 0 ≤ A := (integral_nonneg fun y => abs_nonneg _).trans hχ.mass
  rcases (norm_nonneg g).eq_or_lt with h | h
  · rw [← h]; positivity
  · rw [sq] at h2; exact le_of_mul_le_mul_right h2 h

/-- **The coarse average**, first half. -/
theorem coarseAverage (K : NoiseKernel d) : CoarseAverage K := by
  intro A hA
  obtain ⟨L, hL, h⟩ := HigherDimLFPP.exists_norm_bandVec_sub_sq_le K.2
  set I := ∫ z, ‖K.1 z‖
  have hI : 0 ≤ I := integral_nonneg fun z => norm_nonneg _
  refine ⟨(A * I + A * (√L * A)) ^ 2 + 1, by positivity, fun {Ω} _ P S m x χ hχ => ?_⟩
  have e0 : ((m : ℝ≥0) : ℝ) = m := NNReal.coe_natCast m
  have hb : (scaleOf (m : ℝ)).1 ≤ 1 := scaleOf_le_one m.cast_nonneg
  have h1 : ‖fineVector K (scaleOf (m : ℝ)) χ‖ ≤ A * I :=
    le_of_sq_le_sq ((norm_fine_sq_le K hA (scaleOf (m : ℝ)) hχ).trans (mul_pow _ _ _).ge) (by positivity)
  have h2 := norm_coarse_le K (scaleOf (m : ℝ)) hb hχ (Λ := √L * A) (by positivity) fun y hy => by
    have hr := (scaleOf (m : ℝ)).2
    refine le_of_sq_le_sq ((h _ hr 1 y x).trans ?_) (by positivity)
    rw [div_le_iff₀ (by positivity), mul_pow, Real.sq_sqrt hL, mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) hL
  refine ⟨fineVector K ⟨1, zero_lt_one⟩ χ - bandVec K.1 (scaleOf (m : ℝ)).1 1 x, ?_, ?_⟩
  · have e : fineVector K ⟨1, zero_lt_one⟩ χ - bandVec K.1 (scaleOf (m : ℝ)).1 1 x =
        fineVector K (scaleOf (m : ℝ)) χ + (fineVector K ⟨1, zero_lt_one⟩ χ - fineVector K (scaleOf (m : ℝ)) χ - bandVec K.1 (scaleOf (m : ℝ)).1 1 x) := by abel
    rw [e]
    have h3 := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add h1 h2)) 2
    linarith
  · have h3 := sharp_ae_eq S (m : ℝ≥0) x
    rw [e0] at h3
    filter_upwards [S.fine.ae_pairing χ, h3, S.whiteNoise.sub_ae (fineVector K ⟨1, zero_lt_one⟩ χ) (bandVec K.1 (scaleOf (m : ℝ)).1 1 x)] with ω a1 a2 a3
    rw [a1, a2, a3]

/-- **The coarse average**, second half. -/
theorem coarseOsc (K : NoiseKernel d) : CoarseOsc K := by
  intro A hA
  obtain ⟨L, hL, h⟩ := HigherDimLFPP.exists_norm_bandVec_sub_sq_le K.2
  refine ⟨L * A ^ 2 + 1, by positivity, fun {Ω} _ P S m x x' hx => ?_⟩
  have e0 : ((m : ℝ≥0) : ℝ) = m := NNReal.coe_natCast m
  have hr := (scaleOf (m : ℝ)).2
  refine ⟨bandVec K.1 (scaleOf (m : ℝ)).1 1 x - bandVec K.1 (scaleOf (m : ℝ)).1 1 x', ?_, ?_⟩
  · refine (h _ hr 1 x x').trans ?_
    rw [div_le_iff₀ (by positivity)]
    have h1 : ‖x - x'‖ ^ 2 ≤ A ^ 2 * (scaleOf (m : ℝ)).1 ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hx 2
    nlinarith [mul_le_mul_of_nonneg_left h1 hL, sq_nonneg (scaleOf (m : ℝ)).1]
  · have h3 := sharp_ae_eq S (m : ℝ≥0) x
    have h4 := sharp_ae_eq S (m : ℝ≥0) x'
    rw [e0] at h3 h4
    filter_upwards [h3, h4, S.whiteNoise.sub_ae (bandVec K.1 (scaleOf (m : ℝ)).1 1 x) (bandVec K.1 (scaleOf (m : ℝ)).1 1 x')] with ω a1 a2 a3
    rw [a1, a2, a3]

end AllChargeCovariance.Coa
