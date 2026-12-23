import NonposCharge.Proofs.S08SmoFld
import NonposCharge.Proofs.S08SmoSup

/-!
# Lemma 13.5 (`lem:smoothing`): local smoothing
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric PositiveQMetric.S01 HigherDimLQGMetric
open scoped NNReal

namespace NonposCharge.Proofs

namespace S08Smo

open S13Res

variable {d : ℕ} {K : NoiseKernel d}

theorem tendsto_two_rpow {t : ℕ → ℝ≥0} (ht : ∀ n : ℕ, (n : ℝ≥0) ≤ t n) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n => (2 : ℝ) ^ (-(c * (t n : ℝ)))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => (t n : ℝ)) atTop atTop := tendsto_atTop_mono (fun n => by exact_mod_cast ht n) tendsto_natCast_atTop_atTop
  exact (tendsto_rpow_atBot_of_base_gt_one 2 (by norm_num)).comp (tendsto_neg_atTop_atBot.comp (h1.const_mul_atTop hc))

variable [NeZero d] (Ψ : ResidKernel K) {θ : Test d} (hθ : IsCutoff θ)
include hθ

omit [NeZero d] in
theorem integral_cut (t : ℝ≥0) : ∫ z, Ψ.cut θ t z = 1 - ∫ z, rem Ψ θ t z := by
  have h1 : Integrable (Ψ.cut θ t : Space d → ℝ) := integrable_testOn _
  obtain ⟨A, hA0, hA⟩ := exists_rem_adm Ψ hθ
  have h2 : Integrable (rem Ψ θ t) := Adm.integrable ⟨continuous_rem Ψ θ t, hA t t.2⟩
  have h3 := integral_dil_sub Ψ (t : ℝ) 0
  rw [integral_sub_left_eq_self (Ψ.dil t) volume 0] at h3
  have h4 : Integrable (Ψ.dil t) := (h1.add h2).congr (Eventually.of_forall fun z => cut_add_rem Ψ θ t z)
  rw [← h3, ← integral_sub h4 h2]
  exact integral_congr_ae (Eventually.of_forall fun z => by simp only [← cut_add_rem Ψ θ t z]; ring)

omit [NeZero d] in
theorem cut_eq_zero {t : ℝ≥0} {z : Space d} (hz : (2 : ℝ) ^ (-(1 / 2 * (t : ℝ))) < ‖z‖) : Ψ.cut θ t z = 0 := by
  have h1 : 1 < ‖(2 : ℝ) ^ ((t : ℝ) / 2) • z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h2 := mul_lt_mul_of_pos_left hz (by positivity : 0 < (2 : ℝ) ^ ((t : ℝ) / 2))
    rwa [← Real.rpow_add two_pos, show (t : ℝ) / 2 + -(1 / 2 * (t : ℝ)) = 0 by ring, Real.rpow_zero] at h2
  change θ ((2 : ℝ) ^ ((t : ℝ) / 2) • z) * _ = 0
  rw [hθ.zero _ h1, zero_mul]

omit [NeZero d] in
theorem exists_cut_L1 : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0, ∫ z, |Ψ.cut θ t z| ≤ C := by
  obtain ⟨C, hC0, hC, -⟩ := exists_bounds Ψ
  have hI0 : 0 ≤ ∫ z : Space d, wt z := integral_nonneg fun z => (wt_pos z).le
  refine ⟨C * ∫ z : Space d, wt z, by positivity, fun t => ?_⟩
  have hq : 0 < (2 : ℝ) ^ (t : ℝ) := by positivity
  have h1 : Integrable fun z : Space d => C * (((2 : ℝ) ^ (t : ℝ)) ^ d * wt ((2 : ℝ) ^ (t : ℝ) • z)) :=
    ((integrable_wt.comp_smul hq.ne').const_mul _).const_mul _
  refine (integral_mono (integrable_testOn (Ψ.cut θ t)).abs h1 fun z => ?_).trans (le_of_eq ?_)
  · change |θ ((2 : ℝ) ^ ((t : ℝ) / 2) • z) * Ψ.dil t z| ≤ _
    have h2 := hθ.mem_Icc ((2 : ℝ) ^ ((t : ℝ) / 2) • z)
    rw [abs_mul, abs_of_nonneg h2.1, dil_eq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((2 : ℝ) ^ (t : ℝ)) ^ d)]
    refine (mul_le_of_le_one_left (by positivity) h2.2).trans ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ((hC _).trans (mul_le_mul_of_nonneg_left ?_ hC0)) (by positivity)
    simpa using decay_scale le_rfl ((2 : ℝ) ^ (t : ℝ) • z)
  · rw [integral_const_mul, integral_const_mul, Measure.integral_comp_smul_of_nonneg volume (wt : Space d → ℝ) _ (hR := hq.le),
      finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, mul_inv_cancel_left₀ (by positivity)]

omit [NeZero d] in
/-- **Lemma 13.5 (a).** -/
theorem smoothing_continuous {t : ℕ → ℝ≥0} (ht : ∀ n : ℕ, (n : ℝ≥0) ≤ t n) (f : C(Space d, ℝ)) :
    TendstoLocallyUniformly (fun n => ⇑(smoothC (Ψ.cut θ (t n)) (ofCont f))) f atTop := by
  obtain ⟨C, hC0, hC⟩ := exists_cut_L1 Ψ hθ
  obtain ⟨B, hB0, hB⟩ := exists_integral_rem_le Ψ hθ
  rw [Metric.tendstoLocallyUniformly_iff]
  intro ε hε x₀
  set η := ε / (4 * (C + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.1 (f.continuous.continuousAt (x := x₀)) η hη0
  refine ⟨Metric.ball x₀ (δ / 2), Metric.ball_mem_nhds _ (by positivity), ?_⟩
  have h1 : Tendsto (fun n => B * (2 : ℝ) ^ (-(1 / 8 * (t n : ℝ))) * (|f x₀| + η)) atTop (𝓝 0) := by
    simpa using ((tendsto_two_rpow ht (c := 1 / 8) (by norm_num)).const_mul B).mul_const (|f x₀| + η)
  filter_upwards [(tendsto_two_rpow ht (c := 1 / 2) (by norm_num)).eventually (gt_mem_nhds (half_pos hδ0)),
    h1.eventually (gt_mem_nhds (half_pos hε))] with n h2 h3 y hy
  have hy1 : |f y - f x₀| < η := hδ (lt_trans (Metric.mem_ball.1 hy) (by linarith))
  have hy2 : |f y| ≤ |f x₀| + η := by linarith [abs_sub_abs_le_abs_sub (f y) (f x₀)]
  have hci : Integrable (Ψ.cut θ (t n) : Space d → ℝ) := integrable_testOn _
  have e1 : smoothC (Ψ.cut θ (t n)) (ofCont f) y = ∫ z, Ψ.cut θ (t n) z * f (y - z) := by
    rw [smoothC_ofCont, ← integral_sub_left_eq_self (fun z => Ψ.cut θ (t n) z * f (y - z)) volume y]
    simp only [sub_sub_cancel]
  have hpi : Integrable fun z => Ψ.cut θ (t n) z * f (y - z) :=
    ((Ψ.cut θ (t n)).continuous.mul (f.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (Ψ.cut θ (t n)).hasCompactSupport.mul_right
  have e2 : smoothC (Ψ.cut θ (t n)) (ofCont f) y - f y = (∫ z, Ψ.cut θ (t n) z * (f (y - z) - f y)) - (∫ z, rem Ψ θ (t n) z) * f y := by
    have h4 : (fun z => Ψ.cut θ (t n) z * (f (y - z) - f y)) = fun z => Ψ.cut θ (t n) z * f (y - z) - Ψ.cut θ (t n) z * f y := by
      funext z; ring
    rw [e1, h4, integral_sub hpi (hci.mul_const _), integral_mul_const, integral_cut Ψ hθ]; ring
  have h5 : |∫ z, Ψ.cut θ (t n) z * (f (y - z) - f y)| ≤ C * (2 * η) := by
    have h6 : ∀ z, ‖Ψ.cut θ (t n) z * (f (y - z) - f y)‖ ≤ |Ψ.cut θ (t n) z| * (2 * η) := by
      intro z
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases hz : (2 : ℝ) ^ (-(1 / 2 * (t n : ℝ))) < ‖z‖
      · rw [cut_eq_zero Ψ hθ hz]; simp
      · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have h7 : dist (y - z) x₀ < δ := by
          rw [dist_eq_norm, show y - z - x₀ = (y - x₀) - z by abel]
          have h8 := mem_ball_iff_norm.1 hy
          linarith [norm_sub_le (y - x₀) z, not_lt.1 hz]
        have h9 : |f (y - z) - f x₀| < η := hδ h7
        have := abs_sub_le (f (y - z)) (f x₀) (f y)
        rw [abs_sub_comm (f x₀)] at this
        linarith
    refine (norm_integral_le_of_norm_le (hci.abs.mul_const _) (Eventually.of_forall h6)).trans ?_
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hC _) (by positivity)
  have h10 : |(∫ z, rem Ψ θ (t n) z) * f y| ≤ B * (2 : ℝ) ^ (-(1 / 8 * (t n : ℝ))) * (|f x₀| + η) := by
    rw [abs_mul]; exact mul_le_mul (hB _) hy2 (abs_nonneg _) (by positivity)
  have h11 : C * (2 * η) ≤ ε / 2 := by
    rw [hη, show C * (2 * (ε / (4 * (C + 1)))) = ε / 2 * (C / (C + 1)) by field_simp; ring]
    exact mul_le_of_le_one_right (by positivity) (by rw [div_le_one (by positivity)]; linarith)
  rw [dist_comm, Real.dist_eq, e2]
  exact (abs_sub _ _).trans_lt (by linarith)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The difference field: `X_t = (Ψ_t - ψ_t) * (H_{0,∞} + g)`. -/
theorem exists_diff_field (S : Setup K P) {Y : ℝ≥0 → Ω → C(Space d, ℝ)} (hY : IsResidField S Ψ Y) (t : ℝ≥0) :
    ∃ X : Space d → Ω → ℝ, (∀ ω, Continuous fun x => X x ω) ∧ (∀ x, Measurable (X x)) ∧ (∀ x, X x =ᵐ[P] S.W (rvec Ψ θ t x)) ∧
      ∀ᵐ ω ∂P, ∀ x, smoothC (Ψ.cut θ t) (S.h ω) x - Y t ω x = S.sphereConst ω * (∫ z, rem Ψ θ t z) - X x ω := by
  obtain ⟨V, hVc, hVm, hV, -, hVl⟩ := exists_conv Ψ S t
  have hχ : ∀ᶠ y in 𝓝 (0 : Space d), θ y = 1 := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : Space d) (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
    exact hθ.one y (by simpa using hy)
  refine ⟨fun x ω => V x ω - fineCoarseSum S.Hfine S.g ω (cutAt Ψ θ t x), fun ω => (hVc ω).sub
    ((fineCoarseSum S.Hfine S.g ω).continuous.comp (continuous_transTest _)), fun x => (hVm x).sub ?_, fun x => ?_, ?_⟩
  · exact (measurable_distOn_apply (cutAt Ψ θ t x)).comp S.isPrePinned.measurable
  · filter_upwards [hV x, S.isPrePinned.ae_pairing (cutAt Ψ θ t x),
      S.whiteNoise.sub_ae (cvec K (nice_dil Ψ t.2) x) (prePinnedVector K (cutAt Ψ θ t x))] with ω h1 h2 h3
    rw [h1, h2, rvec, h3]
  · filter_upwards [hY.ae_lim t θ hχ, hVl θ hχ.self_of_nhds] with ω h1 h2 x
    have h3 := (h2 x).sub ((tendsto_integral_cutTest Ψ t.2 θ hχ.self_of_nhds x).const_mul (S.sphereConst ω))
    have h4 := h1 x
    simp_rw [h_apply] at h4
    have h5 : Y t ω x = V x ω - S.sphereConst ω * 1 := tendsto_nhds_unique h4 h3
    have h6 : ∫ z, cutAt Ψ θ t x z = 1 - ∫ z, rem Ψ θ t z := by
      simp_rw [cutAt_apply]
      rw [integral_sub_left_eq_self (fun z => Ψ.cut θ t z) volume x, integral_cut Ψ hθ]
    change S.h ω (cutAt Ψ θ t x) - _ = _
    rw [h_apply, h5, h6]; ring

/-- **Lemma 13.5 (b).** -/
theorem smoothing_field (S : Setup K P) {Y : ℝ≥0 → Ω → C(Space d, ℝ)} (hY : IsResidField S Ψ Y) {t : ℕ → ℝ≥0} (ht : ∀ n : ℕ, (n : ℝ≥0) ≤ t n) :
    ∀ᵐ ω ∂P, TendstoLocallyUniformly (fun n => ⇑(smoothC (Ψ.cut θ (t n)) (S.h ω) - Y (t n) ω)) (fun _ => (0 : ℝ)) atTop := by
  choose X hXc hXm hX hXe using fun n => exists_diff_field Ψ hθ S hY (t n)
  obtain ⟨B, hB0, hB⟩ := exists_integral_rem_le Ψ hθ
  have hbox : ∀ᵐ ω ∂P, ∀ M : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z ∈ HigherDimLFPP.Osc.box (0 : Space d) M, |X n z ω| < ε := by
    refine ae_all_iff.2 fun M => ?_
    have hρ : 0 ≤ √(d : ℝ) * (M : ℝ) := by positivity
    obtain ⟨Λ, hΛ0, hΛ⟩ := exists_rvec_lip Ψ hθ hρ
    obtain ⟨D, hD0, hD⟩ := exists_rvec_norm Ψ hθ hρ
    refine ae_box_tendsto S.whiteNoise (v := fun n => rvec Ψ θ (t n)) (t := fun n => (t n : ℝ)) hXc hXm hX (fun n => by exact_mod_cast ht n)
      (Nat.cast_nonneg M) hD0 hΛ0 (fun n hn z hz => ?_) fun n z w hz hw => hΛ (t n) z w hz hw
    exact hD (t n) (lt_of_lt_of_le (by exact_mod_cast hn) (ht n)) z hz
  filter_upwards [hbox, ae_all_iff.2 hXe] with ω h1 h2
  rw [Metric.tendstoLocallyUniformly_iff]
  intro ε hε x₀
  obtain ⟨M, hM⟩ := exists_nat_gt ‖x₀‖
  refine ⟨Metric.ball 0 M, Metric.isOpen_ball.mem_nhds (by simpa using hM), ?_⟩
  have h3 : Tendsto (fun n => |S.sphereConst ω| * (B * (2 : ℝ) ^ (-(1 / 8 * (t n : ℝ))))) atTop (𝓝 0) := by
    simpa using ((tendsto_two_rpow ht (c := 1 / 8) (by norm_num)).const_mul B).const_mul |S.sphereConst ω|
  filter_upwards [h1 M (ε / 2) (half_pos hε), h3.eventually (gt_mem_nhds (half_pos hε))] with n h4 h5 y hy
  have hy' : y ∈ HigherDimLFPP.Osc.box (0 : Space d) M := fun i => by
    have h6 := PiLp.norm_apply_le y i
    rw [Real.norm_eq_abs] at h6
    simpa using h6.trans (mem_ball_zero_iff.1 hy).le
  rw [dist_comm, Real.dist_eq, sub_zero, ContinuousMap.sub_apply, h2 n y]
  have h7 : |S.sphereConst ω * ∫ z, rem Ψ θ (t n) z| ≤ |S.sphereConst ω| * (B * (2 : ℝ) ^ (-(1 / 8 * (t n : ℝ)))) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)
  exact (abs_sub _ _).trans_lt (by linarith [h4 y hy'])

end S08Smo

variable {d : ℕ} [NeZero d]

/-- **Lemma 13.5** (`lem:smoothing`). -/
theorem local_smoothing (hd : 3 ≤ d) (K : NoiseKernel d) (Ψ : ResidKernel K) {θ : Test d} (hθ : IsCutoff θ)
    {t : ℕ → ℝ≥0} (ht : ∀ n : ℕ, (n : ℝ≥0) ≤ t n) :
    (∀ f : C(Space d, ℝ), TendstoLocallyUniformly (fun n => ⇑(smoothC (Ψ.cut θ (t n)) (ofCont f))) f atTop) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (Y : ℝ≥0 → Ω → C(Space d, ℝ)), IsResidField S Ψ Y →
      ∀ᵐ ω ∂P, TendstoLocallyUniformly (fun n => ⇑(smoothC (Ψ.cut θ (t n)) (S.h ω) - Y (t n) ω)) (fun _ => (0 : ℝ)) atTop :=
  ⟨S08Smo.smoothing_continuous Ψ hθ ht, fun S _ hY => S08Smo.smoothing_field Ψ hθ S hY ht⟩

end NonposCharge.Proofs
