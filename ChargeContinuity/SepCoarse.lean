import ChargeContinuity.SepTaylor
import NonposCharge.Defs.Field

/-!
# The large scales are small on small windows

`h = X + g` (modulo constants), `X = H_{0,∞}` the stationary field with the scales below one, `g` the smooth field of the scales above one (`NonposCharge.Setup`). In the white noise: `h` has the integrand `testNoiseVector K φ`, `X` has `fineVector K 1 φ`, `g` has their difference.

* `inner_fine_rest`: `X` and `g` are orthogonal on test functions of integral zero.
* `rest_small`: for every `η > 0` and `R` there is `ρ > 0` such that the variance of `(g, φ)` is at most `η` times the variance of `(h, φ)` for all `φ` of integral zero with support in a ball of radius at most `ρ` in `B(0,R)`.

This is the norm comparison at the end of Section 1.3, in the only form which is needed. Proof without Fourier transform of the kernel: `g` is almost surely smooth, so with probability more than `1/2` its derivatives are at most `m` near `B(0,R)`, and then `|(g,φ)| ≤ C m r ‖φ‖`. A centered Gaussian variable which is at most `t` with probability more than `1/2` has variance at most `4t²`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace
open HigherDimLFPP (Rd IsWhiteNoise)
open HigherDimLQGMetric
open PositiveQMetric (NoiseKernel Scale fineVector testNoiseVector test_allScale_pairable WhiteNoiseIndex)

namespace ChargeContinuity.Sep

variable {d : ℕ}

local notation "smth" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- the scale one -/
def one : Scale := ⟨1, zero_lt_one⟩

theorem inner_fine_rest [NeZero d] (K : NoiseKernel d) (ψ φ : TestRd0 d) : ⟪fineVector K one ψ.1, testNoiseVector K φ - fineVector K one φ.1⟫ = 0 := by
  obtain ⟨M, D, hφ⟩ := exists_isBddSupp_testOn φ.1
  have h1 : (testNoiseVector K φ : ℝ × Rd d → ℝ) =ᵐ[volume] PositiveQMetric.KernelBand.wnsFn K (Ioi 0) (φ.1 : Rd d → ℝ) := by
    rw [← PositiveQMetric.KernelBand.bandFun_posM_sub_eq_wnsFn K hφ]
    exact (test_allScale_pairable K φ).coeFn_toLp
  have h2 : (fineVector K one φ.1 : ℝ × Rd d → ℝ) =ᵐ[volume] PositiveQMetric.KernelBand.wnsFn K (Ioo 0 1) (φ.1 : Rd d → ℝ) := (PositiveQMetric.KernelBand.memLp_wnsFn_fine K one.2 φ.1).coeFn_toLp
  have h3 : (fineVector K one ψ.1 : ℝ × Rd d → ℝ) =ᵐ[volume] PositiveQMetric.KernelBand.wnsFn K (Ioo 0 1) (ψ.1 : Rd d → ℝ) := (PositiveQMetric.KernelBand.memLp_wnsFn_fine K one.2 ψ.1).coeFn_toLp
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h1, h2, h3, Lp.coeFn_sub (testNoiseVector K φ) (fineVector K one φ.1)] with p h1 h2 h3 h4
  rw [h4, Pi.sub_apply, h1, h2, h3, PositiveQMetric.KernelBand.wnsFn_eq_indicator K (Ioo_subset_Ioi_self : Ioo (0 : ℝ) 1 ⊆ Ioi 0) (φ.1 : Rd d → ℝ), PositiveQMetric.KernelBand.wnsFn_eq_indicator K (Ioo_subset_Ioi_self : Ioo (0 : ℝ) 1 ⊆ Ioi 0) (ψ.1 : Rd d → ℝ)]
  by_cases hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set (Rd d))
  · rw [indicator_of_mem hp (PositiveQMetric.KernelBand.wnsFn K (Ioi 0) (φ.1 : Rd d → ℝ)), sub_self, inner_zero_right]; rfl
  · rw [indicator_of_notMem hp (PositiveQMetric.KernelBand.wnsFn K (Ioi 0) (ψ.1 : Rd d → ℝ)), inner_zero_left]; rfl

/-- a centered Gaussian variable which is small with probability more than `1/2` has small variance -/
theorem var_le_of_smallBall {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → ℝ} {v : ℝ≥0} (hN : HasLaw N (gaussianReal 0 v) P) {t : ℝ}
    (h : ENNReal.ofReal (1 / 2) < P {ω | |N ω| ≤ t}) : (v : ℝ) ≤ 4 * t ^ 2 := by
  by_contra hv
  rw [not_le] at hv
  have hv0 : 0 < (v : ℝ) := lt_of_le_of_lt (by positivity) hv
  have hvne : v ≠ 0 := fun h => by simp [h] at hv0
  have e : P {ω | |N ω| ≤ t} = gaussianReal 0 v (Icc (-t) t) := by
    rw [← hN.map_eq, Measure.map_apply_of_aemeasurable hN.aemeasurable measurableSet_Icc]
    congr 1; ext ω; simp [abs_le]
  have h1 : gaussianReal 0 v (Icc (-t) t) ≤ ENNReal.ofReal ((√(2 * Real.pi * v))⁻¹ * (2 * t)) := by
    rw [gaussianReal_apply _ hvne]
    calc _ ≤ ∫⁻ _ in Icc (-t) t, ENNReal.ofReal (√(2 * Real.pi * v))⁻¹ := by
          refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
          rw [gaussianPDFReal]
          refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
          rw [neg_div]; exact neg_nonpos.2 (by positivity)
      _ = _ := by
          rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; ring
  have h2 : (√(2 * Real.pi * v))⁻¹ * (2 * t) ≤ 1 / 2 := by
    have h3 : 4 * t ≤ √(2 * Real.pi * v) := by
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith [Real.pi_gt_three]
    rw [inv_mul_le_iff₀ (Real.sqrt_pos.2 (by positivity))]; linarith
  rw [e] at h
  exact absurd (h.trans_le h1) (not_lt.2 (ENNReal.ofReal_le_ofReal h2))

theorem cutoff_mul_bound {χ : Rd d → ℝ} (hχ : ContDiff ℝ smth χ) (hχs : tsupport χ ⊆ Metric.closedBall 0 4) {n : ℕ} {B' : ℝ} (hB'0 : 0 ≤ B') (hB' : ∀ k ≤ n, ∀ x, ‖iteratedFDeriv ℝ k χ x‖ ≤ B')
    {G : Rd d → ℝ} (hG : ContDiff ℝ smth G) {N : ℝ} (hN : 0 ≤ N) (hGN : ∀ k ≤ n, ∀ w : Rd d, ‖w‖ ≤ 4 → ‖iteratedFDeriv ℝ k G w‖ ≤ N) :
    ∀ k ≤ n, ∀ w, ‖iteratedFDeriv ℝ k (fun w => χ w * G w) w‖ ≤ 2 ^ n * B' * N := by
  intro k hk w
  have hFs : tsupport (fun w => χ w * G w) ⊆ Metric.closedBall 0 4 := (tsupport_mul_subset_left (f := χ) (g := G)).trans hχs
  by_cases hw : ‖w‖ ≤ 4
  · refine (norm_iteratedFDeriv_mul_le hχ hG w (n := k) (by exact_mod_cast le_top)).trans ?_
    calc _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (B' * N) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [mul_assoc]
          have hi' := Finset.mem_range.1 hi
          exact mul_le_mul_of_nonneg_left (mul_le_mul (hB' i (by omega) w) (hGN _ (by omega) w hw) (norm_nonneg _) hB'0) (by positivity)
      _ = 2 ^ k * (B' * N) := by
          rw [← Finset.sum_mul]; congr 1
          exact_mod_cast Nat.sum_range_choose k
      _ ≤ 2 ^ n * (B' * N) := by gcongr; norm_num
      _ = _ := by ring
  · have : iteratedFDeriv ℝ k (fun w => χ w * G w) w = 0 := image_eq_zero_of_notMem_tsupport fun h => hw (by simpa using hFs (tsupport_iteratedFDeriv_subset k h))
    rw [this, norm_zero]; positivity

/-- one cancellation: a smooth function seen by test functions of integral zero in a ball of radius `r` -/
theorem shift_small (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ {L : Rd d → ℝ} {B : ℝ}, ContDiff ℝ smth L → 0 ≤ B → (∀ k ≤ 2 * (d / 2 + 1), ∀ x, ‖iteratedFDeriv ℝ k L x‖ ≤ B) →
    ∀ (z : Rd d) (r : ℝ), 0 < r → r ≤ 1 → ∀ φ : TestRd0 d, tsupport φ.1 ⊆ Metric.closedBall z r → |∫ x, φ.1 x * L x| ≤ C * B * r * logNorm φ.1 := by
  obtain ⟨χ, hχ, hχc, hχ1, hχs⟩ := exists_cutoff (d := d)
  obtain ⟨C₀, hC₀, hcm⟩ := exists_isCMBounded_quantDeriv hd (Metric.closedBall (0 : Rd d) 4) measurableSet_closedBall measure_closedBall_lt_top.ne
  set n := 2 * (d / 2 + 1) with hn
  obtain ⟨B', hB'0, hB'⟩ := exists_deriv_bound hχ hχc n
  refine ⟨C₀ * (2 ^ n * B' * 4 + 1), by positivity, ?_⟩
  intro L B hL hB hLB z r hr hr1 φ hφ
  let Φ : TestRd0 d := testAffinePull0 r⁻¹ (-(r⁻¹ • z)) φ
  have hΦ : tsupport Φ.1 ⊆ Metric.closedBall 0 1 := tsupport_pull hr hφ
  have eφ : testAffinePull r z Φ.1 = φ.1 := by
    change testAffinePull r z (testAffinePull r⁻¹ (-(r⁻¹ • z)) φ.1) = φ.1
    rw [testAffinePull_testAffinePull, mul_inv_cancel₀ hr.ne', smul_neg, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, neg_add_cancel, testAffinePull_one_zero, ContinuousLinearMap.id_apply]
  let G : Rd d → ℝ := fun u => L (z + r • u) - L z
  have hGs : ContDiff ℝ smth fun u : Rd d => L (z + r • u) := hL.comp (contDiff_const.add (contDiff_id.const_smul r))
  have hG : ContDiff ℝ smth G := hGs.sub contDiff_const
  have hGN : ∀ k ≤ n, ∀ w : Rd d, ‖w‖ ≤ 4 → ‖iteratedFDeriv ℝ k G w‖ ≤ 4 * B * r := by
    intro k hk w hw
    rcases k with _ | k
    · rw [norm_iteratedFDeriv_zero]
      have h1 := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := Set.univ) (f := L) (C := B) (fun x _ => (hL.differentiable (by simp)) x)
        (fun x _ => by rw [← norm_iteratedFDeriv_one]; exact hLB 1 (by omega) x) convex_univ (mem_univ z) (mem_univ (z + r • w))
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs r, abs_of_pos hr] at h1
      calc _ ≤ _ := h1
        _ ≤ B * (r * 4) := by gcongr
        _ = _ := by ring
    · have hle : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ smth := by exact_mod_cast le_top
      have e2 : iteratedFDeriv ℝ (k + 1) G w = iteratedFDeriv ℝ (k + 1) (fun u : Rd d => L (z + r • u)) w := by
        have h3 := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := k + 1) (x := w) (f := fun u : Rd d => L (z + r • u)) (g := fun _ => L z) (hGs.of_le hle).contDiffAt contDiffAt_const
        rw [iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, sub_zero] at h3
        exact h3
      rw [e2]
      refine (norm_iteratedFDeriv_affine hL z r (k + 1) w).trans ?_
      rw [abs_of_pos hr]
      calc _ ≤ r * B := mul_le_mul (pow_le_of_le_one hr.le hr1 (by omega)) (hLB _ hk _) (norm_nonneg _) hr.le
        _ ≤ _ := by nlinarith [mul_nonneg hr.le hB]
  let F : Rd d → ℝ := fun w => χ w * G w
  have hF : ContDiff ℝ smth F := hχ.mul hG
  have hFs : tsupport F ⊆ Metric.closedBall 0 4 := (tsupport_mul_subset_left (f := χ) (g := G)).trans hχs
  have hder := cutoff_mul_bound hχ hχs hB'0 hB' hG (N := 4 * B * r) (by positivity) hGN
  have hmain := hcm hF hχc.mul_right hFs (M := 2 ^ n * B' * (4 * B * r)) (by positivity) (fun x => by
    have := hder 0 (Nat.zero_le _) x
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this) (hder n le_rfl) Φ
  have hΦ0 : ∫ u, Φ.1 u = 0 := Φ.2
  have e1 : ∫ x, φ.1 x * L x = r ^ d * ∫ u, F u * Φ.1 u := by
    rw [integral_eq_pow_mul_integral_comp_affinePt _ hr z]
    congr 1
    have h1 : ∀ u, φ.1 (r • u + z) * L (r • u + z) = F u * Φ.1 u + L z * Φ.1 u := by
      intro u
      have h2 : φ.1 (r • u + z) = Φ.1 u := by rw [← eφ, testAffinePull_apply_affinePt hr.ne']
      rw [h2, add_comm (r • u) z]
      by_cases hu : u ∈ tsupport Φ.1
      · have h3 := hΦ hu
        rw [mem_closedBall_zero_iff] at h3
        simp only [F, G, hχ1 u (by linarith)]; ring
      · simp [image_eq_zero_of_notMem_tsupport hu]
    simp only [h1]
    have h3 : Integrable fun u => F u * Φ.1 u := (hF.continuous.mul Φ.1.continuous).integrable_of_hasCompactSupport (Φ.1.hasCompactSupport.mul_left)
    rw [integral_add h3 ((integrable_testOn Φ.1).const_mul _), integral_const_mul, hΦ0, mul_zero, add_zero]
  have e2 : logNorm φ.1 = r ^ d * logNorm Φ.1 := by rw [← logNorm_pull hr z, eφ]
  rw [e1, e2, abs_mul, abs_of_pos (pow_pos hr d)]
  have h0 : 0 ≤ B * r * logNorm Φ.1 := mul_nonneg (by positivity) (logNorm_nonneg _)
  calc _ ≤ r ^ d * (C₀ * (2 ^ n * B' * (4 * B * r)) * logNorm Φ.1) := mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = r ^ d * (C₀ * (2 ^ n * B' * 4) * (B * r * logNorm Φ.1)) := by ring
    _ ≤ r ^ d * (C₀ * (2 ^ n * B' * 4 + 1) * (B * r * logNorm Φ.1)) := by gcongr; linarith
    _ = _ := by ring

/-- **The large scales are small on small windows.** -/
theorem rest_small [NeZero d] (K : NoiseKernel d) (R : ℝ) {η : ℝ} (hη : 0 < η) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ (z : Rd d) (φ : TestRd0 d), tsupport φ.1 ⊆ Metric.closedBall z ρ → tsupport φ.1 ⊆ Metric.closedBall 0 R →
    ‖testNoiseVector K φ - fineVector K one φ.1‖ ^ 2 ≤ η * logNorm φ.1 ^ 2 := by
  have hd : 1 ≤ d := NeZero.one_le
  obtain ⟨Ω, _, P, ⟨S⟩⟩ := NonposCharge.Setup.exists_probabilitySpace hd K
  have hP := S.isProbabilityMeasure
  obtain ⟨C, hC, hsm⟩ := shift_small hd
  set n := 2 * (d / 2 + 1) with hn
  -- a cutoff which is one on the ball of radius `R`
  let θ : ContDiffBump (0 : Rd d) := ⟨max R 1, max R 1 + 1, by positivity, by linarith⟩
  let A : ℕ → Set Ω := fun m => {ω | ContDiff ℝ smth (S.g ω) ∧ ∀ k ≤ n, ∀ x, ‖iteratedFDeriv ℝ k (fun x => θ x * S.g ω x) x‖ ≤ m}
  have hAm : Monotone A := fun m m' hmm ω hω => ⟨hω.1, fun k hk x => (hω.2 k hk x).trans (by exact_mod_cast hmm)⟩
  have hAu : P (⋃ m, A m) = 1 := by
    rw [← measure_univ (μ := P)]
    refine measure_congr ?_
    filter_upwards [S.ae_contDiff_g] with ω hω
    refine eq_true (mem_iUnion.2 ?_)
    obtain ⟨B, -, hB⟩ := exists_deriv_bound (L := fun x => θ x * S.g ω x) (θ.contDiff.mul hω) θ.hasCompactSupport.mul_right n
    obtain ⟨m, hm⟩ := exists_nat_ge B
    exact ⟨m, hω, fun k hk x => (hB k hk x).trans hm⟩
  obtain ⟨m, hm⟩ : ∃ m, ENNReal.ofReal (1 / 2) < P (A m) := by
    have h1 := tendsto_measure_iUnion_atTop (μ := P) hAm
    rw [hAu] at h1
    refine (h1.eventually (lt_mem_nhds ?_)).exists
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by norm_num)
  refine ⟨min 1 (√η / (2 * C * m + 1)), by positivity, ?_⟩
  set ρ := min 1 (√η / (2 * C * m + 1)) with hρ
  have hρ0 : 0 < ρ := by positivity
  intro z φ hφ hφR
  set v := testNoiseVector K φ - fineVector K one φ.1 with hv
  have hlaw : HasLaw (S.W v) (gaussianReal 0 (‖v‖ ^ 2).toNNReal) P := S.whiteNoise.hasLaw_single v
  have hlin : (fun ω => ofCont (S.g ω) φ.1) =ᵐ[P] S.W v := by
    have h1 := S.isPrePinned.ae_pairing φ.1
    have h2 := S.fine.ae_pairing φ.1
    have h3 := S.whiteNoise.sub_ae (testNoiseVector K φ) (fineVector K one φ.1)
    filter_upwards [h1, h2, h3] with ω h1 h2 h3
    rw [PositiveQMetric.prePinnedVector, φ.2, zero_smul, sub_zero, PositiveQMetric.smoothPinnedTest_of_integral_zero] at h1
    change S.Hfine ω φ.1 + ofCont (S.g ω) φ.1 = _ at h1
    rw [h3, ← h1]
    change _ = _ - S.W (fineVector K ⟨1, zero_lt_one⟩ φ.1) ω
    rw [← h2]; ring
  have hsmall : ∀ ω ∈ A m, |ofCont (S.g ω) φ.1| ≤ C * m * ρ * logNorm φ.1 := by
    intro ω hω
    have e : ofCont (S.g ω) φ.1 = ∫ x, φ.1 x * (θ x * S.g ω x) := by
      rw [ofCont_apply]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ tsupport φ.1
      · have h1 : θ x = 1 := θ.one_of_mem_closedBall (Metric.closedBall_subset_closedBall (le_max_left _ _) (hφR hx))
        simp only [h1, one_mul]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    rw [e]
    exact hsm (θ.contDiff.mul hω.1) (Nat.cast_nonneg m) hω.2 z ρ hρ0 (min_le_left _ _) φ hφ
  have hprob : ENNReal.ofReal (1 / 2) < P {ω | |S.W v ω| ≤ C * m * ρ * logNorm φ.1} := by
    refine hm.trans_le ?_
    refine (measure_mono (t := {ω | |ofCont (S.g ω) φ.1| ≤ C * m * ρ * logNorm φ.1}) hsmall).trans_eq (measure_congr ?_)
    filter_upwards [hlin] with ω hω
    exact propext (by rw [hω])
  have hN := logNorm_nonneg φ.1
  have h1 := var_le_of_smallBall hlaw hprob
  rw [Real.coe_toNNReal _ (sq_nonneg _)] at h1
  have h2 : 2 * C * m * ρ ≤ √η := by
    have h3 : ρ ≤ √η / (2 * C * m + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h3
    nlinarith
  calc _ ≤ _ := h1
    _ = (2 * C * m * ρ) ^ 2 * logNorm φ.1 ^ 2 := by ring
    _ ≤ √η ^ 2 * logNorm φ.1 ^ 2 := by gcongr
    _ = _ := by rw [Real.sq_sqrt hη.le]

end ChargeContinuity.Sep
