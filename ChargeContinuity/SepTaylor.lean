import ChargeContinuity.SepFourier
import HigherDimLQGMetric.LogEnergy.DecayKernel
import HigherDimLQGMetric.LogEnergy.DecayScale

/-!
# Two cancellations at once

`taylor_bound`: let `L` be smooth with compact support. For test functions `φ, ψ` of integral zero in the unit ball, and `0 ≤ ε ≤ 1`,
`|∬ φ(x) L(e + ε(x-y)) ψ(y)| ≤ C ε² ‖φ‖ ‖ψ‖`, uniformly in `e`.
Both integrals are zero, so the affine Taylor polynomial of `L` at `e` can be subtracted; the remainder is `O(ε²)` with all derivatives.

`cov_balls`: pairings with test functions of integral zero in two balls of radius `r` with centers at distance at least `A r`, `A ≥ 4`, have correlation at most `C / A²`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal
open HigherDimLFPP (Rd)
open HigherDimLQGMetric

namespace ChargeContinuity.Sep

variable {d : ℕ}

local notation "smth" => ((⊤ : ℕ∞) : WithTop ℕ∞)

theorem exists_deriv_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {L : Rd d → F} (hL : ContDiff ℝ smth L) (hc : HasCompactSupport L) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k ≤ n, ∀ x, ‖iteratedFDeriv ℝ k L x‖ ≤ B := by
  have h : ∀ k : ℕ, ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ k L x‖ ≤ B := fun k =>
    (hc.iteratedFDeriv (𝕜 := ℝ) k).exists_bound_of_continuous (hL.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  choose B hB using h
  refine ⟨∑ k ∈ Finset.range (n + 1), |B k|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun k hk x => ?_⟩
  exact (hB k x).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun k => |B k|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))))

theorem norm_iteratedFDeriv_affine {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Rd d → F} (hf : ContDiff ℝ smth f) (e : Rd d) (ε : ℝ) (n : ℕ) (x : Rd d) :
    ‖iteratedFDeriv ℝ n (fun y => f (e + ε • y)) x‖ ≤ |ε| ^ n * ‖iteratedFDeriv ℝ n f (e + ε • x)‖ := by
  have h := iteratedFDeriv_comp_affine_local f (ε • ContinuousLinearMap.id ℝ (Rd d)) e x n hf.contDiffAt
  have e1 : (fun y => f (e + (ε • ContinuousLinearMap.id ℝ (Rd d)) y)) = fun y => f (e + ε • y) := rfl
  rw [e1] at h
  rw [h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h2 : ‖ε • ContinuousLinearMap.id ℝ (Rd d)‖ ≤ |ε| := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pow_le_pow_left₀ (norm_nonneg _) h2 n

/-- the remainder of order two -/
def rem (L : Rd d → ℝ) (e : Rd d) (ε : ℝ) (w : Rd d) : ℝ := L (e + ε • w) - L e - ε * fderiv ℝ L e w

theorem contDiff_rem {L : Rd d → ℝ} (hL : ContDiff ℝ smth L) (e : Rd d) (ε : ℝ) : ContDiff ℝ smth (rem L e ε) := by
  have h1 : ContDiff ℝ smth fun w : Rd d => L (e + ε • w) := hL.comp (contDiff_const.add (contDiff_id.const_smul ε))
  exact (h1.sub contDiff_const).sub (contDiff_const.mul (fderiv ℝ L e).contDiff)

theorem fderiv_rem {L : Rd d → ℝ} (hL : ContDiff ℝ smth L) (e : Rd d) (ε : ℝ) (w : Rd d) :
    fderiv ℝ (rem L e ε) w = ε • (fderiv ℝ L (e + ε • w) - fderiv ℝ L e) := by
  have hLd : Differentiable ℝ L := hL.differentiable (by simp)
  have h1 : HasFDerivAt (fun w : Rd d => e + ε • w) (ε • ContinuousLinearMap.id ℝ (Rd d)) w := ((hasFDerivAt_id w).const_smul ε).const_add e
  have h2 := (hLd (e + ε • w)).hasFDerivAt.comp w h1
  have h3 := (h2.sub_const (L e)).sub ((fderiv ℝ L e).hasFDerivAt.const_mul ε)
  have h4 := h3.fderiv
  refine (Eq.trans ?_ h4).trans ?_
  · rfl
  · ext v
    simp [mul_sub]

theorem rem_bound {L : Rd d → ℝ} (hL : ContDiff ℝ smth L) (hc : HasCompactSupport L) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (e : Rd d) (ε : ℝ), 0 ≤ ε → ε ≤ 1 → ∀ k ≤ n, ∀ w : Rd d, ‖w‖ ≤ 4 → ‖iteratedFDeriv ℝ k (rem L e ε) w‖ ≤ B * ε ^ 2 := by
  have hL' : ContDiff ℝ smth (fderiv ℝ L) := hL.fderiv_right (by simp)
  have hc' : HasCompactSupport (fderiv ℝ L) := hc.fderiv (𝕜 := ℝ)
  obtain ⟨B, hB0, hB⟩ := exists_deriv_bound hL' hc' (n + 1)
  refine ⟨16 * B, by positivity, ?_⟩
  intro e ε h0 h1 k hk w hw
  have hlip : ∀ x y, ‖fderiv ℝ L x - fderiv ℝ L y‖ ≤ B * ‖x - y‖ := by
    intro x y
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := Set.univ) (fun z _ => (hL'.differentiable (by simp)) z) (fun z _ => ?_) convex_univ (Set.mem_univ y) (Set.mem_univ x)
    rw [← norm_iteratedFDeriv_one]; exact hB 1 (by omega) z
  have hd1 : ∀ z : Rd d, ‖z‖ ≤ 4 → ‖fderiv ℝ (rem L e ε) z‖ ≤ 4 * B * ε ^ 2 := by
    intro z hz
    rw [fderiv_rem hL, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    have := hlip (e + ε • z) e
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0] at this
    calc _ ≤ ε * (B * (ε * ‖z‖)) := mul_le_mul_of_nonneg_left this h0
      _ ≤ ε * (B * (ε * 4)) := by gcongr
      _ = _ := by ring
  have hbase : ∀ {K : ℝ}, K ≤ 16 * B → K * ε ^ 2 ≤ 16 * B * ε ^ 2 := fun h => mul_le_mul_of_nonneg_right h (sq_nonneg _)
  rcases k with _ | _ | k
  · rw [norm_iteratedFDeriv_zero]
    have hr0 : rem L e ε 0 = 0 := by simp [rem]
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := rem L e ε) (s := Metric.closedBall 0 4) (C := 4 * B * ε ^ 2)
      (fun z _ => ((contDiff_rem hL e ε).differentiable (by simp)) z) (fun z hz => hd1 z (by simpa using hz)) (convex_closedBall _ _)
      (Metric.mem_closedBall_self (by norm_num)) (show w ∈ Metric.closedBall 0 4 by simpa using hw)
    rw [hr0, sub_zero, sub_zero] at this
    calc _ ≤ _ := this
      _ ≤ 4 * B * ε ^ 2 * 4 := by gcongr
      _ = _ := by ring
  · rw [zero_add, norm_iteratedFDeriv_one]
    exact (hd1 w hw).trans (hbase (by linarith))
  · rw [← norm_iteratedFDeriv_fderiv]
    have e1 : fderiv ℝ (rem L e ε) = fun w => ε • (fderiv ℝ L (e + ε • w) - fderiv ℝ L e) := funext fun w => fderiv_rem hL e ε w
    have hs : ContDiff ℝ smth fun w : Rd d => fderiv ℝ L (e + ε • w) := hL'.comp (contDiff_const.add (contDiff_id.const_smul ε))
    have hle : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ smth := by exact_mod_cast le_top
    have e2 : iteratedFDeriv ℝ (k + 1) (fun w : Rd d => fderiv ℝ L (e + ε • w) - fderiv ℝ L e) w = iteratedFDeriv ℝ (k + 1) (fun w : Rd d => fderiv ℝ L (e + ε • w)) w := by
      have h3 := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := k + 1) (x := w) (f := fun w : Rd d => fderiv ℝ L (e + ε • w)) (g := fun _ => fderiv ℝ L e) (hs.of_le hle).contDiffAt contDiffAt_const
      rw [iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, sub_zero] at h3
      exact h3
    rw [e1, iteratedFDeriv_const_smul_apply' ((hs.sub contDiff_const).of_le hle).contDiffAt, e2, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    have h2 := norm_iteratedFDeriv_affine hL' e ε (k + 1) w
    rw [abs_of_nonneg h0] at h2
    calc _ ≤ ε * (ε ^ (k + 1) * B) := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left (hB _ (by omega) _) (by positivity))) h0
      _ = B * ε ^ 2 * ε ^ k := by ring
      _ ≤ B * ε ^ 2 * 1 := by gcongr; exact pow_le_one₀ h0 h1
      _ ≤ _ := by rw [mul_one]; exact hbase (by linarith)

/-- one cutoff for all kernels -/
theorem exists_cutoff : ∃ χ : Rd d → ℝ, ContDiff ℝ smth χ ∧ HasCompactSupport χ ∧ (∀ w, ‖w‖ ≤ 2 → χ w = 1) ∧ tsupport χ ⊆ Metric.closedBall 0 4 := by
  let b : ContDiffBump (0 : Rd d) := ⟨2, 4, by norm_num, by norm_num⟩
  exact ⟨b, b.contDiff, b.hasCompactSupport, fun w hw => b.one_of_mem_closedBall (by simpa using hw), b.tsupport_eq.le⟩

/-- **Two cancellations.** -/
theorem taylor_bound (hd : 1 ≤ d) {L : Rd d → ℝ} (hL : ContDiff ℝ smth L) (hc : HasCompactSupport L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : Rd d) (ε : ℝ), 0 ≤ ε → ε ≤ 1 → ∀ φ ψ : TestRd0 d, tsupport φ.1 ⊆ Metric.closedBall 0 1 → tsupport ψ.1 ⊆ Metric.closedBall 0 1 →
      |∫ x, ∫ y, φ.1 x * L (e + ε • (x - y)) * ψ.1 y| ≤ C * ε ^ 2 * (logNorm φ.1 * logNorm ψ.1) := by
  obtain ⟨χ, hχ, hχc, hχ1, hχs⟩ := exists_cutoff (d := d)
  obtain ⟨C₀, hC₀, hconv⟩ := conv_bound hd (S := Metric.closedBall (0 : Rd d) 4) measurableSet_closedBall measure_closedBall_lt_top.ne
  set n := 2 * (d / 2 + 1) with hn
  obtain ⟨B, hB0, hB⟩ := rem_bound hL hc n
  obtain ⟨B', hB'0, hB'⟩ := exists_deriv_bound hχ hχc n
  refine ⟨C₀ * (2 ^ n * B' * B + 1), by positivity, ?_⟩
  intro e ε h0 h1 φ ψ hφ hψ
  let F : Rd d → ℝ := fun w => χ w * rem L e ε w
  have hF : ContDiff ℝ smth F := hχ.mul (contDiff_rem hL e ε)
  have hFs : tsupport F ⊆ Metric.closedBall 0 4 := (tsupport_mul_subset_left (f := χ) (g := rem L e ε)).trans hχs
  have hder : ∀ k ≤ n, ∀ w, ‖iteratedFDeriv ℝ k F w‖ ≤ 2 ^ n * B' * B * ε ^ 2 := by
    intro k hk w
    by_cases hw : ‖w‖ ≤ 4
    · refine (norm_iteratedFDeriv_mul_le hχ (contDiff_rem hL e ε) w (n := k) (by exact_mod_cast le_top)).trans ?_
      calc _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (B' * (B * ε ^ 2)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [mul_assoc]
            have hi' := Finset.mem_range.1 hi
            refine mul_le_mul_of_nonneg_left (mul_le_mul (hB' i (by omega) w) (hB e ε h0 h1 _ (by omega) w hw) (norm_nonneg _) hB'0) (by positivity)
        _ = 2 ^ k * (B' * (B * ε ^ 2)) := by
            rw [← Finset.sum_mul]; congr 1
            exact_mod_cast Nat.sum_range_choose k
        _ ≤ 2 ^ n * (B' * (B * ε ^ 2)) := by gcongr; norm_num
        _ = _ := by ring
    · have : iteratedFDeriv ℝ k F w = 0 := image_eq_zero_of_notMem_tsupport fun h => hw (by simpa using hFs (tsupport_iteratedFDeriv_subset k h))
      rw [this, norm_zero]; positivity
  have hmain := hconv hF (hχc.mul_right) hFs (M := 2 ^ n * B' * B * ε ^ 2) (by positivity) (fun x => by
    have := hder 0 (Nat.zero_le _) x
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this) (hder n le_rfl) φ ψ
  -- the affine part is killed
  set a := fderiv ℝ L e with ha
  have hφi := integrable_testOn φ.1
  have hψi := integrable_testOn ψ.1
  have hyi : Integrable fun y : Rd d => a y * ψ.1 y :=
    (a.continuous.mul ψ.1.continuous).integrable_of_hasCompactSupport (ψ.1.hasCompactSupport.mul_left)
  have hpt : ∀ x y, φ.1 x * L (e + ε • (x - y)) * ψ.1 y = φ.1 x * F (x - y) * ψ.1 y + (φ.1 x * (L e + ε * a x) * ψ.1 y - φ.1 x * ε * (a y * ψ.1 y)) := by
    intro x y
    by_cases hx : x ∈ tsupport φ.1
    · by_cases hy : y ∈ tsupport ψ.1
      · have h2 : ‖x - y‖ ≤ 2 := by
          have h3 := hφ hx; have h4 := hψ hy
          rw [mem_closedBall_zero_iff] at h3 h4
          linarith [norm_sub_le x y]
        simp only [F, hχ1 _ h2, rem, one_mul, map_sub]; ring
      · simp [image_eq_zero_of_notMem_tsupport hy]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hFi : ∀ x, Integrable fun y => φ.1 x * F (x - y) * ψ.1 y := by
    intro x
    refine Continuous.integrable_of_hasCompactSupport ?_ (ψ.1.hasCompactSupport.mul_left)
    exact (continuous_const.mul (hF.continuous.comp (continuous_const.sub continuous_id))).mul ψ.1.continuous
  have hin : ∀ x, ∫ y, φ.1 x * L (e + ε • (x - y)) * ψ.1 y = (∫ y, φ.1 x * F (x - y) * ψ.1 y) - φ.1 x * (ε * ∫ y, a y * ψ.1 y) := by
    intro x
    simp only [hpt]
    have h1 : Integrable fun y => φ.1 x * (L e + ε * a x) * ψ.1 y := hψi.const_mul _
    have h2 : Integrable fun y => φ.1 x * ε * (a y * ψ.1 y) := hyi.const_mul _
    have h4 : ∫ y, ψ.1 y = 0 := ψ.2
    have h3 := integral_add (hFi x) (h1.sub h2)
    simp only [Pi.sub_apply] at h3
    rw [h3, integral_sub h1 h2, integral_const_mul, integral_const_mul, h4]
    ring
  have hout : ∫ x, ∫ y, φ.1 x * L (e + ε • (x - y)) * ψ.1 y = ∫ x, ∫ y, φ.1 x * F (x - y) * ψ.1 y := by
    simp only [hin]
    have hz : ∫ x, φ.1 x * (ε * ∫ y, a y * ψ.1 y) = 0 := by rw [integral_mul_const, φ.2, zero_mul]
    have hii : Integrable fun x => φ.1 x * (ε * ∫ y, a y * ψ.1 y) := hφi.mul_const _
    by_cases hI : Integrable fun x => ∫ y, φ.1 x * F (x - y) * ψ.1 y
    · rw [integral_sub hI hii, hz, sub_zero]
    · rw [integral_undef hI, integral_undef]
      intro h
      refine hI ((h.add hii).congr (ae_of_all _ fun x => ?_))
      simp only [Pi.add_apply, sub_add_cancel]
  rw [hout]
  refine hmain.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (logNorm_nonneg _) (logNorm_nonneg _)))
  nlinarith [mul_nonneg hC₀.le (sq_nonneg ε)]

/-- a smooth compactly supported function which is `-log |u|` for `1/2 ≤ |u| ≤ 3/2` -/
theorem exists_logCut : ∃ L : Rd d → ℝ, ContDiff ℝ smth L ∧ HasCompactSupport L ∧ ∀ u, 1 / 2 ≤ ‖u‖ → ‖u‖ ≤ 3 / 2 → L u = -Real.log ‖u‖ := by
  let b : ContDiffBump (0 : Rd d) := ⟨3 / 2, 2, by norm_num, by norm_num⟩
  let b' : ContDiffBump (0 : Rd d) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  refine ⟨fun u => b u * ((1 - b' u) * -Real.log ‖u‖), ?_, b.hasCompactSupport.mul_right, fun u h1 h2 => ?_⟩
  · refine b.contDiff.mul (contDiff_iff_contDiffAt.2 fun u => ?_)
    by_cases hu : u = 0
    · subst hu
      have : (fun u : Rd d => (1 - b' u) * -Real.log ‖u‖) =ᶠ[nhds 0] fun _ => 0 := by
        filter_upwards [b'.eventuallyEq_one] with x hx
        rw [hx]; simp
      exact contDiffAt_const.congr_of_eventuallyEq this
    · exact (contDiffAt_const.sub b'.contDiff.contDiffAt).mul ((contDiffAt_norm ℝ hu).log (norm_ne_zero_iff.2 hu)).neg
  · have e1 : b u = 1 := b.one_of_mem_closedBall (by simpa using h2)
    have e2 : b' u = 0 := b'.zero_of_le_dist (by rw [dist_zero_right]; change (1 / 4 : ℝ) ≤ _; linarith)
    simp only [e1, e2]; ring

/-- the same for a translated unit ball: `b` is the difference of the centers -/
theorem cov_unit_balls (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ b : Rd d, 4 ≤ ‖b‖ → ∀ φ ψ : TestRd0 d, tsupport φ.1 ⊆ Metric.closedBall 0 1 → tsupport ψ.1 ⊆ Metric.closedBall 0 1 →
    |logCovRd φ.1 (testAffinePull 1 b ψ.1)| ≤ C / ‖b‖ ^ 2 * (logNorm φ.1 * logNorm ψ.1) := by
  obtain ⟨L, hL, hLc, hLe⟩ := exists_logCut (d := d)
  obtain ⟨C, hC, h⟩ := taylor_bound hd hL hLc
  refine ⟨C, hC, fun b hb φ ψ hφ hψ => ?_⟩
  have hb0 : 0 < ‖b‖ := by linarith
  have hε1 : ‖b‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hpt : ∀ x y, φ.1 x * -Real.log ‖x - (y + b)‖ * ψ.1 y = φ.1 x * L (-(‖b‖⁻¹ • b) + ‖b‖⁻¹ • (x - y)) * ψ.1 y - φ.1 x * Real.log ‖b‖ * ψ.1 y := by
    intro x y
    by_cases hx : x ∈ tsupport φ.1
    · by_cases hy : y ∈ tsupport ψ.1
      · have h2 : ‖x - y‖ ≤ 2 := by
          have h3 := hφ hx; have h4 := hψ hy
          rw [mem_closedBall_zero_iff] at h3 h4
          linarith [norm_sub_le x y]
        set u := -(‖b‖⁻¹ • b) + ‖b‖⁻¹ • (x - y) with hu
        have e1 : x - (y + b) = ‖b‖ • u := by
          rw [hu, smul_add, smul_neg, smul_smul, smul_smul, mul_inv_cancel₀ hb0.ne', one_smul, one_smul]; abel
        have e2 : ‖u‖ = ‖x - y - b‖ * ‖b‖⁻¹ := by
          have : u = ‖b‖⁻¹ • (x - y - b) := by rw [hu, smul_sub ‖b‖⁻¹ (x - y) b]; abel
          rw [this, norm_smul, norm_inv, norm_norm, mul_comm]
        have h5 : ‖b‖ - 2 ≤ ‖x - y - b‖ := by
          have := norm_sub_norm_le b (x - y); rw [norm_sub_rev b (x - y)] at this; linarith
        have h6 : ‖x - y - b‖ ≤ 2 + ‖b‖ := (norm_sub_le _ _).trans (by linarith)
        have h7 : 1 / 2 ≤ ‖u‖ := by rw [e2, ← div_eq_mul_inv, le_div_iff₀ hb0]; linarith
        have h8 : ‖u‖ ≤ 3 / 2 := by rw [e2, ← div_eq_mul_inv, div_le_iff₀ hb0]; linarith
        rw [hLe u h7 h8, e1, norm_smul, norm_norm, Real.log_mul hb0.ne' (by linarith)]; ring
      · simp [image_eq_zero_of_notMem_tsupport hy]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hψ0 : ∫ y, ψ.1 y = 0 := ψ.2
  have hin : ∀ x, ∫ y, φ.1 x * -Real.log ‖x - y‖ * testAffinePull 1 b ψ.1 y = ∫ y, φ.1 x * L (-(‖b‖⁻¹ • b) + ‖b‖⁻¹ • (x - y)) * ψ.1 y := by
    intro x
    rw [← integral_add_right_eq_self _ b]
    simp only [testAffinePull_one_apply, add_sub_cancel_right, hpt]
    have h1 : Integrable fun y => φ.1 x * Real.log ‖b‖ * ψ.1 y := (integrable_testOn ψ.1).const_mul _
    have h2 : Integrable fun y => φ.1 x * L (-(‖b‖⁻¹ • b) + ‖b‖⁻¹ • (x - y)) * ψ.1 y := by
      refine Continuous.integrable_of_hasCompactSupport ?_ (ψ.1.hasCompactSupport.mul_left)
      have h3 : Continuous fun y : Rd d => L (-(‖b‖⁻¹ • b) + ‖b‖⁻¹ • (x - y)) := hL.continuous.comp (by fun_prop)
      exact (continuous_const.mul h3).mul ψ.1.continuous
    rw [integral_sub h2 h1, integral_const_mul, hψ0, mul_zero, sub_zero]
  have h1 := h (-(‖b‖⁻¹ • b)) ‖b‖⁻¹ (inv_nonneg.2 hb0.le) hε1 φ ψ hφ hψ
  unfold logCovRd
  simp only [hin]
  rwa [inv_pow, ← div_eq_mul_inv] at h1

theorem tsupport_pull {r : ℝ} (hr : 0 < r) {z : Rd d} {φ : TestRd d} (hφ : tsupport φ ⊆ Metric.closedBall z r) : tsupport (testAffinePull r⁻¹ (-(r⁻¹ • z)) φ) ⊆ Metric.closedBall 0 1 := by
  refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
  have e : testAffinePull r⁻¹ (-(r⁻¹ • z)) φ x = φ (r • x + z) := by
    rw [testAffinePull_apply (inv_ne_zero hr.ne'), inv_inv, sub_neg_eq_add, smul_add, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have h1 := hφ (subset_tsupport φ (show φ (r • x + z) ≠ 0 by rw [← e]; exact hx))
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr] at h1
  rw [mem_closedBall_zero_iff]
  exact le_of_mul_le_mul_left (by linarith) hr

theorem logNorm_pull {r : ℝ} (hr : 0 < r) (z : Rd d) (φ : TestRd0 d) : logNorm (testAffinePull r z φ.1) = r ^ d * logNorm φ.1 := by
  rw [logNorm, logCovRd_testAffinePull φ.1 φ.1 φ.2 hr z, show r ^ (2 * d) = (r ^ d) ^ 2 by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hr.le _)]
  rfl

/-- **Two balls**: correlation at most `C / A²`. -/
theorem cov_balls (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ (r A : ℝ), 0 < r → 4 ≤ A → ∀ z z' : Rd d, A * r ≤ ‖z' - z‖ → ∀ φ ψ : TestRd0 d, tsupport φ.1 ⊆ Metric.closedBall z r → tsupport ψ.1 ⊆ Metric.closedBall z' r →
    |logCovRd φ.1 ψ.1| ≤ C / A ^ 2 * (logNorm φ.1 * logNorm ψ.1) := by
  obtain ⟨C, hC, h⟩ := cov_unit_balls hd
  refine ⟨C, hC, fun r A hr hA z z' hz φ ψ hφ hψ => ?_⟩
  let Φ : TestRd0 d := testAffinePull0 r⁻¹ (-(r⁻¹ • z)) φ
  let Ψ : TestRd0 d := testAffinePull0 r⁻¹ (-(r⁻¹ • z')) ψ
  let b : Rd d := r⁻¹ • (z' - z)
  have hbA : A ≤ ‖b‖ := by
    simp only [b, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr]
    rw [← div_eq_inv_mul, le_div_iff₀ hr]; exact hz
  have hback : ∀ (w : Rd d) (χ : TestRd d), testAffinePull r w (testAffinePull r⁻¹ (-(r⁻¹ • w)) χ) = χ := by
    intro w χ
    rw [testAffinePull_testAffinePull, mul_inv_cancel₀ hr.ne', smul_neg, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, neg_add_cancel, testAffinePull_one_zero, ContinuousLinearMap.id_apply]
  have eφ : testAffinePull r z Φ.1 = φ.1 := hback z φ.1
  have eψ : testAffinePull r z (testAffinePull 1 b Ψ.1) = ψ.1 := by
    rw [testAffinePull_testAffinePull, mul_one]
    have : r • b + z = z' := by simp only [b, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, sub_add_cancel]
    rw [this]; exact hback z' ψ.1
  have eψ' : testAffinePull r z' Ψ.1 = ψ.1 := hback z' ψ.1
  have h1 := h b (hA.trans hbA) Φ Ψ (tsupport_pull hr hφ) (tsupport_pull hr hψ)
  have hN : 0 ≤ logNorm Φ.1 * logNorm Ψ.1 := mul_nonneg (logNorm_nonneg _) (logNorm_nonneg _)
  have h2 : C / ‖b‖ ^ 2 ≤ C / A ^ 2 := by gcongr
  have h3 := h1.trans (mul_le_mul_of_nonneg_right h2 hN)
  have e1 : logCovRd φ.1 ψ.1 = r ^ (2 * d) * logCovRd Φ.1 (testAffinePull 1 b Ψ.1) := by
    rw [← logCovRd_testAffinePull Φ.1 (testAffinePull 1 b Ψ.1) (integral_testAffinePull_eq_zero 1 b Ψ.2) hr z, eφ, eψ]
  have e2 : logNorm φ.1 = r ^ d * logNorm Φ.1 := by rw [← logNorm_pull hr z, eφ]
  have e3 : logNorm ψ.1 = r ^ d * logNorm Ψ.1 := by rw [← logNorm_pull hr z', eψ']
  rw [e1, e2, e3, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < r ^ (2 * d))]
  calc _ ≤ r ^ (2 * d) * (C / A ^ 2 * (logNorm Φ.1 * logNorm Ψ.1)) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

end ChargeContinuity.Sep
