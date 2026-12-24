import ChargeContinuity.SepPoints
import HigherDimLQGMetric.Markov.LogPot

/-!
# Covariances of functions of integral zero at two scales

* `cov_lip`: if `φ` lives in the ball of radius `ρ` about `x`, `ψ` in the ball of radius `R s ≥ ρ`, and `ψ` is `L`-Lipschitz, then `|Cov (h φ, h ψ)| ≤ I L ρ s^d ∫ |φ|`, with `I` depending on `d, R` only. This is the cancellation used for (4.6).
* `pinDiff η z r z' r'`: the test function of the difference of two smooth pins `affineComp r z h η - affineComp r' z' h η`.
* `cov_pinDiff`: differences of the pins at consecutive scales, at the gap `k`: at most `C A^{-k}`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open HigherDimLFPP (Rd)
open HigherDimLQGMetric

namespace ChargeContinuity.Sep

variable {d : ℕ}

theorem integrableOn_log (hd : 1 ≤ d) (s R : ℝ) : IntegrableOn (fun y : Rd d => Real.log ‖y‖ - Real.log s) (Metric.closedBall 0 R) := by
  have : NeZero d := ⟨by omega⟩
  exact ((markov_locallyIntegrable_log_norm hd).integrableOn_isCompact (isCompact_closedBall 0 R)).sub (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)

theorem integral_log_scale {s : ℝ} (hs : 0 < s) (R : ℝ) [NeZero d] :
    ∫ y in Metric.closedBall (0 : Rd d) (R * s), |Real.log ‖y‖ - Real.log s| = s ^ d * ∫ y in Metric.closedBall (0 : Rd d) R, |Real.log ‖y‖| := by
  have h := Measure.setIntegral_comp_smul_of_pos (volume : Measure (Rd d)) (fun y => |Real.log ‖y‖ - Real.log s|) (Metric.closedBall 0 R) hs
  rw [smul_closedBall' hs.ne', smul_zero, Real.norm_eq_abs, abs_of_pos hs, mul_comm s R] at h
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] at h
  have h1 : ∫ y in Metric.closedBall (0 : Rd d) R, |Real.log ‖s • y‖ - Real.log s| = ∫ y in Metric.closedBall (0 : Rd d) R, |Real.log ‖y‖| := by
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [Measure.ae_ne volume (0 : Rd d)] with y hy
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, Real.log_mul hs.ne' (norm_ne_zero_iff.2 hy), add_sub_cancel_left]
  rw [← h1, h, ← mul_assoc, mul_inv_cancel₀ (pow_pos hs d).ne', one_mul]

/-- **Cancellation between two scales.** -/
theorem cov_lip (hd : 1 ≤ d) (R : ℝ) : ∃ I : ℝ, 0 ≤ I ∧ ∀ (x : Rd d) (s ρ L : ℝ), 0 < s → 0 ≤ L → ρ ≤ R * s → ∀ φ ψ : TestRd0 d, tsupport φ.1 ⊆ Metric.closedBall x ρ → tsupport ψ.1 ⊆ Metric.closedBall x (R * s) →
    (∀ u v, |ψ.1 u - ψ.1 v| ≤ L * ‖u - v‖) → |logCovRd φ.1 ψ.1| ≤ I * L * ρ * s ^ d * ∫ u, |φ.1 u| := by
  have : NeZero d := ⟨by omega⟩
  refine ⟨∫ y in Metric.closedBall (0 : Rd d) (2 * R), |Real.log ‖y‖|, integral_nonneg fun _ => abs_nonneg _, fun x s ρ L hs hL hρ φ ψ hφ hψ hlip => ?_⟩
  set J := ∫ y in Metric.closedBall (0 : Rd d) (2 * R * s), |Real.log ‖y‖ - Real.log s| with hJ
  have hψ0 : ∫ v, ψ.1 v = 0 := ψ.2
  have hφ0 : ∫ v, φ.1 v = 0 := φ.2
  have hψi : Integrable ψ.1 := ψ.1.continuous.integrable_of_hasCompactSupport ψ.1.hasCompactSupport
  have hφi : Integrable φ.1 := φ.1.continuous.integrable_of_hasCompactSupport φ.1.hasCompactSupport
  let B := Metric.closedBall (0 : Rd d) (2 * R * s)
  let G : Rd d → ℝ := fun u => ∫ y in B, -(Real.log ‖y‖ - Real.log s) * ψ.1 (u - y)
  have hzero : ∀ w, w ∉ Metric.closedBall x (R * s) → ψ.1 w = 0 := fun w hw => image_eq_zero_of_notMem_tsupport fun h => hw (hψ h)
  have hGi : ∀ u, IntegrableOn (fun y => -(Real.log ‖y‖ - Real.log s) * ψ.1 (u - y)) B := by
    intro u
    obtain ⟨M, hM⟩ := ψ.1.continuous.bounded_above_of_compact_support ψ.1.hasCompactSupport
    exact (integrableOn_log hd s _).neg.mul_bdd (c := M) (ψ.1.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable (Filter.Eventually.of_forall fun y => hM _)
  have hG : ∀ u ∈ Metric.closedBall x (R * s), ∫ v, -Real.log ‖u - v‖ * ψ.1 v = G u := by
    intro u hu
    have e1 : ∫ v, -Real.log ‖u - v‖ * ψ.1 v = ∫ y, -Real.log ‖y‖ * ψ.1 (u - y) := by
      rw [← integral_sub_left_eq_self (fun v => -Real.log ‖u - v‖ * ψ.1 v) volume u]
      simp only [sub_sub_cancel]
    have hsupp : ∀ y, y ∉ B → ψ.1 (u - y) = 0 := by
      intro y hy
      refine hzero _ fun h => hy ?_
      rw [Metric.mem_closedBall, dist_eq_norm] at h hu
      rw [mem_closedBall_zero_iff]
      have e : y = (u - x) - (u - y - x) := by abel
      rw [e]; linarith [norm_sub_le (u - x) (u - y - x)]
    have e2 : ∫ y, -Real.log ‖y‖ * ψ.1 (u - y) = ∫ y in B, -Real.log ‖y‖ * ψ.1 (u - y) := (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [hsupp y hy, mul_zero]).symm
    have e3 : ∫ y in B, ψ.1 (u - y) = 0 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => hsupp y hy, integral_sub_left_eq_self (fun y => ψ.1 y) volume u, hψ0]
    have hi : IntegrableOn (fun y => ψ.1 (u - y)) B := ((hψi.comp_sub_left u)).integrableOn
    have e4 : G u = ∫ y in B, (-Real.log ‖y‖ * ψ.1 (u - y) + Real.log s * ψ.1 (u - y)) := integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
    have hi2 : IntegrableOn (fun y => -Real.log ‖y‖ * ψ.1 (u - y)) B := ((hGi u).sub (hi.const_mul (Real.log s))).congr (Filter.Eventually.of_forall fun y => by simp only [Pi.sub_apply]; ring)
    rw [e1, e2, e4, integral_add hi2 (hi.const_mul _), integral_const_mul, e3, mul_zero, add_zero]
  have hdiff : ∀ u, |G u - G x| ≤ L * ‖u - x‖ * J := by
    intro u
    rw [← integral_sub (hGi u) (hGi x), hJ, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((integrableOn_log hd s _).abs.const_mul _) (Filter.Eventually.of_forall fun y => ?_)
    rw [← mul_sub, norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
    have h1 := hlip (u - y) (x - y)
    rw [sub_sub_sub_cancel_right] at h1
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  have hJ0 : 0 ≤ J := integral_nonneg fun _ => abs_nonneg _
  have e : logCovRd φ.1 ψ.1 = ∫ u, φ.1 u * (G u - G x) := by
    have e1 : logCovRd φ.1 ψ.1 = ∫ u, φ.1 u * G u := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      simp only [mul_assoc]
      rw [integral_const_mul]
      by_cases hu : u ∈ Metric.closedBall x (R * s)
      · rw [hG u hu]
      · rw [image_eq_zero_of_notMem_tsupport fun h => hu (Metric.closedBall_subset_closedBall hρ (hφ h)), zero_mul, zero_mul]
    have hGm : AEStronglyMeasurable G volume := by
      have : Continuous fun u => G u - G x := by
        have hl : LipschitzWith (Real.toNNReal (L * J)) G := LipschitzWith.of_dist_le_mul fun u v => by
          rw [Real.coe_toNNReal _ (mul_nonneg hL hJ0), Real.dist_eq, dist_eq_norm, ← integral_sub (hGi u) (hGi v), hJ, ← Real.norm_eq_abs]
          have e5 : L * (∫ y in Metric.closedBall (0 : Rd d) (2 * R * s), |Real.log ‖y‖ - Real.log s|) * ‖u - v‖ = ∫ y in B, L * ‖u - v‖ * |Real.log ‖y‖ - Real.log s| := by rw [integral_const_mul]; ring
          rw [e5]
          refine norm_integral_le_of_norm_le ((integrableOn_log hd s _).abs.const_mul _) (Filter.Eventually.of_forall fun y => ?_)
          rw [← mul_sub, norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
          have h1 := hlip (u - y) (v - y)
          rw [sub_sub_sub_cancel_right] at h1
          exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        exact hl.continuous.sub continuous_const
      exact ((this.add continuous_const).congr fun u => sub_add_cancel _ _).aestronglyMeasurable
    have hint : Integrable fun u => φ.1 u * (G u - G x) := by
      refine Integrable.mono' (hφi.abs.mul_const (L * ρ * J)) (φ.1.continuous.aestronglyMeasurable.mul (hGm.sub aestronglyMeasurable_const)) (Filter.Eventually.of_forall fun u => ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases hu : u ∈ tsupport φ.1
      · have h2 := hφ hu
        rw [Metric.mem_closedBall, dist_eq_norm] at h2
        exact mul_le_mul_of_nonneg_left ((hdiff u).trans (by gcongr)) (abs_nonneg _)
      · rw [image_eq_zero_of_notMem_tsupport hu]; simp
    have e6 : ∀ u, φ.1 u * G u = φ.1 u * (G u - G x) + φ.1 u * G x := fun u => by ring
    rw [e1]; simp only [e6]
    rw [integral_add hint (hφi.mul_const _), integral_mul_const, hφ0, zero_mul, add_zero]
  rw [e, ← Real.norm_eq_abs]
  have hfin : (∫ y in Metric.closedBall (0 : Rd d) (2 * R), |Real.log ‖y‖|) * L * ρ * s ^ d * ∫ u, |φ.1 u| = ∫ u, |φ.1 u| * (L * ρ * J) := by
    rw [integral_mul_const, hJ, integral_log_scale hs (2 * R)]; ring
  rw [hfin]
  refine norm_integral_le_of_norm_le (hφi.abs.mul_const _) (Filter.Eventually.of_forall fun u => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  by_cases hu : u ∈ tsupport φ.1
  · have h2 := hφ hu
    rw [Metric.mem_closedBall, dist_eq_norm] at h2
    exact mul_le_mul_of_nonneg_left ((hdiff u).trans (by gcongr)) (abs_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport hu]; simp

/-- the density `η` at the scale `r` about `z` -/
def pinTest (η : TestRd d) (z : Rd d) (r : ℝ) : TestRd d := (r ^ d)⁻¹ • testAffinePull r z η

theorem pinTest_apply (η : TestRd d) (z : Rd d) {r : ℝ} (hr : 0 < r) (y : Rd d) : pinTest η z r y = (r ^ d)⁻¹ * η (r⁻¹ • (y - z)) := by
  change (r ^ d)⁻¹ * testAffinePull r z η y = _
  rw [testAffinePull_apply hr.ne']

theorem apply_pinTest (h : DistRd d) (η : TestRd d) (z : Rd d) (r : ℝ) : h (pinTest η z r) = affineComp r z h η := by
  rw [pinTest, map_smul, smul_eq_mul, affineComp_apply]

theorem integral_pinTest (η : TestRd d) (z : Rd d) {r : ℝ} (hr : 0 < r) : ∫ y, pinTest η z r y = ∫ y, η y := by
  have h := integral_testAffinePull η hr z
  change ∫ y, (r ^ d)⁻¹ * testAffinePull r z η y = _
  rw [integral_const_mul, h, ← mul_assoc, inv_mul_cancel₀ (pow_pos hr d).ne', one_mul]

theorem integral_abs_pinTest (η : TestRd d) (z : Rd d) {r : ℝ} (hr : 0 < r) : ∫ y, |pinTest η z r y| = ∫ y, |η y| := by
  have h := integral_comp_affMap (fun x => |η x|) hr z
  simp only [pinTest_apply η z hr, abs_mul, abs_of_pos (inv_pos.2 (pow_pos hr d))]
  rw [integral_const_mul, h, ← mul_assoc, inv_mul_cancel₀ (pow_pos hr d).ne', one_mul]

theorem tsupport_pinTest {η : TestRd d} {b : ℝ} (hη : tsupport η ⊆ Metric.closedBall 0 b) (z : Rd d) {r : ℝ} (hr : 0 < r) : tsupport (pinTest η z r) ⊆ Metric.closedBall z (b * r) := by
  refine closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall
  have h1 : η (r⁻¹ • (y - z)) ≠ 0 := fun h => hy (by rw [pinTest_apply η z hr, h, mul_zero])
  have h2 := hη (subset_tsupport η h1)
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr, inv_mul_le_iff₀ hr] at h2
  rw [Metric.mem_closedBall, dist_eq_norm]; linarith

theorem pinTest_lip {η : TestRd d} {L : ℝ} (hη : ∀ u v, |η u - η v| ≤ L * ‖u - v‖) (z : Rd d) {r : ℝ} (hr : 0 < r) (u v : Rd d) : |pinTest η z r u - pinTest η z r v| ≤ L * (r ^ (d + 1))⁻¹ * ‖u - v‖ := by
  rw [pinTest_apply η z hr, pinTest_apply η z hr, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 (pow_pos hr d))]
  have h := hη (r⁻¹ • (u - z)) (r⁻¹ • (v - z))
  rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr] at h
  refine (mul_le_mul_of_nonneg_left h (inv_nonneg.2 (pow_pos hr d).le)).trans_eq ?_
  rw [pow_succ, mul_inv]; ring

theorem exists_lip (η : TestRd d) : ∃ L : ℝ, 0 ≤ L ∧ ∀ u v, |η u - η v| ≤ L * ‖u - v‖ := by
  obtain ⟨C, hC⟩ := (η.contDiff.of_le (m := 1) (by exact_mod_cast le_top)).lipschitzWith_of_hasCompactSupport η.hasCompactSupport one_ne_zero
  exact ⟨C, C.2, fun u v => by simpa [Real.dist_eq, dist_eq_norm] using hC.dist_le_mul u v⟩

/-- the test function of a difference of two pins -/
def pinDiff (η : TestRd d) (z : Rd d) (r : ℝ) (z' : Rd d) (r' : ℝ) (hr : 0 < r) (hr' : 0 < r') : TestRd0 d :=
  ⟨pinTest η z r - pinTest η z' r', by
    have hi : ∀ φ : TestRd d, Integrable φ := fun φ => φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
    change ∫ y, (pinTest η z r y - pinTest η z' r' y) = 0
    rw [integral_sub (hi _) (hi _), integral_pinTest η z hr, integral_pinTest η z' hr', sub_self]⟩

theorem apply_pinDiff (h : DistRd d) (η : TestRd d) (z : Rd d) (r : ℝ) (z' : Rd d) (r' : ℝ) (hr : 0 < r) (hr' : 0 < r') : h (pinDiff η z r z' r' hr hr').1 = affineComp r z h η - affineComp r' z' h η := by
  change h (pinTest η z r - pinTest η z' r') = _
  rw [map_sub, apply_pinTest, apply_pinTest]

/-- support, size and Lipschitz constant of a difference of pins with radii at least `r₀` -/
theorem pinDiff_facts {η : TestRd d} {b L : ℝ} (hη : tsupport η ⊆ Metric.closedBall 0 b) (hL : 0 ≤ L) (hlip : ∀ u v, |η u - η v| ≤ L * ‖u - v‖) {x z z' : Rd d} {r r' r₀ ρ : ℝ} (hr : 0 < r) (hr' : 0 < r') (h0 : 0 < r₀) (h1 : r₀ ≤ r) (h2 : r₀ ≤ r')
    (h3 : ‖z - x‖ + b * r ≤ ρ) (h4 : ‖z' - x‖ + b * r' ≤ ρ) :
    tsupport (pinDiff η z r z' r' hr hr').1 ⊆ Metric.closedBall x ρ ∧ (∀ u v, |(pinDiff η z r z' r' hr hr').1 u - (pinDiff η z r z' r' hr hr').1 v| ≤ 2 * L * (r₀ ^ (d + 1))⁻¹ * ‖u - v‖) ∧ ∫ u, |(pinDiff η z r z' r' hr hr').1 u| ≤ 2 * ∫ u, |η u| := by
  have hi : ∀ φ : TestRd d, Integrable φ := fun φ => φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  refine ⟨?_, fun u v => ?_, ?_⟩
  · refine (tsupport_sub (pinTest η z r) (pinTest η z' r')).trans (union_subset ?_ ?_)
    · refine (tsupport_pinTest hη z hr).trans (Metric.closedBall_subset_closedBall' ?_); rw [dist_eq_norm]; linarith
    · refine (tsupport_pinTest hη z' hr').trans (Metric.closedBall_subset_closedBall' ?_); rw [dist_eq_norm]; linarith
  · change |(pinTest η z r u - pinTest η z' r' u) - (pinTest η z r v - pinTest η z' r' v)| ≤ _
    have e : (pinTest η z r u - pinTest η z' r' u) - (pinTest η z r v - pinTest η z' r' v) = (pinTest η z r u - pinTest η z r v) - (pinTest η z' r' u - pinTest η z' r' v) := by ring
    have h5 : L * (r ^ (d + 1))⁻¹ * ‖u - v‖ ≤ L * (r₀ ^ (d + 1))⁻¹ * ‖u - v‖ := by gcongr
    have h6 : L * (r' ^ (d + 1))⁻¹ * ‖u - v‖ ≤ L * (r₀ ^ (d + 1))⁻¹ * ‖u - v‖ := by gcongr
    rw [e]
    refine (abs_sub _ _).trans ?_
    linarith [pinTest_lip hlip z hr u v, pinTest_lip hlip z' hr' u v]
  · calc _ ≤ ∫ u, (|pinTest η z r u| + |pinTest η z' r' u|) := integral_mono (hi _).abs ((hi _).abs.add (hi _).abs) fun u => abs_sub _ _
      _ = _ := by rw [integral_add (hi _).abs (hi _).abs, integral_abs_pinTest η z hr, integral_abs_pinTest η z' hr']; ring

/-- **Decay of the covariances of pin differences**, for centers `z j` with `|z j - x| ≤ c A^{-j}`. -/
theorem cov_pinDiff (hd : 1 ≤ d) (η : TestRd d) {A c : ℝ} (hA : 1 < A) (hc : 0 ≤ c) : ∃ C : ℝ, 0 < C ∧ ∀ (x : Rd d) (z : ℤ → Rd d) (hr : ∀ j : ℤ, 0 < A ^ (-j)) (i j : ℤ), i ≤ j →
    ‖z i - x‖ ≤ c * A ^ (-i) → ‖z (i - 1) - x‖ ≤ c * A ^ (-(i - 1)) → ‖z j - x‖ ≤ c * A ^ (-j) → ‖z (j - 1) - x‖ ≤ c * A ^ (-(j - 1)) →
      |logCovRd (pinDiff η (z j) (A ^ (-j)) (z (j - 1)) (A ^ (-(j - 1))) (hr _) (hr _)).1 (pinDiff η (z i) (A ^ (-i)) (z (i - 1)) (A ^ (-(i - 1))) (hr _) (hr _)).1| ≤ C * A⁻¹ ^ (j - i).toNat := by
  have hA0 : 0 < A := by linarith
  obtain ⟨L, hL, hlip⟩ := exists_lip η
  obtain ⟨b, hb0, hb⟩ : ∃ b : ℝ, 0 ≤ b ∧ tsupport η ⊆ Metric.closedBall 0 b := by
    obtain ⟨b, hb⟩ := η.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
    exact ⟨max b 0, le_max_right _ _, hb.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩
  obtain ⟨I, hI, h⟩ := cov_lip hd ((c + b) * A)
  have hη0 : 0 ≤ ∫ u, |η u| := integral_nonneg fun _ => abs_nonneg _
  refine ⟨I * (2 * L) * ((c + b) * A) * (2 * ∫ u, |η u|) + 1, by positivity, fun x z hr i j hij hi hi' hj hj' => ?_⟩
  have hstep : ∀ k : ℤ, A ^ (-(k - 1)) = A * A ^ (-k) := fun k => by rw [← zpow_one_add₀ hA0.ne']; congr 1; ring
  have hle : ∀ k : ℤ, A ^ (-k) ≤ A ^ (-(k - 1)) := fun k => zpow_le_zpow_right₀ hA.le (by omega)
  have hsz : ∀ k : ℤ, ‖z k - x‖ ≤ c * A ^ (-k) → ‖z (k - 1) - x‖ ≤ c * A ^ (-(k - 1)) → ‖z k - x‖ + b * A ^ (-k) ≤ (c + b) * A * A ^ (-k) ∧ ‖z (k - 1) - x‖ + b * A ^ (-(k - 1)) ≤ (c + b) * A * A ^ (-k) := by
    intro k h1 h2
    have h3 := hle k
    rw [hstep k] at h2 h3 ⊢
    have h4 : 0 < A ^ (-k) := hr k
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left h3 (add_nonneg hc hb0)], by nlinarith⟩
  obtain ⟨j1, -, j3⟩ := pinDiff_facts hb hL hlip (hr j) (hr (j - 1)) (hr j) le_rfl (hle j) (hsz j hj hj').1 (hsz j hj hj').2
  obtain ⟨i1, i2, -⟩ := pinDiff_facts hb hL hlip (hr i) (hr (i - 1)) (hr i) le_rfl (hle i) (hsz i hi hi').1 (hsz i hi hi').2
  have hij' : A ^ (-j) ≤ A ^ (-i) := zpow_le_zpow_right₀ hA.le (by omega)
  have h1 := h x (A ^ (-i)) _ _ (hr i) (by have := hr i; positivity) (mul_le_mul_of_nonneg_left hij' (by positivity)) _ _ j1 i1 i2
  have e : A⁻¹ ^ (j - i).toNat = A ^ (-j) * (A ^ (-i))⁻¹ := by
    rw [inv_pow, ← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_neg, ← zpow_neg, ← zpow_add₀ hA0.ne']; congr 1; ring
  have h5 : 0 < A⁻¹ ^ (j - i).toNat := by positivity
  have hp : 0 < A ^ (-i) := hr i
  have hq : 0 < A ^ (-j) := hr j
  refine h1.trans ((mul_le_mul_of_nonneg_left j3 (by positivity)).trans ?_)
  have e2 : I * (2 * L * ((A ^ (-i)) ^ (d + 1))⁻¹) * ((c + b) * A * A ^ (-j)) * (A ^ (-i)) ^ d * (2 * ∫ u, |η u|) = I * (2 * L) * ((c + b) * A) * (2 * ∫ u, |η u|) * A⁻¹ ^ (j - i).toNat := by
    rw [e]; generalize A ^ (-i) = p at hp ⊢; generalize A ^ (-j) = q
    field_simp; ring
  rw [e2]; exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) h5.le

end ChargeContinuity.Sep
