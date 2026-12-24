import ThickPoints.LhPotential

/-!
# Two consequences of L4 for the change of the kernel (used in step L8c)

The potentials of two band kernels differ by a bounded amount, for all `n`, `x`, `z` at once: both are `min(t_n, log⁺(1/|z-x|)) + O(1)`.
-/

set_option autoImplicit false
noncomputable section
open PositiveQMetric

namespace ThickPoints.Lh

variable {d : ℕ} {K K' : Space d → ℝ}

theorem bandCov_le_add (hK : IsBandKernel K) (hK' : IsBandKernel K') : ∃ M : ℝ, ∀ (n : ℕ) (x z : Space d), bandCov K 0 n z x ≤ bandCov K' 0 n z x + M := by
  obtain ⟨M, hM0, hM⟩ := bandCov_ge hK' zero_le_one
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨M + 2 * Real.log 2, fun n x z => ?_⟩
  by_cases hn : ‖z - x‖ ≤ (2 : ℝ)⁻¹ ^ n
  · linarith [bandCov_le_bandTime hK n z x, hM n x z n le_rfl (by rwa [one_mul])]
  have hv : (2 : ℝ)⁻¹ ^ n < ‖z - x‖ := not_le.1 hn
  have hpos : 0 < ‖z - x‖ := (half_pow_pos n).trans hv
  have hup := bandCov_le_log hK n (sub_ne_zero.1 (norm_pos_iff.1 hpos))
  classical
  have hex : ∃ j : ℕ, (2 : ℝ)⁻¹ ^ j < ‖z - x‖ := ⟨n, hv⟩
  have hj := Nat.find_spec hex
  have hjn : Nat.find hex ≤ n := Nat.find_min' hex hv
  rcases hk : Nat.find hex with _ | k
  · rw [hk, pow_zero] at hj
    have h1 : Real.log (1 / ‖z - x‖) ≤ 0 := Real.log_nonpos (by positivity) (by rw [div_le_one hpos]; exact hj.le)
    rw [max_eq_left h1] at hup
    linarith [bandCov_nonneg hK' n z x]
  · rw [hk] at hj hjn
    have hmin : ‖z - x‖ ≤ (2 : ℝ)⁻¹ ^ k := not_lt.1 (Nat.find_min hex (by omega))
    have h1 := hM n x z k (by omega) (by rwa [one_mul])
    have h2 : Real.log (1 / ‖z - x‖) ≤ bandTime (k + 1) := by
      have h3 : 1 / ‖z - x‖ ≤ (2 : ℝ) ^ (k + 1) := by
        rw [div_le_iff₀ hpos]
        have h4 := mul_le_mul_of_nonneg_left hj.le (show (0 : ℝ) ≤ 2 ^ (k + 1) by positivity)
        rwa [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow] at h4
      calc Real.log (1 / ‖z - x‖) ≤ Real.log ((2 : ℝ) ^ (k + 1)) := Real.log_le_log (by positivity) h3
        _ = bandTime (k + 1) := by rw [Real.log_pow, bandTime]
    have h5 : bandTime (k + 1) = bandTime k + Real.log 2 := by rw [bandTime, bandTime]; push_cast; ring
    have h6 : 0 ≤ bandTime k + Real.log 2 := by unfold bandTime; positivity
    have h7 := max_le h6 (h2.trans h5.le)
    linarith

/-- **The potentials of two band kernels differ by `O(1)`.** -/
theorem abs_bandCov_sub_le (hK : IsBandKernel K) (hK' : IsBandKernel K') : ∃ M : ℝ, ∀ (n : ℕ) (x z : Space d), |bandCov K 0 n z x - bandCov K' 0 n z x| ≤ M := by
  obtain ⟨M₁, h₁⟩ := bandCov_le_add hK hK'
  obtain ⟨M₂, h₂⟩ := bandCov_le_add hK' hK
  exact ⟨max M₁ M₂, fun n x z => abs_le.2 ⟨by linarith [h₂ n x z, le_max_right M₁ M₂], by linarith [h₁ n x z, le_max_left M₁ M₂]⟩⟩

end ThickPoints.Lh
