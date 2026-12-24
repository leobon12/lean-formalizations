import Mathlib

/-!
# No mean-square derivative

If the second moment of the increments `D r` is at least `c r² log(1/|r|)` near `0`, `c > 0`, then `D r / r` does not converge in
`L²`. No measurability of `D r` is needed. The last statement of Theorem 7.1 follows.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace OddDimQuantumCones.Vk

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

lemma lintegral_sq_eq (f : Ω → ℝ) : ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P = eLpNorm f 2 P ^ 2 := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := P) (f := f) (p := 2) (by norm_num)
  simpa using h.symm

lemma ofReal_sq_le {D L r : ℝ} (hr : r ≠ 0) :
    ENNReal.ofReal (D ^ 2) ≤ ENNReal.ofReal (2 * r ^ 2) * (‖D / r - L‖ₑ ^ 2 + ‖L‖ₑ ^ 2) := by
  have e : ∀ x : ℝ, ‖x‖ₑ ^ 2 = ENNReal.ofReal (x ^ 2) := fun x => by
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [e, e, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h : D = r * ((D / r - L) + L) := by field_simp; ring
  generalize D / r - L = E at *
  rw [h]
  nlinarith [mul_nonneg (sq_nonneg r) (sq_nonneg (E - L))]

/-- The second moment of `D`, if `D / r` is at `L²`-distance at most `1` from `L`. -/
lemma integral_sq_le {D L : Ω → ℝ} (hL : MemLp L 2 P) {r : ℝ} (hr : r ≠ 0)
    (h1 : eLpNorm (fun ω => D ω / r - L ω) 2 P ≤ 1) :
    ∫ ω, D ω ^ 2 ∂P ≤ 2 * r ^ 2 * (1 + (eLpNorm L 2 P ^ 2).toReal) := by
  have hA : eLpNorm L 2 P ^ 2 ≠ ∞ := ENNReal.pow_ne_top hL.eLpNorm_ne_top
  by_cases hi : Integrable (fun ω => D ω ^ 2) P
  swap
  · rw [integral_undef hi]; positivity
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hi.1]
  have h2 : ∫⁻ ω, ENNReal.ofReal (D ω ^ 2) ∂P ≤ ENNReal.ofReal (2 * r ^ 2) * (1 + eLpNorm L 2 P ^ 2) := by
    calc ∫⁻ ω, ENNReal.ofReal (D ω ^ 2) ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (2 * r ^ 2) * (‖D ω / r - L ω‖ₑ ^ 2 + ‖L ω‖ₑ ^ 2) ∂P :=
          lintegral_mono fun ω => ofReal_sq_le hr
      _ = ENNReal.ofReal (2 * r ^ 2) *
            (eLpNorm (fun ω => D ω / r - L ω) 2 P ^ 2 + eLpNorm L 2 P ^ 2) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_right' _ (hL.1.enorm.pow_const 2), lintegral_sq_eq L,
            lintegral_sq_eq fun ω => D ω / r - L ω]
      _ ≤ _ := by gcongr; exact pow_le_one₀ zero_le h1
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp [hA])) h2).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_add ENNReal.one_ne_top hA,
    ENNReal.toReal_one]

lemma tendsto_log_one_div_abs : Tendsto (fun r : ℝ => Real.log (1 / |r|)) (𝓝[≠] 0) atTop := by
  have : (fun r : ℝ => Real.log (1 / |r|)) = fun r => -Real.log r := by
    funext r; rw [one_div, Real.log_inv, Real.log_abs]
  rw [this]
  exact tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsNE_zero

/-- **No mean-square derivative**, for increments `D r`, with the lower bound near `r = 0`. -/
theorem no_ms_deriv_of_eventually {D : ℝ → Ω → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ r in 𝓝[≠] (0 : ℝ), c * (r ^ 2 * Real.log (1 / |r|)) ≤ ∫ ω, D r ω ^ 2 ∂P) :
    ¬ ∃ L : Ω → ℝ, MemLp L 2 P ∧ Tendsto (fun r : ℝ => eLpNorm (fun ω => D r ω / r - L ω) 2 P) (𝓝[≠] 0) (𝓝 0) := by
  rintro ⟨L, hL, ht⟩
  set a : ℝ := (eLpNorm L 2 P ^ 2).toReal
  have h1 : ∀ᶠ r in 𝓝[≠] (0 : ℝ), eLpNorm (fun ω => D r ω / r - L ω) 2 P ≤ 1 :=
    (ht.eventually (gt_mem_nhds one_pos)).mono fun _ h => h.le
  have h2 := tendsto_log_one_div_abs.eventually (eventually_gt_atTop (2 * (1 + a) / c))
  have h3 : ∀ᶠ r in 𝓝[≠] (0 : ℝ), r ≠ 0 := self_mem_nhdsWithin
  obtain ⟨r, hr, hr1, hr2, hr0⟩ := (h.and (h1.and (h2.and h3))).exists
  have h4 := hr.trans (integral_sq_le hL hr0 hr1)
  rw [div_lt_iff₀ hc] at hr2
  have h5 : 0 < r ^ 2 := by positivity
  nlinarith [mul_lt_mul_of_pos_left hr2 h5]

/-- **No mean-square derivative**: if `E (Y_{t+r} - Y_t)² ≥ c r² log(1/|r|)` for `0 < |r| ≤ r₀`, then the
difference quotients of `Y` at `t` have no limit in `L²`. -/
theorem no_ms_deriv {Y : ℝ → Ω → ℝ} {t c r₀ : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀)
    (h : ∀ r : ℝ, r ≠ 0 → |r| ≤ r₀ →
      c * (r ^ 2 * Real.log (1 / |r|)) ≤ ∫ ω, (Y (t + r) ω - Y t ω) ^ 2 ∂P) :
    ¬ ∃ L : Ω → ℝ, MemLp L 2 P ∧
      Tendsto (fun r : ℝ => eLpNorm (fun ω => (Y (t + r) ω - Y t ω) / r - L ω) 2 P) (𝓝[≠] 0) (𝓝 0) := by
  refine no_ms_deriv_of_eventually (D := fun r ω => Y (t + r) ω - Y t ω) hc ?_
  have h1 : ∀ᶠ r in 𝓝[≠] (0 : ℝ), |r| ≤ r₀ := by
    refine nhdsWithin_le_nhds ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hr₀] with r hr
    simpa using hr
  filter_upwards [h1, self_mem_nhdsWithin] with r hr hr0 using h r hr0 hr

end OddDimQuantumCones.Vk
