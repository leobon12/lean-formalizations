import PositiveQMetric.S07.Envelopes
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Rates of the envelopes and the running ratio

SV-07.6, Lemma 7.2, paper text lines 1533–1553. The results below are
deterministic helpers: the rates of the input sequences must be supplied
by Proposition 4.4 and Corollary 6.3 when applied to LFPP.
-/

noncomputable section
open Filter Topology

namespace PositiveQMetric

theorem log_pow2 (t : ℝ) : Real.log (pow2 t) = t * Real.log 2 :=
  Real.log_rpow (by norm_num) _

/-- Extend an asymptotic linear upper bound to every natural index. -/
theorem affine_upper_of_div_tendsto {f : ℕ → ℝ} {l : ℝ}
    (hf : Tendsto (fun n => f n / n) atTop (𝓝 l)) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ n : ℕ, f n ≤ H + (l + ε) * n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hf.eventually_lt_const (by linarith : l < l + ε))
  let H := max 0 ((Finset.range (N + 1)).sup' (by simp)
    (fun j => f j - (l + ε) * j))
  refine ⟨H, le_max_left _ _, fun n => ?_⟩
  by_cases hn : n ≤ N
  · have h : f n - (l + ε) * n ≤ H :=
      (Finset.le_sup' (fun j => f j - (l + ε) * j)
        (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
    linarith
  · have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have h := (div_lt_iff₀ hn0).mp (hN n (by omega))
    have hH : 0 ≤ H := le_max_left _ _
    nlinarith

/-- Two-sided affine bounds at every positive slack imply the rate. -/
theorem div_tendsto_of_affine_bounds {f : ℕ → ℝ} {l : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ H : ℝ, 0 ≤ H ∧ ∀ n : ℕ,
      -H + (l - ε) * n ≤ f n ∧ f n ≤ H + (l + ε) * n) :
    Tendsto (fun n => f n / n) atTop (𝓝 l) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨H, _, hH⟩ := h ((l - x) / 2) (by linarith)
    have hlim : Tendsto (fun n : ℕ => -H / n + (l - (l - x) / 2))
        atTop (𝓝 (l - (l - x) / 2)) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat (-H)).add_const (l - (l - x) / 2)
    filter_upwards [hlim.eventually_const_lt (by linarith : x < l - (l - x) / 2),
      eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlow := (div_le_div_iff_of_pos_right hn0).mpr (hH n).1
    rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hn0)] at hlow
    exact hn.trans_le hlow
  · intro x hx
    obtain ⟨H, _, hH⟩ := h ((x - l) / 2) (by linarith)
    have hlim : Tendsto (fun n : ℕ => H / n + (l + (x - l) / 2))
        atTop (𝓝 (l + (x - l) / 2)) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat H).add_const (l + (x - l) / 2)
    filter_upwards [hlim.eventually_lt_const (by linarith : l + (x - l) / 2 < x),
      eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hupp := (div_le_div_iff_of_pos_right hn0).mpr (hH n).2
    rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hn0)] at hupp
    exact hupp.trans_lt hn

/-- The minimum envelope preserves the exponent, even if its slope is negative. -/
theorem crossingEnvelope_log_rate {c : ℕ → ℝ} (hc : ∀ n, 0 < c n)
    {χ η : ℝ} (hη : 0 < η)
    (hrate : Tendsto (fun n : ℕ => Real.log (c n) / n) atTop (𝓝 (-χ * Real.log 2))) :
    Tendsto (fun n : ℕ => Real.log (crossingEnvelope c (χ - η) n) / n)
      atTop (𝓝 (-χ * Real.log 2)) := by
  apply div_tendsto_of_affine_bounds
  intro ε hε
  obtain ⟨H₁, hH₁, hupp⟩ := affine_upper_of_div_tendsto hrate hε
  have hneg : Tendsto (fun n : ℕ => -Real.log (c n) / n)
      atTop (𝓝 (χ * Real.log 2)) := by simpa [neg_div] using hrate.neg
  obtain ⟨H₂, hH₂, hlow⟩ := affine_upper_of_div_tendsto hneg hε
  refine ⟨H₁ + H₂, add_nonneg hH₁ hH₂, fun n => ?_⟩
  constructor
  · obtain ⟨j, hj, heq⟩ := crossingEnvelope_attained c (χ - η) n
    rw [heq, Real.log_mul (hc j).ne' (pow2_pos _).ne', log_pow2,
      Nat.cast_sub hj]
    have hjr : (j : ℝ) ≤ n := Nat.cast_le.mpr hj
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have he := mul_nonneg (show 0 ≤ η * Real.log 2 + ε by positivity)
      (sub_nonneg.mpr hjr)
    nlinarith [hlow j]
  · have hlog := Real.log_le_log (crossingEnvelope_pos hc (χ - η) n)
      (crossingEnvelope_le c (χ - η) n)
    nlinarith [hupp n]

/-- Equal logarithmic rates make the running record ratio subexponential. -/
theorem recordRatio_log_sublinear {A C : ℕ → ℝ}
    (hA : ∀ n, 0 < A n) (hC : ∀ n, 0 < C n) {l : ℝ}
    (hArate : Tendsto (fun n : ℕ => Real.log (A n) / n) atTop (𝓝 l))
    (hCrate : Tendsto (fun n : ℕ => Real.log (C n) / n) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => Real.log (recordRatio A C n) / n) atTop (𝓝 0) := by
  have hratio : Tendsto (fun n : ℕ => Real.log (A n / C n) / n) atTop (𝓝 0) := by
    simpa only [Real.log_div (hA _).ne' (hC _).ne', sub_div, sub_self] using hArate.sub hCrate
  apply div_tendsto_of_affine_bounds
  intro ε hε
  obtain ⟨H, hH, hupp⟩ := affine_upper_of_div_tendsto hratio hε
  refine ⟨H, hH, fun n => ⟨?_, ?_⟩⟩
  · have hlog := Real.log_nonneg (one_le_recordRatio A C n)
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  · have hRn : recordRatio A C n ≤ Real.exp (H + ε * n) := by
      apply max_le
      · exact Real.one_le_exp (by positivity)
      · apply Finset.sup'_le
        intro j hj
        have hjr : (j : ℝ) ≤ n := Nat.cast_le.mpr (by simpa using hj)
        have h := hupp j
        have hlog : Real.log (A j / C j) ≤ H + ε * n := by
          nlinarith [mul_le_mul_of_nonneg_left hjr hε.le]
        exact (Real.log_le_iff_le_exp (div_pos (hA j) (hC j))).mp hlog
    have hlog := Real.log_le_log (recordRatio_pos A C n) hRn
    simpa using hlog

theorem combinedEnvelope_log_rate {A C : ℕ → ℝ}
    (hA : ∀ n, 0 < A n) (hC : ∀ n, 0 < C n) {l : ℝ}
    (hArate : Tendsto (fun n : ℕ => Real.log (A n) / n) atTop (𝓝 l))
    (hCrate : Tendsto (fun n : ℕ => Real.log (C n) / n) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => Real.log (combinedEnvelope A C n) / n) atTop (𝓝 l) := by
  have hR := recordRatio_log_sublinear hA hC hArate hCrate
  have heq : (fun n : ℕ => Real.log (combinedEnvelope A C n) / n) =
      fun n => Real.log (recordRatio A C n) / n + Real.log (C n) / n := by
    funext n
    rw [combinedEnvelope, Real.log_mul (recordRatio_pos A C n).ne' (hC n).ne', add_div]
  rw [heq]
  simpa using hR.add hCrate

end PositiveQMetric
