import PositiveQMetric.Prelim.E22SharpFamily
import PositiveQMetric.Prelim.E22ApproximationInput

/-! Transfer the sharp buffered-family theorem using only a field-supremum
approximation input from §2.1. The reference level is any fixed quantile. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open HigherDimLFPP HigherDimLFPP.Conc
open scoped ENNReal

namespace PositiveQMetric

theorem e22_buffered_family_of_approximation
    {d : ℕ} (hd : 2 ≤ d) {ι α Ω : Type*} (G : E22BufferedFamily d ι)
    [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
    {κ : Rd d → ℝ} (hκ : IsLFPPKernel κ) (hW : IsWhiteNoise P W)
    {ξ : ℝ} (hξ : 0 < ξ)
    (H : ℕ → Rd d → Ω → ℝ)
    (hH : ∀ n, IsBandVersion P W κ ((2 : ℝ)⁻¹ ^ (n + 1)) 1 (H n))
    (field : α → ℕ → Rd d → Ω → ℝ) (ref : α)
    (hc : ∀ tag n ω, Continuous fun z => field tag n z ω)
    (hm : ∀ tag n z, Measurable (field tag n z))
    (happrox : E22ApproximationInput P H field (max G.R 2))
    {p q : ℝ≥0∞} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (tag : α) (i : ι),
      |Real.log (LQGMetric.lowerQuantile
          (P.map fun ω => lfppDistOn ξ (fun z => field tag n z ω) (G.domain i) (G.x i) (G.y i)) p) -
        Real.log (LQGMetric.lowerQuantile
          (P.map fun ω => lfppDistance d ξ (fun z => field ref n z ω)) q)| ≤
        C * Real.sqrt ((n : ℝ) + 1) := by
  classical
  have := hW.isProbabilityMeasure
  obtain ⟨CS, hCS, hsharp⟩ := e22_sharp_buffered_family hd G hκ hξ hp0 hp1 hq0 hq1
  obtain ⟨rp, L, hrp, _, hL, hcover⟩ := e22_buffered_family_cover hd G
  have hj (i : ι) : PcwJoined (G.domain i) (G.x i) (G.y i) := (hcover i).choose_spec.choose_spec.1
  obtain ⟨δp, lop, hip, hδp0, hδp1, hlop0, hlop1, hhip0, hhip1, hupp, hlowp⟩ := e22_probability_margins hp0 hp1
  obtain ⟨δq, loq, hiq, hδq0, hδq1, hloq0, hloq1, hhiq0, hhiq1, hupq, hlowq⟩ := e22_probability_margins hq0 hq1
  obtain ⟨A, hA, herrorA⟩ := happrox δp hδp0 hδp1
  obtain ⟨B, hB, herrorB⟩ := happrox δq hδq0 hδq1
  let Kp := quantileConst lop.toReal + quantileConst hip.toReal + 2 * quantileConst p.toReal
  let Kq := quantileConst loq.toReal + quantileConst hiq.toReal + 2 * quantileConst q.toReal
  have hKp : 0 ≤ Kp := by dsimp [Kp, quantileConst]; positivity
  have hKq : 0 ≤ Kq := by dsimp [Kq, quantileConst]; positivity
  let σ := Real.sqrt (Real.log 2 + 1)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); linarith)
  refine ⟨ξ * (A + B) + σ * (CS + ξ * (Kp + Kq)), by positivity, ?_⟩
  intro n tag i
  let a : ℝ := (2 : ℝ)⁻¹ ^ (n + 1)
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : a < 1 := by
    exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hlog : Real.log (1 / a) = ((n : ℝ) + 1) * Real.log 2 := by
    simpa only [a, Nat.cast_add, Nat.cast_one] using HigherDimLQGMetric.DGZ.log_one_div_inv_two_pow (n + 1)
  let S := Real.sqrt ((n : ℝ) + 1)
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have ht : Real.sqrt (Real.log (1 / a) + 1) ≤ σ * S := by
    rw [← Real.sqrt_mul (by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); linarith : 0 ≤ Real.log 2 + 1)]
    apply Real.sqrt_le_sqrt
    rw [hlog]
    have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    nlinarith
  have ht₀ : Real.sqrt (Real.log (1 / a)) ≤ σ * S :=
    (Real.sqrt_le_sqrt (show Real.log (1 / a) ≤ Real.log (1 / a) + 1 by linarith)).trans ht
  have hxy : G.x i ≠ G.y i := by
    intro heq
    have h := G.separated i
    rw [← heq, sub_self, norm_zero] at h
    exact (not_le.mpr G.separation_pos) h
  have hrefxy : (0 : Rd d) ≠ e₁ d := (e₁_ne_zero (by omega)).symm
  have hUBox : G.domain i ⊆ Osc.box (0 : Rd d) (max G.R 2) := by
    intro z hz j
    simpa only [PiLp.zero_apply, sub_zero] using
      ((HigherDimLFPP.DGZ.abs_apply_le_norm z j).trans (G.bounded i z hz)).trans (le_max_left _ _)
  have hrefBox : cube d ⊆ Osc.box (0 : Rd d) (max G.R 2) := by
    intro z hz j
    simpa only [PiLp.zero_apply, sub_zero] using ((hz j).le.trans (le_max_right G.R 2))
  have herrorU : P {ω | ∃ z ∈ G.domain i, A * S < |field tag n z ω - H n z ω|} ≤ δp := by
    refine (measure_mono (t := {ω | ∃ z ∈ Osc.box (0 : Rd d) (max G.R 2),
      A * S < |field tag n z ω - H n z ω|}) ?_).trans (herrorA tag n)
    intro ω hω
    obtain ⟨z, hz, he⟩ := hω
    exact ⟨z, hUBox hz, he⟩
  have herrorRef : P {ω | ∃ z ∈ cube d, B * S < |field ref n z ω - H n z ω|} ≤ δq := by
    refine (measure_mono (t := {ω | ∃ z ∈ Osc.box (0 : Rd d) (max G.R 2),
      B * S < |field ref n z ω - H n z ω|}) ?_).trans (herrorB ref n)
    intro ω hω
    obtain ⟨z, hz, he⟩ := hω
    exact ⟨z, hrefBox hz, he⟩
  have hupp' : p + δp ≤ hip := (add_le_add le_rfl (show δp ≤ δp + δp from le_add_self)).trans hupp
  have hlowp' : lop + δp < p := (add_le_add le_rfl (show δp ≤ δp + δp from le_add_self)).trans_lt hlowp
  have hupq' : q + δq ≤ hiq := (add_le_add le_rfl (show δq ≤ δq + δq from le_add_self)).trans hupq
  have hlowq' : loq + δq < q := (add_le_add le_rfl (show δq ≤ δq + δq from le_add_self)).trans_lt hlowq
  have hDp := e22_lfpp_quantile_of_field_error hκ hW ha ha1 (hH n) (hc tag n) (hm tag n)
    (G.isOpen i) ((Osc.isCompact_box (0 : Rd d) (max G.R 2)).isBounded.subset hUBox)
    hxy (hj i) hξ (mul_nonneg hA.le hS0) herrorU hp0 hp1 hlop0 hlop1 hhip0 hhip1 hupp' hlowp'
  have hDq := e22_lfpp_quantile_of_field_error hκ hW ha ha1 (hH n) (hc ref n) (hm ref n)
    (isOpen_cube d) (isBounded_cube d) hrefxy (pcwJoined_cube d) hξ (mul_nonneg hB.le hS0)
    herrorRef hq0 hq1 hloq0 hloq1 hhiq0 hhiq1 hupq' hlowq'
  have hmid := hsharp hW ha ha1 (hH n) i
  let X := Real.log (LQGMetric.lowerQuantile
    (P.map fun ω => lfppDistOn ξ (fun z => field tag n z ω) (G.domain i) (G.x i) (G.y i)) p)
  let X₀ := Real.log (LQGMetric.lowerQuantile
    (P.map fun ω => lfppDistOn ξ (fun z => H n z ω) (G.domain i) (G.x i) (G.y i)) p)
  let Y := Real.log (LQGMetric.lowerQuantile
    (P.map fun ω => lfppDistance d ξ (fun z => field ref n z ω)) q)
  let Y₀ := Real.log (LQGMetric.lowerQuantile
    (P.map fun ω => lfppDistance d ξ (fun z => H n z ω)) q)
  change |X - X₀| ≤ ξ * (A * S) + ξ * Real.sqrt (Real.log (1 / a)) * Kp at hDp
  simp only [← lfppDistance_eq_lfppDistOn] at hDq
  change |Y - Y₀| ≤ ξ * (B * S) + ξ * Real.sqrt (Real.log (1 / a)) * Kq at hDq
  change |X₀ - Y₀| ≤ CS * Real.sqrt (Real.log (1 / a) + 1) at hmid
  change |X - Y| ≤ (ξ * (A + B) + σ * (CS + ξ * (Kp + Kq))) * S
  have htri : |X - Y| ≤ |X - X₀| + |X₀ - Y₀| + |Y - Y₀| := by
    calc
      _ ≤ |X - X₀| + |X₀ - Y| := abs_sub_le _ _ _
      _ ≤ |X - X₀| + (|X₀ - Y₀| + |Y₀ - Y|) := add_le_add le_rfl (abs_sub_le _ _ _)
      _ = _ := by rw [abs_sub_comm Y₀ Y]; ring
  have htp := mul_le_mul_of_nonneg_left ht₀ (mul_nonneg hξ.le hKp)
  have htq := mul_le_mul_of_nonneg_left ht₀ (mul_nonneg hξ.le hKq)
  have hts := mul_le_mul_of_nonneg_left ht hCS.le
  nlinarith

end PositiveQMetric

#print axioms PositiveQMetric.e22_buffered_family_of_approximation
