import PositiveQMetric.Prelim.E21LinearMean
import HigherDimLFPP.Field.Version

/-! A local oscillation tail on enlarged cutoff boxes. Splitting at the
box radius removes the large common Gaussian value before concentration. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set
open HigherDimLFPP

namespace PositiveQMetric

/-- Local oscillations have variance scale `log(b/a)+1`, rather than the
full point variance `log(1/a)`. No Q or ξ hypothesis occurs. -/
theorem sharp_field_enlarged_oscillation_tail
    {d : ℕ} [NeZero d] {κ : Rd d → ℝ} (hκ : IsLFPPKernel κ)
    {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ},
      IsWhiteNoise P W → ∀ {a b : ℝ}, 0 < a → a ≤ b → b ≤ 1 →
      ∀ {H : Rd d → Ω → ℝ}, IsBandVersion P W κ a 1 H →
      ∀ (g : Rd d) {t : ℝ}, 0 ≤ t →
      P {ω | ∃ z ∈ Osc.box g (R * b), ∃ w ∈ Osc.box g (R * b),
        C * (Real.log (b / a) + 1) + t < |H z ω - H w ω|} ≤
        ENNReal.ofReal (4 * Real.exp (-t ^ 2 / (C * (Real.log (b / a) + 1)))) := by
  obtain ⟨L₀, hL₀, hinc⟩ := exists_norm_bandVec_sub_sq_le hκ
  let L := L₀ + 1
  have hL : 0 < L := by dsimp [L]; linarith
  have hinc' : ∀ a : ℝ, 0 < a → ∀ (b : ℝ) (z w : Rd d),
      ‖bandVec κ a b z - bandVec κ a b w‖ ^ 2 ≤ L * ‖z - w‖ ^ 2 / a ^ 2 := by
    intro a ha b z w
    refine (hinc a ha b z w).trans ?_
    gcongr
    dsimp [L]
    linarith
  let c := (d : ℝ) * Real.log (2 * R + 1)
  have hc : 0 ≤ c := mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by linarith))
  obtain ⟨C₀, hC₀, hmean⟩ := supMean_le_linear d L hc
  let B := Osc.blockConst d L (Real.sqrt (d : ℝ) * R)
  let Q := (Real.sqrt (d : ℝ) * R) ^ 2 * L
  have hB : 0 ≤ B := Osc.blockConst_nonneg d (by positivity)
  have hQ : 0 < Q := by
    have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
    dsimp [Q]
    positivity
  let C := max (2 * B + 2 * C₀) (32 * (Q + 1)) + 1
  have hC : 0 < C := by dsimp [C]; linarith [le_max_right (2 * B + 2 * C₀) (32 * (Q + 1))]
  have hCshift : 2 * B + 2 * C₀ ≤ C := by
    dsimp [C]
    linarith [le_max_left (2 * B + 2 * C₀) (32 * (Q + 1))]
  have hCden : 32 * (Q + 1) ≤ C := by
    dsimp [C]
    linarith [le_max_right (2 * B + 2 * C₀) (32 * (Q + 1))]
  refine ⟨C, hC, fun {Ω} _ {P W} hW {a b} ha hab hb1 {H} hH g {t} ht => ?_⟩
  have hb : 0 < b := ha.trans_le hab
  let v := Real.log (b / a) + 1
  have hv : 1 ≤ v := by
    have := Real.log_nonneg ((one_le_div ha).mpr hab)
    dsimp [v]
    linarith
  have hv0 : 0 < v := by linarith
  let M := SupB.supMean d L v (d * v + c)
  have hM : M ≤ C₀ * v := hmean (Real.log_nonneg ((one_le_div ha).mpr hab))
  have hℓ : (d : ℝ) * Real.log (2 * (R * b) / a + 1) ≤ d * v + c := by
    have h := HigherDimLQGMetric.DGZ.log_two_mul_div_add_one_le ha hab hR.le
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    dsimp [v, c]
    nlinarith [mul_le_mul_of_nonneg_left h hd]
  obtain ⟨Hc, hHc⟩ := exists_isBandVersion hκ hW hb 1
  have hHf := SupB.sub_isBandVersion hκ hW ha hab hb1 hH hHc
  have hpF := SupB.bandSup_tail hκ hW ha hab hHf hL (hinc' a ha b) hv0
    (by dsimp [v]; linarith) g (R := R * b) (by positivity) hℓ (u := t / 4) (by positivity)
  have hpC := Osc.box_osc_tail hW hb hHc hL.le (hinc' b hb 1) g hR.le
    (u := t / 4) (by positivity)
  have hsub : {ω | ∃ z ∈ Osc.box g (R * b), ∃ w ∈ Osc.box g (R * b),
      C * v + t < |H z ω - H w ω|} ⊆
      {ω | ∃ z ∈ Osc.box g (R * b), ∃ w ∈ Osc.box g (R * b),
        2 * (B + t / 4) < |Hc z ω - Hc w ω|} ∪
      {ω | ∃ z ∈ Osc.box g (R * b), M + t / 4 < |H z ω - Hc z ω|} := by
    rintro ω ⟨z, hz, w, hw, hzw⟩
    by_contra hn
    simp only [mem_union, not_or] at hn
    have hc' : |Hc z ω - Hc w ω| ≤ 2 * (B + t / 4) := by
      by_contra h
      exact hn.1 ⟨z, hz, w, hw, lt_of_not_ge h⟩
    have hfz : |H z ω - Hc z ω| ≤ M + t / 4 := by
      by_contra h
      exact hn.2 ⟨z, hz, lt_of_not_ge h⟩
    have hfw : |H w ω - Hc w ω| ≤ M + t / 4 := by
      by_contra h
      exact hn.2 ⟨w, hw, lt_of_not_ge h⟩
    have htri : |H z ω - H w ω| ≤
        |Hc z ω - Hc w ω| + |H z ω - Hc z ω| + |H w ω - Hc w ω| := by
      have hid : H z ω - H w ω = (Hc z ω - Hc w ω) +
          (H z ω - Hc z ω) + -(H w ω - Hc w ω) := by ring
      rw [hid]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (by rw [abs_neg]))
    have hsh := mul_le_mul_of_nonneg_right hCshift hv0.le
    nlinarith [mul_nonneg hB (by linarith : 0 ≤ v - 1)]
  have hpC' : P {ω | ∃ z ∈ Osc.box g (R * b), ∃ w ∈ Osc.box g (R * b),
      2 * (B + t / 4) < |Hc z ω - Hc w ω|} ≤
      ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (C * v))) := by
    refine hpC.trans (ENNReal.ofReal_le_ofReal ?_)
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    change -(t / 4) ^ 2 / (2 * Q) ≤ -t ^ 2 / (C * v)
    have hden : 32 * Q ≤ C * v := by nlinarith [mul_le_mul_of_nonneg_left hv hC.le]
    have hdiv := div_le_div_of_nonneg_left (sq_nonneg t) (by positivity : 0 < 32 * Q) hden
    calc
      _ = -(t ^ 2 / (32 * Q)) := by field_simp; ring
      _ ≤ -(t ^ 2 / (C * v)) := neg_le_neg hdiv
      _ = _ := by ring
  have hpF' : P {ω | ∃ z ∈ Osc.box g (R * b), M + t / 4 < |H z ω - Hc z ω|} ≤
      ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (C * v))) := by
    refine hpF.trans (ENNReal.ofReal_le_ofReal ?_)
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hden : 32 * v ≤ C * v := by nlinarith
    have hdiv := div_le_div_of_nonneg_left (sq_nonneg t) (by positivity : 0 < 32 * v) hden
    calc
      _ = -(t ^ 2 / (32 * v)) := by field_simp; ring
      _ ≤ -(t ^ 2 / (C * v)) := neg_le_neg hdiv
      _ = _ := by ring
  calc
    _ ≤ P ({ω | ∃ z ∈ Osc.box g (R * b), ∃ w ∈ Osc.box g (R * b),
          2 * (B + t / 4) < |Hc z ω - Hc w ω|} ∪
        {ω | ∃ z ∈ Osc.box g (R * b), M + t / 4 < |H z ω - Hc z ω|}) := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (C * v))) +
        ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (C * v))) := add_le_add hpC' hpF'
    _ = ENNReal.ofReal (4 * Real.exp (-t ^ 2 / (C * v))) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end PositiveQMetric

#print axioms PositiveQMetric.sharp_field_enlarged_oscillation_tail
