import PositiveQMetric.Prelim.E21WorkingOscillation
import PositiveQMetric.Prelim.E21LogScale
import PositiveQMetric.Prelim.E21PolynomialScale

/-! Lemma 2.5(3), equation (2.14), for the sharp field. The event
quantifies over every center in the working region. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open HigherDimLFPP

namespace PositiveQMetric

/-- Equation (2.14) for a sharp field, uniformly over all centers in a
fixed working box and over all continuous versions of the white noise. -/
theorem sharp_field_polynomial_oscillation_tail
    {d : ℕ} [NeZero d] {κ : Rd d → ℝ} (hκ : IsLFPPKernel κ)
    {R S A δ : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S) (hA : 0 ≤ A) (hδ : 0 < δ)
    (x₀ : Rd d) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ m : ℝ in atTop,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ},
      IsWhiteNoise P W → ∀ {H : Rd d → Ω → ℝ},
      IsBandVersion P W κ ((2 : ℝ) ^ (-m)) 1 H →
      P {ω | ∃ x ∈ Osc.box x₀ S,
        ∃ z ∈ Osc.box x (R * ((1 + m) ^ A * (2 : ℝ) ^ (-m))),
        ∃ w ∈ Osc.box x (R * ((1 + m) ^ A * (2 : ℝ) ^ (-m))),
        δ * m < |H z ω - H w ω|} ≤
        ENNReal.ofReal (C * Real.exp (-c * m ^ 2 / Real.log (m + 2))) := by
  obtain ⟨D, hD, hworking⟩ := sharp_field_working_oscillation_tail hκ hR
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B := A + 1 / Real.log 2
  have hB : 0 < B := by dsimp [B]; positivity
  let c := δ ^ 2 / (8 * D * B)
  have hc : 0 < c := by dsimp [c]; positivity
  let k := (d : ℝ) * Real.log 2
  have hk : 0 ≤ k := mul_nonneg (Nat.cast_nonneg d) hlog2.le
  let C := 4 * Real.exp (d * Real.log (2 * S + 1))
  have hC : 0 < C := by dsimp [C]; positivity
  let v : ℝ → ℝ := fun m => A * Real.log (m + 1) + 1
  have hvlim : Tendsto (fun m => v m / m) atTop (𝓝 0) := by
    have h := ((log_add_div_tendsto_zero 1).const_mul A).add tendsto_inv_atTop_zero
    convert h using 1
    · funext m
      dsimp [v]
      ring
    · simp
  have hvsmall := hvlim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < δ / (2 * D)))
  have hlogsmall := (log_add_div_tendsto_zero 2).eventually
    (Iio_mem_nhds (by positivity : (0 : ℝ) < c / (k + 1)))
  have hbsmall := (polynomial_cutoff_tendsto_zero A).eventually
    (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  refine ⟨C, c, hC, hc, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hvsmall, hlogsmall, hbsmall]
    with m hm hvm hlogm hbm
  intro Ω _ P W hW H hH
  have hm0 : 0 < m := by linarith
  have hmp : 0 < m + 1 := by linarith
  have hlogp : 0 < Real.log (m + 2) := Real.log_pos (by linarith)
  have hv : 0 < v m := by
    have hl : 0 ≤ Real.log (m + 1) := Real.log_nonneg (by linarith)
    dsimp [v]
    positivity
  have hvbound : v m ≤ B * Real.log (m + 2) := by
    have h₁ : Real.log (m + 1) ≤ Real.log (m + 2) :=
      Real.log_le_log hmp (by linarith)
    have h₂ : Real.log 2 ≤ Real.log (m + 2) :=
      Real.log_le_log (by norm_num) (by linarith)
    have h₃ : 1 ≤ (1 / Real.log 2) * Real.log (m + 2) := by
      have h := (one_le_div hlog2).mpr h₂
      simpa only [div_eq_mul_inv, mul_comm, one_mul] using h
    dsimp [v, B]
    nlinarith [mul_le_mul_of_nonneg_left h₁ hA]
  have hshift : D * v m ≤ δ * m / 2 := by
    have h := (div_le_iff₀ hm0).mp hvm.le
    have h' := mul_le_mul_of_nonneg_left h hD.le
    calc
      D * v m ≤ D * (δ / (2 * D) * m) := h'
      _ = δ * m / 2 := by field_simp
  have hentropy : k * m ≤ c * m ^ 2 / Real.log (m + 2) := by
    have hcross := (div_le_div_iff₀ hm0 (by positivity : 0 < k + 1)).mp hlogm.le
    apply (le_div_iff₀ hlogp).mpr
    nlinarith [mul_le_mul_of_nonneg_right hcross hm0.le,
      mul_nonneg hm0.le hlogp.le]
  have hden : 4 * D * v m ≤ 4 * D * (B * Real.log (m + 2)) :=
    mul_le_mul_of_nonneg_left hvbound (by positivity)
  have hgauss := div_le_div_of_nonneg_left (by positivity : 0 ≤ δ ^ 2 * m ^ 2)
    (by positivity : 0 < 4 * D * v m) hden
  have hidentity : δ ^ 2 * m ^ 2 / (4 * D * (B * Real.log (m + 2))) =
      2 * c * m ^ 2 / Real.log (m + 2) := by
    dsimp [c]
    field_simp
    ring
  rw [hidentity] at hgauss
  have hexponent : k * m - δ ^ 2 * m ^ 2 / (4 * D * v m) ≤
      -c * m ^ 2 / Real.log (m + 2) := by
    rw [show 2 * c * m ^ 2 / Real.log (m + 2) =
      2 * (c * m ^ 2 / Real.log (m + 2)) by ring] at hgauss
    rw [show -c * m ^ 2 / Real.log (m + 2) =
      -(c * m ^ 2 / Real.log (m + 2)) by ring]
    linarith
  let a := (2 : ℝ) ^ (-m)
  let b := (1 + m) ^ A * a
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have ha1 : a ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hab : a ≤ b := by
    have hpow := Real.one_le_rpow (by linarith : 1 ≤ 1 + m) hA
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow ha.le
  have hb1 : b ≤ 1 := hbm.le
  have hlogba : Real.log (b / a) + 1 = v m := by
    rw [show b / a = (1 + m) ^ A from mul_div_cancel_right₀ _ ha.ne',
      Real.log_rpow (by linarith : 0 < 1 + m), add_comm 1 m]
  have hloga : Real.log (1 / a) = m * Real.log 2 := by
    rw [one_div, Real.log_inv]
    dsimp [a]
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    ring
  have hp := hworking hW ha hab hb1 hH x₀ hS (t := δ * m / 2) (by positivity)
  rw [hlogba] at hp
  have hgrid : Real.log ((Osc.grid x₀ S a).card : ℝ) ≤
      k * m + d * Real.log (2 * S + 1) := by
    have h₁ := SupB.log_card_grid_le x₀ hS ha
    have h₂ := HigherDimLQGMetric.DGZ.log_two_mul_div_add_one_le ha ha1 hS
    simp only [mul_one] at h₂
    rw [hloga] at h₂
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    dsimp [k]
    nlinarith [mul_le_mul_of_nonneg_left h₂ hd]
  have hcardpos : 0 < ((Osc.grid x₀ S a).card : ℝ) := by
    have := Osc.one_le_card_grid x₀ S a
    exact_mod_cast (by omega : 0 < (Osc.grid x₀ S a).card)
  have hcard : ((Osc.grid x₀ S a).card : ℝ) ≤
      Real.exp (k * m + d * Real.log (2 * S + 1)) := by
    rw [← Real.exp_log hcardpos]
    exact Real.exp_le_exp.mpr hgrid
  have hsub : {ω | ∃ x ∈ Osc.box x₀ S, ∃ z ∈ Osc.box x (R * b),
      ∃ w ∈ Osc.box x (R * b), δ * m < |H z ω - H w ω|} ⊆
      {ω | ∃ x ∈ Osc.box x₀ S, ∃ z ∈ Osc.box x (R * b),
        ∃ w ∈ Osc.box x (R * b), D * v m + δ * m / 2 < |H z ω - H w ω|} := by
    rintro ω ⟨x, hx, z, hz, w, hw, hzw⟩
    exact ⟨x, hx, z, hz, w, hw, by linarith⟩
  refine (measure_mono hsub).trans (hp.trans (ENNReal.ofReal_le_ofReal ?_))
  calc
    _ ≤ Real.exp (k * m + d * Real.log (2 * S + 1)) *
        (4 * Real.exp (-(δ * m / 2) ^ 2 / (D * v m))) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = C * Real.exp (k * m - δ ^ 2 * m ^ 2 / (4 * D * v m)) := by
      have heq : -(δ * m / 2) ^ 2 / (D * v m) = -(δ ^ 2 * m ^ 2 / (4 * D * v m)) := by
        field_simp
        ring
      rw [heq]
      dsimp [C]
      simp only [Real.exp_add, Real.exp_sub, Real.exp_neg]
      ring
    _ ≤ C * Real.exp (-c * m ^ 2 / Real.log (m + 2)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexponent) hC.le

end PositiveQMetric

#print axioms PositiveQMetric.sharp_field_polynomial_oscillation_tail
