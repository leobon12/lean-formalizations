import PositiveQMetric.Field.WhiteNoise
import HigherDimLFPP.Exist.CrudeBounds

/-!
# SV-04.2: sharp-band supremum on any bounded region

Paper Lemma 4.1, §4.1, text lines 892–918. We specialize the proved band
supremum estimate to integer cutoffs. The bounded-region adapter is explicit;
its constant depends on the enclosing cube, never on the two cutoffs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Real
open HigherDimLFPP HigherDimLFPP.Crude HigherDimLFPP.SupB

namespace PositiveQMetric

private theorem band_grid_log_le (d : ℕ) {R : ℝ} (hR : 0 ≤ R)
    {n : ℕ} (hn : 1 ≤ n) :
    (d : ℝ) * Real.log (2 * R / ((2 : ℝ) ^ n)⁻¹ + 1) ≤
      (d * (Real.log (2 * R + 1) + Real.log 2)) * n := by
  have hp : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 ≤ Real.log (2 * R + 1) := Real.log_nonneg (by linarith)
  have he : 2 * R / ((2 : ℝ) ^ n)⁻¹ + 1 ≤ (2 * R + 1) * 2 ^ n := by
    rw [div_inv_eq_mul]
    nlinarith
  have hh := Real.log_le_log (by positivity : 0 < 2 * R / ((2 : ℝ) ^ n)⁻¹ + 1) he
  rw [Real.log_mul (by positivity : 2 * R + 1 ≠ 0) (by positivity : (2 : ℝ) ^ n ≠ 0),
    Real.log_pow] at hh
  have hle : Real.log (2 * R / ((2 : ℝ) ^ n)⁻¹ + 1) ≤
      (Real.log (2 * R + 1) + Real.log 2) * n := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg d)]

private theorem band_supMean_le (d : ℕ) (L : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {ell : ℝ} (hell : ell ≤ T * n) :
    supMean d L (m * Real.log 2) ell ≤
      ((√2 * √(Real.log 2) + cOne d L) * √(1 + T) + Osc.blockConst d L √(d : ℝ)) *
        √((m : ℝ) * n) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsm : 1 ≤ √(m : ℝ) := Real.one_le_sqrt.mpr hm'
  have hsn : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr hn'
  have hsq : √(1 + ell) ≤ √(1 + T) * √(n : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  rw [supMean_eq, Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_mul (Nat.cast_nonneg m)]
  have hc := cOne_nonneg d L
  have hB := Osc.blockConst_nonneg d (L := L) (Real.sqrt_nonneg (d : ℝ))
  have hx : 1 ≤ √(m : ℝ) * √(n : ℝ) := by nlinarith
  calc
    (√2 * (√(m : ℝ) * √(Real.log 2)) + cOne d L) * √(1 + ell) +
        Osc.blockConst d L √(d : ℝ)
      ≤ (√2 * (√(m : ℝ) * √(Real.log 2)) + cOne d L) *
          (√(1 + T) * √(n : ℝ)) + Osc.blockConst d L √(d : ℝ) := by gcongr
    _ ≤ _ := by
      have h1 : cOne d L * √(1 + T) * √(n : ℝ) ≤
          cOne d L * √(1 + T) * (√(m : ℝ) * √(n : ℝ)) :=
        mul_le_mul_of_nonneg_left (by nlinarith [Real.sqrt_nonneg (n : ℝ)]) (by positivity)
      have h2 := le_mul_of_one_le_right hB hx
      nlinarith

/-- Sharp band bound for SV-04.2, uniformly in all integer bands on a bounded
region. The event is written with an existential point, so empty regions and
possibly nonmeasurable bounded regions cause no real-supremum convention. -/
theorem sharp_band_sup_prob {d : ℕ} [NeZero d] (K : NoiseKernel d)
    (V : Set (Space d)) (hV : Bornology.IsBounded V) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {W : WhiteNoiseIndex d → Ω → ℝ}, IsWhiteNoise P W →
      ∀ a b : ℕ, a < b → ∀ H : Space d → Ω → ℝ,
      HigherDimLFPP.IsBandVersion P W K.1 ((2 : ℝ) ^ b)⁻¹ ((2 : ℝ) ^ a)⁻¹ H →
      P {ω | ∃ z ∈ V, C * √(((b - a : ℕ) : ℝ) * ((b : ℝ) + 1)) < |H z ω|} ≤
        ENNReal.ofReal ε := by
  obtain ⟨R, hR, hbound⟩ := hV.exists_pos_norm_le
  obtain ⟨L, hL, htail⟩ := exists_bandSup_bounds K.2
  let T : ℝ := d * (Real.log (2 * R + 1) + Real.log 2)
  have hT : 0 ≤ T := by
    dsimp [T]
    exact mul_nonneg (Nat.cast_nonneg d) (add_nonneg (Real.log_nonneg (by linarith))
      (Real.log_pos one_lt_two).le)
  let C₀ := (√2 * √(Real.log 2) + cOne d L) * √(1 + T) + Osc.blockConst d L √(d : ℝ)
  have hC₀ : 0 ≤ C₀ := by
    dsimp [C₀]
    have := cOne_nonneg d L
    have := Osc.blockConst_nonneg d (L := L) (Real.sqrt_nonneg (d : ℝ))
    positivity
  obtain ⟨D, hD, hsmall⟩ := exists_two_mul_exp_le (c := 2 * Real.log 2) (δ := ε)
    (by positivity) hε
  refine ⟨C₀ + D, by positivity, ?_⟩
  intro Ω _ P W hW a b hab H hH
  have hm : 1 ≤ b - a := by omega
  have hn : 1 ≤ b := by omega
  have hmn : b - a ≤ b := Nat.sub_le _ _
  have hv : Real.log (((2 : ℝ) ^ a)⁻¹ / ((2 : ℝ) ^ b)⁻¹) = ((b - a : ℕ) : ℝ) * Real.log 2 := by
    simpa [Nat.sub_sub_self hab.le] using log_band_div (b - a) b hmn
  have hsc : 0 ≤ √(((b - a : ℕ) : ℝ) * ((b : ℝ) + 1)) := Real.sqrt_nonneg _
  have hmean := band_supMean_le d L hT hm hn (band_grid_log_le d hR.le hn)
  have hmean' : supMean d L (((b - a : ℕ) : ℝ) * Real.log 2)
      (d * Real.log (2 * R / ((2 : ℝ) ^ b)⁻¹ + 1)) ≤
      C₀ * √(((b - a : ℕ) : ℝ) * ((b : ℝ) + 1)) :=
    hmean.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (show ((b - a : ℕ) : ℝ) * b ≤ ((b - a : ℕ) : ℝ) * (b + 1) by nlinarith)) hC₀)
  have hh := (htail hW (by positivity) (by simpa [Nat.sub_sub_self hab.le] using band_le (b-a) b)
    hH (V := ((b - a : ℕ) : ℝ) * Real.log 2) (by positivity) hv.le (0 : Space d) hR.le).2.2.2
    (u := D * √(((b - a : ℕ) : ℝ) * ((b : ℝ) + 1))) (by positivity)
  have hsq : (D * √(((b - a : ℕ) : ℝ) * ((b : ℝ) + 1))) ^ 2 /
      (2 * ((b - a : ℕ) : ℝ) * Real.log 2) = D ^ 2 * ((b : ℝ) + 1) / (2 * Real.log 2) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hm0 : ((b - a : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  refine (measure_mono fun ω hω => ?_).trans (hh.trans (ENNReal.ofReal_le_ofReal ?_))
  · obtain ⟨z, hz, hz'⟩ := hω
    refine ⟨z, fun i => ?_, ?_⟩
    · simpa only [PiLp.zero_apply, sub_zero] using
        (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z i : |z i| ≤ ‖z‖).trans
          (hbound z hz)
    · nlinarith
  · rw [show 2 * (((b - a : ℕ) : ℝ) * Real.log 2) =
        2 * ((b - a : ℕ) : ℝ) * Real.log 2 by ring, neg_div, hsq]
    exact hsmall D le_rfl ((b : ℝ) + 1) (by have := Nat.cast_nonneg (α := ℝ) b; linarith)

/-- The band estimate for the coherently coupled sharp fields of the paper,
with the literal difference `H_b-H_a`. -/
theorem sharp_cutoff_difference_prob {d : ℕ} [NeZero d] (K : NoiseKernel d)
    (V : Set (Space d)) (hV : Bornology.IsBounded V) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {W : WhiteNoiseIndex d → Ω → ℝ}, IsWhiteNoise P W →
      ∀ H : ℕ → Space d → Ω → ℝ, (∀ n : ℕ, IsSharpVersion P W K n (H n)) →
      ∀ a b : ℕ, a < b →
      P {ω | ∃ z ∈ V, C * √(((b - a : ℕ) : ℝ) * ((b : ℝ) + 1)) <
        |H b z ω - H a z ω|} ≤ ENNReal.ofReal ε := by
  obtain ⟨C, hC, hbound⟩ := sharp_band_sup_prob K V hV hε
  refine ⟨C, hC, ?_⟩
  intro Ω _ P W hW H hH a b hab
  have hvers : ∀ n, HigherDimLFPP.IsBandVersion P W K.1 ((2 : ℝ) ^ n)⁻¹ 1 (H n) := by
    intro n
    simpa only [IsSharpVersion, dyadicScale, NNReal.coe_natCast,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast] using hH n
  apply hbound hW a b hab (fun z ω => H b z ω - H a z ω)
  exact sub_isBandVersion K.2 hW (by positivity)
    (by simpa only [Nat.sub_sub_self hab.le] using band_le (b - a) b)
    (inv_le_one₀ (by positivity) |>.mpr (one_le_pow₀ (by norm_num))) (hvers b) (hvers a)

end PositiveQMetric

#print axioms PositiveQMetric.sharp_band_sup_prob
#print axioms PositiveQMetric.sharp_cutoff_difference_prob
