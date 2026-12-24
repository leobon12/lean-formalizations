import AlmostSureLFPP.ExqTail
import AlmostSureLFPP.ExpMedian

/-!
# The exponent in the plane, part 9: the theorem

`plane_exponent`: for every radial nonnegative mollifier `ϱ` with integral one and all `0 < a < b`, `log Med(crossing of C_b \ C_a for h ∗ ϱ_ε) / log ε → 1 - ψ q` as `ε ↓ 0` through all reals, `q` the exponent `IsLFPPExponent` of the planar library.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric NonposCharge
open HigherDimLQGMetric (normLGFLaw)
open SupercriticalLQGUniqueness
open scoped ENNReal

namespace AlmostSureLFPP.Exq

/-- `K e^{ψ(C√n + C)}` is absorbed by a power. -/
theorem absorb {K ψ C η : ℝ} (hK : 0 < K) (hη : 0 < η) : ∀ᶠ n : ℕ in atTop, K * Real.exp (ψ * (C * √n + C)) ≤ (2 : ℝ) ^ (η * n) := by
  have hc : 0 < η * Real.log 2 := mul_pos hη (Real.log_pos one_lt_two)
  have h1 : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h1.eventually_ge_atTop ((|ψ * C| + |Real.log K + ψ * C|) / (η * Real.log 2)), h1.eventually_ge_atTop 1] with n h2 h3
  rw [div_le_iff₀ hc] at h2
  rw [Real.rpow_def_of_pos two_pos, ← Real.exp_log hK, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h4 : √(n : ℝ) * √n = n := Real.mul_self_sqrt n.cast_nonneg
  have h5 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ √(n : ℝ))
  have h6 := mul_le_mul_of_nonneg_right (le_abs_self (ψ * C)) (by linarith : 0 ≤ √(n : ℝ))
  have h7 := le_mul_of_one_le_right (abs_nonneg (Real.log K + ψ * C)) h3
  have h8 := le_abs_self (Real.log K + ψ * C)
  have h9 : √(n : ℝ) * (√n * (η * Real.log 2)) = Real.log 2 * (η * n) := by rw [← mul_assoc, h4]; ring
  rw [h9] at h5
  nlinarith

/-- A power is bounded on `[t/2, t]`. -/
theorem rpow_bound {t : ℝ} (ht : 0 < t) (p : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ u : ℝ, t / 2 ≤ u → u ≤ t → u ^ p ≤ K := by
  refine ⟨t ^ p + (t / 2) ^ p, by positivity, fun u h1 h2 => ?_⟩
  have h0 : 0 < t / 2 := by positivity
  have a1 : 0 < t ^ p := by positivity
  have a2 : 0 < (t / 2) ^ p := by positivity
  rcases le_total 0 p with hp | hp
  · have := Real.rpow_le_rpow (h0.le.trans h1) h2 hp; linarith
  · have := Real.rpow_le_rpow_of_nonpos h0 h1 hp; linarith

theorem plane_tails {ψ q : ℝ} (hψ : ψ ∈ Ioi (0 : ℝ)) (hq : IsLFPPExponent ⟨ψ, hψ⟩ q) (ϱ : Mollifier 2) {a b : ℝ} (ha : 0 < a) (hab : a < b) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε : Scale in Assembly.smallScales, normLGFLaw 2 {h | cross ψ ϱ a b ε h < ENNReal.ofReal (ε.1 ^ (1 - ψ * q + η))} < 2⁻¹ ∧ normLGFLaw 2 {h | ENNReal.ofReal (ε.1 ^ (1 - ψ * q - η)) < cross ψ ϱ a b ε h} < 2⁻¹ := by
  have hb : 0 < b := ha.trans hab
  set s : ℝ := 1 / (4 * b) with hs
  have hs0 : 0 < s := by positivity
  have hη2 : 0 < η / 2 := by positivity
  obtain ⟨C, -, H⟩ := dyadic_tails hψ hq ϱ ha hab hs0 (by rw [hs]; field_simp; norm_num) hη2 (ζ := 1 / 8) (by norm_num)
  obtain ⟨K₁, hK₁, h₁⟩ := rpow_bound (inv_pos.2 hs0) (1 - ψ * q + η)
  obtain ⟨K₂, hK₂, h₂⟩ := rpow_bound (inv_pos.2 hs0) (-(1 - ψ * q - η))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (H.and ((absorb (ψ := ψ) (C := C) (mul_pos hK₁ hs0) hη2).and (absorb (ψ := ψ) (C := C) (mul_pos hK₂ (inv_pos.2 hs0)) hη2)))
  have hlt : ENNReal.ofReal (2 * (1 / 8)) < 2⁻¹ := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
  filter_upwards [Exp.eventually_scale_lt (show 0 < (2 : ℝ)⁻¹ ^ N * s⁻¹ by positivity)] with ε hε
  have hε0 := ε.2
  have hsε : s * ε.1 < (2 : ℝ)⁻¹ ^ N := by
    rw [← div_eq_mul_inv, lt_div_iff₀ hs0] at hε; linarith
  obtain ⟨n, n1, n2⟩ := exists_nat_pow_near_of_lt_one (mul_pos hs0 hε0) (hsε.le.trans (pow_le_one₀ (by norm_num) (by norm_num))) (y := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
  have hnN : N ≤ n := by
    by_contra hlt'
    exact absurd (n1.trans hsε) (not_lt.2 (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)))
  obtain ⟨g, k1, k2⟩ := hN n hnN
  have n1' : (2 : ℝ)⁻¹ ^ n / 2 ≤ s * ε.1 := by rw [pow_succ] at n1; linarith
  obtain ⟨t1, t2⟩ := g ε n1' n2
  -- `ε = 2^{-n} u`, `u ∈ [1/(2s), 1/s]`
  set δ : ℝ := (2 : ℝ)⁻¹ ^ n with hδ
  have hδ0 : 0 < δ := by positivity
  have hδp : ∀ p : ℝ, δ ^ p = (2 : ℝ) ^ (-p * n) := fun p => by
    rw [hδ, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le]; congr 1; ring
  set u := ε.1 / δ with hu
  have hu0 : 0 < u := div_pos hε0 hδ0
  have hεu : ε.1 = δ * u := by rw [hu]; field_simp
  have hu1 : s⁻¹ / 2 ≤ u := by
    rw [hu, le_div_iff₀ hδ0, show s⁻¹ / 2 * δ = δ / 2 / s by field_simp, div_le_iff₀ hs0]; linarith
  have hu2 : u ≤ s⁻¹ := by rw [hu, div_le_iff₀ hδ0, ← div_eq_inv_mul, le_div_iff₀ hs0]; linarith
  have b1 := h₁ u hu1 hu2
  have b2 := h₂ u hu1 hu2
  constructor
  · refine (measure_mono fun h hh => ?_).trans_lt (t1.trans_lt hlt)
    refine lt_of_lt_of_le hh (ENNReal.ofReal_le_ofReal ?_)
    rw [hεu, Real.mul_rpow hδ0.le hu0.le, hδp, le_inv_mul_iff₀ (by positivity)]
    have e : (2 : ℝ) ^ (-(1 - ψ * q + η) * n) * 2 ^ (η / 2 * n) = 2 ^ (-(1 - ψ * q + η / 2) * n) := by rw [← Real.rpow_add two_pos]; congr 1; ring
    rw [← e]
    have hz : 0 < (2 : ℝ) ^ (-(1 - ψ * q + η) * n) := Real.rpow_pos_of_pos two_pos _
    have hw : 0 < s * Real.exp (ψ * (C * √n + C)) := by positivity
    calc s * Real.exp (ψ * (C * √n + C)) * ((2 : ℝ) ^ (-(1 - ψ * q + η) * n) * u ^ (1 - ψ * q + η))
        = (2 : ℝ) ^ (-(1 - ψ * q + η) * n) * (u ^ (1 - ψ * q + η) * (s * Real.exp (ψ * (C * √n + C)))) := by ring
      _ ≤ (2 : ℝ) ^ (-(1 - ψ * q + η) * n) * (K₁ * (s * Real.exp (ψ * (C * √n + C)))) := by gcongr
      _ ≤ _ := by rw [← mul_assoc K₁]; exact mul_le_mul_of_nonneg_left k1 hz.le
  · refine (measure_mono fun h hh => ?_).trans_lt (t2.trans_lt hlt)
    refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hh
    rw [hεu, Real.mul_rpow hδ0.le hu0.le, hδp]
    have e : (2 : ℝ) ^ (-(1 - ψ * q - η / 2) * n) * 2 ^ (η / 2 * n) = 2 ^ (-(1 - ψ * q - η) * n) := by rw [← Real.rpow_add two_pos]; congr 1; ring
    rw [← e]
    have hz : 0 < (2 : ℝ) ^ (-(1 - ψ * q - η / 2) * n) := Real.rpow_pos_of_pos two_pos _
    have hv : 0 < u ^ (1 - ψ * q - η) := Real.rpow_pos_of_pos hu0 _
    rw [Real.rpow_neg hu0.le, inv_le_iff_one_le_mul₀ hv] at b2
    have hw : 0 < s⁻¹ * Real.exp (ψ * (C * √n + C)) := by positivity
    calc s⁻¹ * Real.exp (ψ * (C * √n + C)) * (2 : ℝ) ^ (-(1 - ψ * q - η / 2) * n)
        = (2 : ℝ) ^ (-(1 - ψ * q - η / 2) * n) * (s⁻¹ * Real.exp (ψ * (C * √n + C)) * 1) := by ring
      _ ≤ (2 : ℝ) ^ (-(1 - ψ * q - η / 2) * n) * (s⁻¹ * Real.exp (ψ * (C * √n + C)) * (K₂ * u ^ (1 - ψ * q - η))) := by gcongr
      _ = (2 : ℝ) ^ (-(1 - ψ * q - η / 2) * n) * (K₂ * s⁻¹ * Real.exp (ψ * (C * √n + C))) * u ^ (1 - ψ * q - η) := by ring
      _ ≤ _ := by gcongr

/-- **The exponent in the plane** for the reference law. -/
theorem plane_exponent {ψ q : ℝ} (hψ : ψ ∈ Ioi (0 : ℝ)) (hq : IsLFPPExponent ⟨ψ, hψ⟩ q) (ϱ : Mollifier 2) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun ε : Scale => Real.log (lowerMed (normLGFLaw 2) (cross ψ ϱ a b ε)).toReal / Real.log ε.1) Assembly.smallScales (𝓝 (1 - ψ * q)) :=
  Exp.tendsto_of_tails fun _ hη => plane_tails hψ hq ϱ ha hab hη

end AlmostSureLFPP.Exq
