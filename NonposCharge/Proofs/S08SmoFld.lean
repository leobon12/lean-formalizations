import NonposCharge.Proofs.S08SmoEst
import NonposCharge.Proofs.S08SmoFun
import NonposCharge.Proofs.S13ResVers

/-!
# The kernel vectors of `Ψ_t * h - ψ_t * h` (for Lemma 13.5, `lem:smoothing`)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric PositiveQMetric.S01 HigherDimLQGMetric
open scoped NNReal

namespace NonposCharge.Proofs.S08Smo

open S13Res

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} (Ψ : ResidKernel K) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The test function `z ↦ ψ_t(x-z)`. -/
def cutAt (θ : Test d) (t : ℝ) (x : Space d) : Test d := transTest (reflTest (Ψ.cut θ t)) x

omit [NeZero d] in
theorem cutAt_apply (θ : Test d) (t : ℝ) (x z : Space d) : cutAt Ψ θ t x z = Ψ.cut θ t (x - z) := transTest_reflTest _ _ _

/-- The kernel vector of `((Ψ_t - ψ_t) * h)(x)`, without the normalization of `h`. -/
def rvec (θ : Test d) (t : ℝ≥0) (x : Space d) : WhiteNoiseIndex d := cvec K (nice_dil Ψ t.2) x - prePinnedVector K (cutAt Ψ θ t x)

omit [NeZero d] in
theorem cutAt_add_rem (θ : Test d) (t : ℝ) (x z : Space d) : Ψ.dil t (x - z) - cutAt Ψ θ t x z = rem Ψ θ t (x - z) := by
  rw [cutAt_apply, ← cut_add_rem Ψ θ t (x - z)]; ring

theorem coeFn_rvec (θ : Test d) (t : ℝ≥0) (x : Space d) : (rvec Ψ θ t x : ℝ × Space d → ℝ) =ᵐ[volume] tfun K fun z => rem Ψ θ t (x - z) := by
  filter_upwards [Lp.coeFn_sub (cvec K (nice_dil Ψ t.2) x) (prePinnedVector K (cutAt Ψ θ t x)), coeFn_cvec K (nice_dil Ψ t.2) x,
    coeFn_prePinnedVector K (cutAt Ψ θ t x)] with p h1 h2 h3
  rw [rvec, h1, Pi.sub_apply, h2, h3, ← tfun_sub K ((nice_dil Ψ t.2).integrable_refl x) (integrable_testOn (cutAt Ψ θ t x))]
  congr 1
  funext z
  exact cutAt_add_rem Ψ θ t x z

variable {θ : Test d} (hθ : IsCutoff θ)
include hθ

theorem exists_rvec_lip {ρ : ℝ} (hρ : 0 ≤ ρ) : ∃ Λ : ℝ, 0 < Λ ∧ ∀ (t : ℝ≥0) (x y : Space d), ‖x‖ ≤ ρ → ‖y‖ ≤ ρ →
    ‖rvec Ψ θ t x - rvec Ψ θ t y‖ ≤ Λ * ((2 : ℝ) ^ (t : ℝ)) ^ (d + 1) * ‖x - y‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_rem_fderiv Ψ hθ
  obtain ⟨A, hA0, hA⟩ := exists_rem_adm Ψ hθ
  set c := (1 + 2 * ρ) ^ ((d : ℝ) + 1 / 2) * C * (1 + ρ) ^ ((d : ℝ) + 1 / 2) with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨c * ‖(memLp_env K).toLp _‖ + 1, by positivity, fun t x y hx hy => ?_⟩
  have hq : 0 ≤ ((2 : ℝ) ^ (t : ℝ)) ^ (d + 1) := by positivity
  obtain ⟨hdiff, hder⟩ := hC t t.2
  have hi : ∀ x, Integrable fun z => rem Ψ θ t (x - z) := fun x =>
    (Adm.refl (by positivity) ⟨continuous_rem Ψ θ t, hA t t.2⟩ x).integrable
  have h1 : ‖rvec Ψ θ t x - rvec Ψ θ t y‖ ≤ c * ((2 : ℝ) ^ (t : ℝ)) ^ (d + 1) * ‖x - y‖ * ‖(memLp_env K).toLp _‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [Lp.coeFn_sub (rvec Ψ θ t x) (rvec Ψ θ t y), coeFn_rvec Ψ θ t x, coeFn_rvec Ψ θ t y, (memLp_env K).coeFn_toLp] with p h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, h4, ← tfun_sub K (hi x) (hi y), Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (env_nonneg K p)]
    refine abs_tfun_le K ⟨?_, fun z => ?_⟩ p
    · exact ((continuous_rem Ψ θ t).comp (continuous_const.sub continuous_id)).sub ((continuous_rem Ψ θ t).comp (continuous_const.sub continuous_id))
    · have h6 := Nice.lip_aux (R := 2 * ρ) hdiff (by positivity) hder (y - z) (x - y) ((norm_sub_le _ _).trans (by linarith))
      rw [show y - z + (x - y) = x - z by abel, Real.norm_eq_abs] at h6
      refine h6.trans ?_
      calc _ = (1 + 2 * ρ) ^ ((d : ℝ) + 1 / 2) * C * ((2 : ℝ) ^ (t : ℝ)) ^ (d + 1) * ‖x - y‖ * wt (y - z) := by ring
        _ ≤ (1 + 2 * ρ) ^ ((d : ℝ) + 1 / 2) * C * ((2 : ℝ) ^ (t : ℝ)) ^ (d + 1) * ‖x - y‖ * ((1 + ρ) ^ ((d : ℝ) + 1 / 2) * wt z) :=
            mul_le_mul_of_nonneg_left (wt_sub_le y z hy) (by positivity)
        _ = _ := by rw [hc]; ring
  refine h1.trans ?_
  have h7 : 0 ≤ ((2 : ℝ) ^ (t : ℝ)) ^ (d + 1) * ‖x - y‖ := by positivity
  nlinarith

theorem exists_rvec_norm {ρ : ℝ} (hρ : 0 ≤ ρ) : ∃ D : ℝ, 0 < D ∧ ∀ (t : ℝ≥0), 0 < t → ∀ x : Space d, ‖x‖ ≤ ρ →
    ‖rvec Ψ θ t x‖ ^ 2 ≤ D * ((1 + t) * (2 : ℝ) ^ (-(1 / 4 * (t : ℝ)))) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_le K
  obtain ⟨A, hA0, hA⟩ := exists_rem_adm Ψ hθ
  obtain ⟨B, hB0, hB⟩ := exists_rem_integral Ψ hθ
  set a := A * (1 + ρ) ^ ((d : ℝ) + 1 / 2) with ha
  set b := (1 + ρ) ^ (1 / 4 : ℝ) * (B * (2 : ℝ) ^ (1 / 4 : ℝ)) with hb
  refine ⟨C * (b ^ 2 * (2 * d + 3) + a ^ 2) + 1, by positivity, fun t ht x hx => ?_⟩
  have ht' : (0 : ℝ) < t := NNReal.coe_pos.2 ht
  set q := (2 : ℝ) ^ (t : ℝ) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : 1 < q := Real.one_lt_rpow one_lt_two ht'
  set e := (2 : ℝ) ^ (-(1 / 4 * (t : ℝ))) with he
  have he0 : 0 < e := by positivity
  obtain ⟨hi, hN⟩ := hB t t.2
  obtain ⟨hi', hN'⟩ := integral_shift_le (continuous_rem Ψ θ t) hi hN hx
  have hadm : Adm (fun z => rem Ψ θ t (x - z)) (a * q ^ (d + 1)) := by
    have h := Adm.refl (by positivity) ⟨continuous_rem Ψ θ t, hA t t.2⟩ x
    refine ⟨h.cont, fun z => (h.bound z).trans (mul_le_mul_of_nonneg_right ?_ (wt_pos z).le)⟩
    have h2 : (1 + ‖x‖) ^ ((d : ℝ) + 1 / 2) ≤ (1 + ρ) ^ ((d : ℝ) + 1 / 2) := Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    calc A * q ^ (d + 1) * (1 + ‖x‖) ^ ((d : ℝ) + 1 / 2) ≤ A * q ^ (d + 1) * (1 + ρ) ^ ((d : ℝ) + 1 / 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by rw [ha]; ring
  have hδ1 : (q ^ (2 * d + 3))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq1 (by omega))
  have h := hC (q ^ (2 * d + 3))⁻¹ (by positivity) hδ1 _ _ _ (by positivity) hadm hi' hN' _ (coeFn_rvec Ψ θ t x)
  have h3 : ((1 + ρ) ^ (1 / 4 : ℝ) * (B * ((2 : ℝ) ^ ((t : ℝ) / 2) / 2) ^ (-(1 / 4) : ℝ))) ^ 2 = b ^ 2 * e := by
    have h4 : ((2 : ℝ) ^ ((t : ℝ) / 2) / 2) ^ (-(1 / 4) : ℝ) = (2 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(1 / 8 * (t : ℝ))) := by
      rw [show (2 : ℝ) ^ ((t : ℝ) / 2) / 2 = (2 : ℝ) ^ ((t : ℝ) / 2 - 1) by rw [Real.rpow_sub two_pos, Real.rpow_one], ← Real.rpow_mul (by norm_num),
        ← Real.rpow_add two_pos]
      congr 1; ring
    have h5 : e = ((2 : ℝ) ^ (-(1 / 8 * (t : ℝ)))) ^ 2 := by
      rw [he, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
    rw [h4, h5, hb]; ring
  have h6 : 1 + Real.log (1 / (q ^ (2 * d + 3))⁻¹) ≤ (2 * d + 3) * (1 + t) := by
    rw [one_div, inv_inv, Real.log_pow, hq, Real.log_rpow two_pos]
    have h7 : (t : ℝ) * Real.log 2 ≤ t := mul_le_of_le_one_right ht'.le (Real.log_two_lt_d9.le.trans (by norm_num))
    push_cast
    have h8 := mul_le_mul_of_nonneg_left h7 (by positivity : (0 : ℝ) ≤ 2 * d + 3)
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have h9 : (a * q ^ (d + 1)) ^ 2 * (q ^ (2 * d + 3))⁻¹ ≤ a ^ 2 * e := by
    have h10 : (a * q ^ (d + 1)) ^ 2 * (q ^ (2 * d + 3))⁻¹ = a ^ 2 * q⁻¹ := by field_simp; ring
    have h11 : q⁻¹ ≤ e := by
      rw [hq, he, ← Real.rpow_neg (by norm_num)]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    rw [h10]; exact mul_le_mul_of_nonneg_left h11 (sq_nonneg _)
  rw [h3] at h
  refine h.trans ?_
  have h12 : b ^ 2 * e * (1 + Real.log (1 / (q ^ (2 * d + 3))⁻¹)) ≤ b ^ 2 * e * ((2 * d + 3) * (1 + t)) := mul_le_mul_of_nonneg_left h6 (by positivity)
  have h13 : a ^ 2 * e ≤ a ^ 2 * e * (1 + t) := le_mul_of_one_le_right (by positivity) (by linarith)
  have h14 := mul_le_mul_of_nonneg_left (add_le_add h12 (h9.trans h13)) hC0
  refine h14.trans ?_
  have h15 : 0 ≤ (1 + (t : ℝ)) * e := by positivity
  nlinarith

omit [NeZero d] in
/-- `|∫ (Ψ_t - ψ_t)|` is small. -/
theorem exists_integral_rem_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0, |∫ z, rem Ψ θ t z| ≤ C * (2 : ℝ) ^ (-(1 / 8 * (t : ℝ))) := by
  obtain ⟨B, hB0, hB⟩ := exists_rem_integral Ψ hθ
  refine ⟨B * (2 : ℝ) ^ (1 / 4 : ℝ), by positivity, fun t => ?_⟩
  obtain ⟨hi, hN⟩ := hB t t.2
  have h4 : ((2 : ℝ) ^ ((t : ℝ) / 2) / 2) ^ (-(1 / 4) : ℝ) = (2 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(1 / 8 * (t : ℝ))) := by
    rw [show (2 : ℝ) ^ ((t : ℝ) / 2) / 2 = (2 : ℝ) ^ ((t : ℝ) / 2 - 1) by rw [Real.rpow_sub two_pos, Real.rpow_one], ← Real.rpow_mul (by norm_num),
      ← Real.rpow_add two_pos]
    congr 1; ring
  rw [mul_assoc, ← h4]
  refine le_trans ?_ hN
  have h5 : ∀ z, ‖rem Ψ θ t z‖ ≤ |rem Ψ θ t z| * (1 + ‖z‖) ^ (1 / 4 : ℝ) := fun z =>
    le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_rpow (by linarith [norm_nonneg z]) (by norm_num))
  exact norm_integral_le_of_norm_le hi (Eventually.of_forall h5)

end NonposCharge.Proofs.S08Smo
