import LFPPSmallDisorder.Defs.Profile
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# S1a — Route S1: the exact splitting of `2π|z|`

Packet P-LS-S1a of `planning/PACKETS-LS.md`; nodes `SD:s5.1-scale-identity`, `L2:S1-SPLIT`,
`L2:S1-SF#absorb` (LS-L2 §6 Steps 0–1; SD l. 891–903).

* `S1a_scale_identity`: `∫_0^∞ u^{-1/2}(1 - e^{-r²/(2u)}) du = √(2π) r` (`r ≥ 0`). Proof: write
  `u^{-1/2}(1 - e^{-a/u}) = ∫_0^a u^{-3/2} e^{-s/u} ds`, swap by Tonelli (`lintegral`), substitute
  `u = 1/v` (`integral_comp_rpow_Ioi`) to get `√π s^{-1/2}` (`Real.integral_rpow_mul_exp_neg_mul_Ioi`,
  `Real.Gamma_one_half_eq`), and integrate `s^{-1/2}` over `(0, a]`.
* `P_S1a_two_pi_norm` (headline): `2π|z| = √(2π) ∫_0^∞ u^{-1/2}(1 - e^{-|z|²/(2u)}) du`.
* `S1a_split`: `2π|z| = 2(C_ε(0) - C_ε(z)) + D₁(z) + D₂(z)` with `D₁ = √(2π)∫_{(0,ε²]}`,
  `D₂ = √(2π)∫_{(1,∞)}`; bounds `0 ≤ D₁ ≤ 2√(2π) ε`, `0 ≤ D₂ ≤ √(2π)|z|²`; absorption
  `S1a_absorb`: for `|z| ≤ θ`, `D₂ ≤ (θ/√(2π)) 2π|z|` and `(1 - θ/√(2π)) 2π|z| ≤ 2(C_ε(0) - C_ε(z)) + D₁`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Real
open scoped ENNReal

namespace LFPPSmallDisorder

open HigherDimLFPP (Rd)

/-- Inner integral: `∫_0^∞ u^{-3/2} e^{-s/u} du = √π s^{-1/2}`. -/
theorem S1a_inner_integral {s : ℝ} (hs : 0 < s) :
    ∫ u in Ioi (0 : ℝ), u ^ (-(3 / 2 : ℝ)) * Real.exp (-s / u) = √π * s ^ (-(1 / 2 : ℝ)) := by
  have h := integral_comp_rpow_Ioi (fun u : ℝ => u ^ (-(3 / 2 : ℝ)) * Real.exp (-s / u))
    (p := -1) (by norm_num)
  rw [← h]
  have key := integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (r := s) one_half_pos hs
  rw [setIntegral_congr_fun measurableSet_Ioi
    (g := fun t : ℝ => t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(s * t))) ?_, key,
    Real.Gamma_one_half_eq]
  · rw [Real.rpow_neg hs.le, one_div, Real.inv_rpow hs.le]; ring
  · intro x hx
    have hx : (0 : ℝ) < x := hx
    have e1 : (x ^ (-1 : ℝ)) ^ (-(3 / 2 : ℝ)) = x ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_mul hx.le]; norm_num
    have e2 : -s / x ^ (-1 : ℝ) = -(s * x) := by
      rw [Real.rpow_neg_one, div_inv_eq_mul, neg_mul]
    have e3 : x ^ ((-1 : ℝ) - 1) * x ^ (3 / 2 : ℝ) = x ^ ((1 / 2 : ℝ) - 1) := by
      rw [← Real.rpow_add hx]; norm_num
    simp only [smul_eq_mul, abs_neg, abs_one, one_mul]
    rw [e1, e2, ← mul_assoc, e3]

theorem S1a_inner_integrable {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ => u ^ (-(3 / 2 : ℝ)) * Real.exp (-s / u)) (Ioi 0) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [S1a_inner_integral hs]
  have : 0 < s ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hs _
  have : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  positivity

/-- `u^{-1/2}(1 - e^{-a/u}) = ∫_0^a u^{-3/2} e^{-s/u} ds` for `u > 0`, `a ≥ 0`. -/
theorem S1a_layer {u a : ℝ} (hu : 0 < u) (ha : 0 ≤ a) :
    ∫ s in Ioc 0 a, u ^ (-(3 / 2 : ℝ)) * Real.exp (-s / u) =
      u ^ (-(1 / 2 : ℝ)) * (1 - Real.exp (-a / u)) := by
  rw [← intervalIntegral.integral_of_le ha, intervalIntegral.integral_const_mul]
  have hd : ∀ x ∈ uIcc 0 a, HasDerivAt (fun s : ℝ => -u * Real.exp (-s / u))
      (Real.exp (-x / u)) x := by
    intro x _
    have h1 : HasDerivAt (fun s : ℝ => -s / u) (-1 / u) x := (hasDerivAt_neg x).div_const u
    refine (h1.exp.const_mul (-u)).congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun s : ℝ => Real.exp (-s / u)).intervalIntegrable _ _)]
  have : u ^ (-(1 / 2 : ℝ)) = u ^ (-(3 / 2 : ℝ)) * u := by
    rw [← Real.rpow_add_one hu.ne']; norm_num
  rw [this]
  simp only [neg_zero, zero_div, Real.exp_zero, mul_one]
  ring

theorem S1a_rpow_half_integral {a : ℝ} (ha : 0 ≤ a) :
    ∫ s in Ioc 0 a, s ^ (-(1 / 2 : ℝ)) = 2 * a ^ (1 / 2 : ℝ) := by
  rw [← intervalIntegral.integral_of_le ha, integral_rpow (Or.inl (by norm_num))]
  rw [Real.zero_rpow (by norm_num)]
  norm_num
  ring

theorem S1a_rpow_half_integrableOn (a : ℝ) :
    IntegrableOn (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) (Ioc 0 a) := by
  rcases le_total 0 a with ha | ha
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).1
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  · rw [Ioc_eq_empty (not_lt.2 ha)]; exact integrableOn_empty


/-- The scale integrand `u^{-1/2}(1 - e^{-r²/(2u)})` is nonnegative on `(0, ∞)`. -/
theorem S1a_integrand_nonneg (r : ℝ) {u : ℝ} (hu : 0 < u) :
    0 ≤ u ^ (-(1 / 2 : ℝ)) * (1 - Real.exp (-r ^ 2 / (2 * u))) := by
  have h1 : 0 ≤ u ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hu.le _
  have h2 : Real.exp (-r ^ 2 / (2 * u)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg r)) (by positivity)
  exact mul_nonneg h1 (by linarith)

/-- **SD:s5.1-scale-identity**: `∫_0^∞ u^{-1/2}(1 - e^{-r²/(2u)}) du = √(2π) r` for `r ≥ 0`. -/
theorem S1a_scale_identity {r : ℝ} (hr : 0 ≤ r) :
    ∫ u in Ioi (0 : ℝ), u ^ (-(1 / 2 : ℝ)) * (1 - Real.exp (-r ^ 2 / (2 * u))) =
      Real.sqrt (2 * Real.pi) * r := by
  set a : ℝ := r ^ 2 / 2 with ha_def
  have ha : 0 ≤ a := by positivity
  have hrew : ∀ u : ℝ, -r ^ 2 / (2 * u) = -a / u := by
    intro u; rw [ha_def]; ring
  simp_rw [hrew]
  have hmeas : Measurable fun u : ℝ => u ^ (-(1 / 2 : ℝ)) * (1 - Real.exp (-a / u)) := by
    fun_prop
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => by
      have := S1a_integrand_nonneg r (u := u) hu
      simp only [hrew] at this
      exact this)
    hmeas.aestronglyMeasurable]
  have step1 : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (-(1 / 2 : ℝ)) * (1 - Real.exp (-a / u))) =
      ∫⁻ u in Ioi (0 : ℝ), ∫⁻ s in Ioc 0 a,
        ENNReal.ofReal (u ^ (-(3 / 2 : ℝ)) * Real.exp (-s / u)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu : (0 : ℝ) < u := hu
    rw [← S1a_layer hu ha, ofReal_integral_eq_lintegral_ofReal]
    · exact (by fun_prop : Continuous fun s : ℝ => u ^ (-(3 / 2 : ℝ)) * Real.exp (-s / u))
        |>.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · exact ae_restrict_of_forall_mem measurableSet_Ioc fun s _ =>
        mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le
  have step2 : ∫⁻ u in Ioi (0 : ℝ), ∫⁻ s in Ioc 0 a,
        ENNReal.ofReal (u ^ (-(3 / 2 : ℝ)) * Real.exp (-s / u)) =
      ∫⁻ s in Ioc 0 a, ∫⁻ u in Ioi (0 : ℝ),
        ENNReal.ofReal (u ^ (-(3 / 2 : ℝ)) * Real.exp (-s / u)) := by
    refine lintegral_lintegral_swap ?_
    refine Measurable.aemeasurable ?_
    refine ENNReal.measurable_ofReal.comp ?_
    fun_prop
  have step3 : ∫⁻ s in Ioc 0 a, ∫⁻ u in Ioi (0 : ℝ),
        ENNReal.ofReal (u ^ (-(3 / 2 : ℝ)) * Real.exp (-s / u)) =
      ∫⁻ s in Ioc 0 a, ENNReal.ofReal (√π * s ^ (-(1 / 2 : ℝ))) := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    have hs : 0 < s := hs.1
    rw [← S1a_inner_integral hs, ofReal_integral_eq_lintegral_ofReal (S1a_inner_integrable hs)]
    exact ae_restrict_of_forall_mem measurableSet_Ioi fun u hu =>
      mul_nonneg (Real.rpow_nonneg (le_of_lt hu) _) (Real.exp_pos _).le
  have step4 : ∫⁻ s in Ioc 0 a, ENNReal.ofReal (√π * s ^ (-(1 / 2 : ℝ))) =
      ENNReal.ofReal (√π * (2 * a ^ (1 / 2 : ℝ))) := by
    rw [← S1a_rpow_half_integral ha, ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal ((S1a_rpow_half_integrableOn a).const_mul _)]
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun s hs =>
      mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (le_of_lt hs.1) _)
  rw [step1, step2, step3, step4, ENNReal.toReal_ofReal (by positivity)]
  rw [← Real.sqrt_eq_rpow, ha_def, Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_sq hr,
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2p : 0 < Real.sqrt 2 := by positivity
  field_simp
  nlinarith [h2]


/-- The scale integrand is integrable on `(0, ∞)`. -/
theorem S1a_integrableOn (r : ℝ) :
    IntegrableOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ)) * (1 - Real.exp (-r ^ 2 / (2 * u)))) (Ioi 0) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · refine Integrable.of_integral_ne_zero ?_
    rw [← sq_abs r, S1a_scale_identity (abs_nonneg r)]
    have : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
    exact (mul_pos this (abs_pos.2 hr)).ne'

/-- **S1a** (L2:S1-SPLIT, SD:s5.1-scale-identity, S1-SF#absorb): the exact splitting of `2π|z|`. -/
theorem P_S1a_two_pi_norm (m : ℕ) (z : Rd m) :
    2 * Real.pi * ‖z‖ = Real.sqrt (2 * Real.pi) *
      ∫ u in Set.Ioi (0 : ℝ), u ^ (-(1 / 2 : ℝ)) * (1 - Real.exp (-‖z‖ ^ 2 / (2 * u))) := by
  rw [S1a_scale_identity (norm_nonneg z), ← mul_assoc,
    Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]

/-- The pointwise bound `u^{-1/2}(1 - e^{-r²/(2u)}) ≤ u^{-1/2}`. -/
theorem S1a_integrand_le_rpow (r : ℝ) {u : ℝ} (hu : 0 < u) :
    u ^ (-(1 / 2 : ℝ)) * (1 - Real.exp (-r ^ 2 / (2 * u))) ≤ u ^ (-(1 / 2 : ℝ)) :=
  mul_le_of_le_one_right (Real.rpow_nonneg hu.le _) (by linarith [Real.exp_pos (-r ^ 2 / (2 * u))])

/-- The pointwise bound `u^{-1/2}(1 - e^{-r²/(2u)}) ≤ (r²/2) u^{-3/2}`. -/
theorem S1a_integrand_le_sq (r : ℝ) {u : ℝ} (hu : 0 < u) :
    u ^ (-(1 / 2 : ℝ)) * (1 - Real.exp (-r ^ 2 / (2 * u))) ≤ r ^ 2 / 2 * u ^ (-(3 / 2 : ℝ)) := by
  have h1 : 1 - Real.exp (-r ^ 2 / (2 * u)) ≤ r ^ 2 / (2 * u) := by
    have := Real.add_one_le_exp (-r ^ 2 / (2 * u))
    have e : -r ^ 2 / (2 * u) = -(r ^ 2 / (2 * u)) := by ring
    linarith
  have h2 : u ^ (-(1 / 2 : ℝ)) = u ^ (-(3 / 2 : ℝ)) * u := by
    rw [← Real.rpow_add_one hu.ne']; norm_num
  calc u ^ (-(1 / 2 : ℝ)) * (1 - Real.exp (-r ^ 2 / (2 * u)))
      ≤ u ^ (-(1 / 2 : ℝ)) * (r ^ 2 / (2 * u)) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hu.le _)
    _ = r ^ 2 / 2 * u ^ (-(3 / 2 : ℝ)) := by
        rw [h2]; field_simp

/-- `D₁ ≥ 0`. -/
theorem S1a_D1_nonneg (r ε : ℝ) :
    0 ≤ Real.sqrt (2 * Real.pi) *
      ∫ u in Ioc 0 (ε ^ 2), u ^ (-(1 / 2 : ℝ)) * (1 - Real.exp (-r ^ 2 / (2 * u))) :=
  mul_nonneg (Real.sqrt_nonneg _)
    (setIntegral_nonneg measurableSet_Ioc fun _ hu => S1a_integrand_nonneg r hu.1)

/-- The `D₁` bound: `D₁ = √(2π) ∫_{(0,ε²]} … ≤ 2√(2π) ε`. -/
theorem S1a_D1_le (r : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    Real.sqrt (2 * Real.pi) *
      ∫ u in Ioc 0 (ε ^ 2), u ^ (-(1 / 2 : ℝ)) * (1 - Real.exp (-r ^ 2 / (2 * u))) ≤
        2 * Real.sqrt (2 * Real.pi) * ε := by
  have hle : ∫ u in Ioc 0 (ε ^ 2), u ^ (-(1 / 2 : ℝ)) * (1 - Real.exp (-r ^ 2 / (2 * u))) ≤
      ∫ u in Ioc 0 (ε ^ 2), u ^ (-(1 / 2 : ℝ)) :=
    setIntegral_mono_on ((S1a_integrableOn r).mono_set Ioc_subset_Ioi_self)
      (S1a_rpow_half_integrableOn _) measurableSet_Ioc fun _ hu => S1a_integrand_le_rpow r hu.1
  rw [S1a_rpow_half_integral (sq_nonneg ε), ← Real.sqrt_eq_rpow, Real.sqrt_sq hε] at hle
  have := mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg (2 * Real.pi))
  linarith

/-- `D₂ ≥ 0`. -/
theorem S1a_D2_nonneg (r : ℝ) :
    0 ≤ Real.sqrt (2 * Real.pi) *
      ∫ u in Ioi 1, u ^ (-(1 / 2 : ℝ)) * (1 - Real.exp (-r ^ 2 / (2 * u))) :=
  mul_nonneg (Real.sqrt_nonneg _)
    (setIntegral_nonneg measurableSet_Ioi fun _ hu =>
      S1a_integrand_nonneg r (lt_trans one_pos hu))

/-- The `D₂` bound: `D₂ = √(2π) ∫_{(1,∞)} … ≤ √(2π) r²`. -/
theorem S1a_D2_le (r : ℝ) :
    Real.sqrt (2 * Real.pi) *
      ∫ u in Ioi 1, u ^ (-(1 / 2 : ℝ)) * (1 - Real.exp (-r ^ 2 / (2 * u))) ≤
        Real.sqrt (2 * Real.pi) * r ^ 2 := by
  have hle : ∫ u in Ioi 1, u ^ (-(1 / 2 : ℝ)) * (1 - Real.exp (-r ^ 2 / (2 * u))) ≤
      ∫ u in Ioi 1, r ^ 2 / 2 * u ^ (-(3 / 2 : ℝ)) :=
    setIntegral_mono_on ((S1a_integrableOn r).mono_set (Ioi_subset_Ioi zero_le_one))
      ((integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul _) measurableSet_Ioi
      fun _ hu => S1a_integrand_le_sq r (lt_trans one_pos hu)
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) one_pos, Real.one_rpow] at hle
  have hle' : ∫ u in Ioi 1, u ^ (-(1 / 2 : ℝ)) * (1 - Real.exp (-r ^ 2 / (2 * u))) ≤ r ^ 2 := by
    convert hle using 1; norm_num
  exact mul_le_mul_of_nonneg_left hle' (Real.sqrt_nonneg _)

/-- The band `(ε², 1]` of the scale integral is `2(C_ε(0) - C_ε(z))` (SD (1.20)). -/
theorem S1a_band_eq (m : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (z : Rd m) :
    Real.sqrt (2 * Real.pi) *
      ∫ u in Ioc (ε ^ 2) 1, u ^ (-(1 / 2 : ℝ)) * (1 - Real.exp (-‖z‖ ^ 2 / (2 * u))) =
        2 * (heatLineCov m ε 0 - heatLineCov m ε z) := by
  have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
  have hcont : ∀ s : ℝ, IntervalIntegrable
      (fun u : ℝ => u ^ (-(1 / 2 : ℝ)) * Real.exp (-s / (2 * u))) volume (ε ^ 2) 1 := by
    intro s
    refine ContinuousOn.intervalIntegrable fun u hu => ?_
    have hu0 : 0 < u := lt_of_lt_of_le (lt_min (by positivity) one_pos) hu.1
    refine ContinuousAt.continuousWithinAt ?_
    exact (Real.continuousAt_rpow_const _ _ (Or.inl hu0.ne')).mul
      (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
        (mul_pos two_pos hu0).ne').rexp
  simp only [heatLineCov, Beps, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, neg_zero, zero_div, Real.exp_zero, mul_one]
  rw [← mul_sub, ← intervalIntegral.integral_sub
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num)) (hcont _),
    intervalIntegral.integral_of_le hε2]
  have hs : Real.sqrt (2 * Real.pi) = 2 * Real.sqrt (Real.pi / 2) := by
    rw [show 2 * Real.pi = 2 ^ 2 * (Real.pi / 2) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  rw [hs, mul_assoc]
  congr 2
  refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
  ring

/-- **L2:S1-SPLIT**: `2π|z| = 2(C_ε(0) - C_ε(z)) + D₁(z) + D₂(z)` for `0 < ε ≤ 1`, with
`D₁ = √(2π) ∫_{(0,ε²]} u^{-1/2}(1 - e^{-|z|²/(2u)}) du` and `D₂ = √(2π) ∫_{(1,∞)} (same)`.
The bounds are `S1a_D1_nonneg`, `S1a_D1_le`, `S1a_D2_nonneg`, `S1a_D2_le`. -/
theorem S1a_split (m : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (z : Rd m) :
    2 * Real.pi * ‖z‖ = 2 * (heatLineCov m ε 0 - heatLineCov m ε z) +
      Real.sqrt (2 * Real.pi) *
        (∫ u in Ioc 0 (ε ^ 2), u ^ (-(1 / 2 : ℝ)) * (1 - Real.exp (-‖z‖ ^ 2 / (2 * u)))) +
      Real.sqrt (2 * Real.pi) *
        ∫ u in Ioi 1, u ^ (-(1 / 2 : ℝ)) * (1 - Real.exp (-‖z‖ ^ 2 / (2 * u))) := by
  have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
  have hI := S1a_integrableOn ‖z‖
  rw [P_S1a_two_pi_norm m z, ← S1a_band_eq m hε hε1 z]
  have h1 : (Ioi (0 : ℝ)) = Ioc 0 (ε ^ 2) ∪ (Ioc (ε ^ 2) 1 ∪ Ioi 1) := by
    rw [Ioc_union_Ioi_eq_Ioi hε2, Ioc_union_Ioi_eq_Ioi (sq_nonneg ε)]
  rw [h1, setIntegral_union (Ioc_disjoint_Ioi_same.mono_right
      (by rw [Ioc_union_Ioi_eq_Ioi hε2])) (measurableSet_Ioc.union measurableSet_Ioi)
      (hI.mono_set (by rw [h1]; exact subset_union_left))
      (hI.mono_set (by rw [h1]; exact subset_union_right)),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hI.mono_set (by rw [h1]; exact subset_union_left.trans subset_union_right))
      (hI.mono_set (by rw [h1]; exact subset_union_right.trans subset_union_right))]
  ring

/-- **L2:S1-SF#absorb**: for `|z| ≤ θ`, `D₂(z) ≤ θ' 2π|z|` and
`(1 - θ') 2π|z| ≤ 2(C_ε(0) - C_ε(z)) + D₁(z)`, where `θ' = θ/√(2π)` and `0 < ε ≤ 1`. -/
theorem S1a_absorb (m : ℕ) {ε θ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (z : Rd m) (hz : ‖z‖ ≤ θ) :
    Real.sqrt (2 * Real.pi) *
        (∫ u in Ioi 1, u ^ (-(1 / 2 : ℝ)) * (1 - Real.exp (-‖z‖ ^ 2 / (2 * u)))) ≤
          θ / Real.sqrt (2 * Real.pi) * (2 * Real.pi * ‖z‖) ∧
      (1 - θ / Real.sqrt (2 * Real.pi)) * (2 * Real.pi * ‖z‖) ≤
        2 * (heatLineCov m ε 0 - heatLineCov m ε z) +
          Real.sqrt (2 * Real.pi) *
            ∫ u in Ioc 0 (ε ^ 2), u ^ (-(1 / 2 : ℝ)) * (1 - Real.exp (-‖z‖ ^ 2 / (2 * u))) := by
  have hsp : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hss : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
    Real.mul_self_sqrt (by positivity)
  have hθ' : θ / Real.sqrt (2 * Real.pi) * (2 * Real.pi * ‖z‖) =
      Real.sqrt (2 * Real.pi) * (θ * ‖z‖) := by
    have e : 2 * Real.pi * ‖z‖ = Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi) * ‖z‖) := by
      rw [← mul_assoc, hss]
    rw [e]; field_simp
  have hD2 : Real.sqrt (2 * Real.pi) *
        (∫ u in Ioi 1, u ^ (-(1 / 2 : ℝ)) * (1 - Real.exp (-‖z‖ ^ 2 / (2 * u)))) ≤
          θ / Real.sqrt (2 * Real.pi) * (2 * Real.pi * ‖z‖) := by
    rw [hθ']
    refine (S1a_D2_le ‖z‖).trans (mul_le_mul_of_nonneg_left ?_ hsp.le)
    rw [sq]; exact mul_le_mul_of_nonneg_right hz (norm_nonneg z)
  refine ⟨hD2, ?_⟩
  have := S1a_split m hε hε1 z
  linarith

end LFPPSmallDisorder
