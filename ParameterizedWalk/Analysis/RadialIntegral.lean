import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import ParameterizedWalk.Analysis.FundamentalSolution

/-!
# Integrals of radial functions on `ℝ^d`

`∫_{‖x‖ ∈ S} f(‖x‖) dx = σ_d ∫_{(0,∞) ∩ S} r^{d-1} f(r) dr` (`setIntegral_norm_preimage`), from Mathlib's
`integral_fun_norm_addHaar` (polar coordinates for radial functions), with `σ_d = unitSphereArea d`.
Applications used by the appendix (Paper §9):
* `integral_regularizedLaplacian`: the mollifier `ψ_ε = -ΔΓ^ε` has total mass one;
* `integrableOn_ball_fundamentalSolution`: `Γ` is locally integrable;
* `integral_ball_norm_fundamentalGradient`: `∫_{B_r} |∇Γ| = r`;
* `integral_annulus_inv_norm_pow`: `∫_{a ≤ ‖x‖ < b} ‖x‖^{-d} = σ_d log(b/a)`.
-/

open MeasureTheory Metric Filter Set Function
open scoped Topology

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

theorem nontrivial_euc (hd : 1 ≤ d) : Nontrivial (Euc d) := by
  refine ⟨⟨EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ), 0, fun h => ?_⟩⟩
  have := congrArg (fun v : Euc d => v ⟨0, hd⟩) h
  simp at this

theorem finrank_euc : Module.finrank ℝ (Euc d) = d := finrank_euclideanSpace_fin

/-- Polar coordinates for radial functions: `∫ f(‖x‖) dx = σ_d ∫_0^∞ r^{d-1} f(r) dr`. -/
theorem integral_norm_comp (hd : 1 ≤ d) (f : ℝ → ℝ) :
    ∫ x : Euc d, f ‖x‖ = unitSphereArea d * ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * f r := by
  have := nontrivial_euc hd
  rw [integral_fun_norm_addHaar volume f, finrank_euc, unitSphereArea, nsmul_eq_mul, smul_eq_mul,
    mul_assoc]
  simp only [smul_eq_mul]

theorem integrable_norm_comp_iff (hd : 1 ≤ d) {f : ℝ → ℝ} :
    Integrable (fun x : Euc d => f ‖x‖) ↔ IntegrableOn (fun r => r ^ (d - 1) * f r) (Ioi 0) := by
  have := nontrivial_euc hd
  rw [integrable_fun_norm_addHaar volume, finrank_euc]
  simp only [smul_eq_mul]

theorem indicator_norm_preimage (S : Set ℝ) (f : ℝ → ℝ) :
    ((fun x : Euc d => ‖x‖) ⁻¹' S).indicator (fun x => f ‖x‖) = fun x => S.indicator f ‖x‖ := by
  funext x
  by_cases hx : ‖x‖ ∈ S <;> simp [indicator, hx]

/-- Polar coordinates on a radial set: `∫_{‖x‖ ∈ S} f(‖x‖) dx = σ_d ∫_{(0,∞) ∩ S} r^{d-1} f(r) dr`. -/
theorem setIntegral_norm_preimage (hd : 1 ≤ d) {S : Set ℝ} (hS : MeasurableSet S) (f : ℝ → ℝ) :
    ∫ x in (fun x : Euc d => ‖x‖) ⁻¹' S, f ‖x‖ =
      unitSphereArea d * ∫ r in Ioi (0 : ℝ) ∩ S, r ^ (d - 1) * f r := by
  rw [← integral_indicator (measurable_norm hS), indicator_norm_preimage, integral_norm_comp hd,
    ← integral_indicator measurableSet_Ioi, ← integral_indicator (measurableSet_Ioi.inter hS)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  by_cases h0 : r ∈ Ioi (0 : ℝ) <;> by_cases h1 : r ∈ S <;> simp [indicator, h0, h1]

theorem integrableOn_norm_preimage_iff (hd : 1 ≤ d) {S : Set ℝ} (hS : MeasurableSet S)
    {f : ℝ → ℝ} :
    IntegrableOn (fun x : Euc d => f ‖x‖) ((fun x : Euc d => ‖x‖) ⁻¹' S) ↔
      IntegrableOn (fun r => r ^ (d - 1) * f r) (Ioi 0 ∩ S) := by
  rw [← integrable_indicator_iff (measurable_norm hS), indicator_norm_preimage,
    integrable_norm_comp_iff hd]
  have : (fun r => r ^ (d - 1) * S.indicator f r) = S.indicator (fun r => r ^ (d - 1) * f r) := by
    funext r; by_cases h : r ∈ S <;> simp [indicator, h]
  rw [this, IntegrableOn, integrable_indicator_iff hS, IntegrableOn, Measure.restrict_restrict hS,
    inter_comm]
  rfl

theorem ball_zero_eq_preimage (R : ℝ) :
    ball (0 : Euc d) R = (fun x : Euc d => ‖x‖) ⁻¹' Iio R := by
  ext x; simp

/-! ### Measurability -/

theorem measurable_newtonProfile : Measurable (newtonProfile d) := by
  unfold newtonProfile
  split_ifs
  · exact (Real.measurable_log.neg).div_const _
  · exact (measurable_id.pow_const _).div_const _

theorem measurable_fundamentalSolution : Measurable (fundamentalSolution d) :=
  measurable_newtonProfile.comp (continuous_norm.measurable.pow_const 2)

theorem measurable_regularizedFundamental (ε : ℝ) : Measurable (regularizedFundamental d ε) :=
  measurable_newtonProfile.comp ((continuous_norm.measurable.pow_const 2).add_const _)

theorem measurable_fundamentalGradient : Measurable (fundamentalGradient d) := by
  unfold fundamentalGradient
  fun_prop

/-! ### The mollifier `ψ_ε = -ΔΓ^ε` has mass one -/

/-- The antiderivative `G(r) = r^d (r² + ε²)^{-d/2}` of `d ε² r^{d-1} (r² + ε²)^{-d/2-1}`. -/
theorem hasDerivAt_massProfile (hd : 1 ≤ d) {ε : ℝ} (hε : ε ≠ 0) (r : ℝ) :
    HasDerivAt (fun r : ℝ => r ^ d * (r ^ 2 + ε ^ 2) ^ (-(d : ℝ) / 2))
      ((d : ℝ) * ε ^ 2 * r ^ (d - 1) * (r ^ 2 + ε ^ 2) ^ (-(d : ℝ) / 2 - 1)) r := by
  have hq : 0 < r ^ 2 + ε ^ 2 := by positivity
  have h1 := hasDerivAt_pow d r
  have h2 : HasDerivAt (fun r : ℝ => r ^ 2 + ε ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).add_const (ε ^ 2)
  have h3 := (Real.hasDerivAt_rpow_const (p := -(d : ℝ) / 2) (Or.inl hq.ne')).comp r h2
  refine (h1.mul h3).congr_deriv ?_
  have key : (r ^ 2 + ε ^ 2) ^ (-(d : ℝ) / 2) =
      (r ^ 2 + ε ^ 2) ^ (-(d : ℝ) / 2 - 1) * (r ^ 2 + ε ^ 2) := by
    rw [← Real.rpow_add_one hq.ne']
    ring_nf
  have hr : r ^ d = r ^ (d - 1) * r := by
    rw [← pow_succ]
    congr 1
    omega
  simp only [Function.comp_def]
  rw [key, hr]
  ring

theorem tendsto_massProfile {ε : ℝ} (hε : ε ≠ 0) :
    Tendsto (fun r : ℝ => r ^ d * (r ^ 2 + ε ^ 2) ^ (-(d : ℝ) / 2)) atTop (𝓝 1) := by
  have hlim : Tendsto (fun r : ℝ => (r ^ 2 / (r ^ 2 + ε ^ 2)) ^ ((d : ℝ) / 2)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun r : ℝ => r ^ 2 / (r ^ 2 + ε ^ 2)) atTop (𝓝 1) := by
      have h2 : Tendsto (fun r : ℝ => ε ^ 2 / (r ^ 2 + ε ^ 2)) atTop (𝓝 0) := by
        refine Tendsto.div_atTop tendsto_const_nhds ?_
        exact tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero)
      have h3 : ∀ᶠ r : ℝ in atTop, r ^ 2 / (r ^ 2 + ε ^ 2) = 1 - ε ^ 2 / (r ^ 2 + ε ^ 2) := by
        refine Eventually.of_forall fun r => ?_
        have : 0 < r ^ 2 + ε ^ 2 := by positivity
        field_simp
        ring
      rw [tendsto_congr' h3]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h2
    simpa using h1.rpow_const (Or.inl one_ne_zero)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hq : 0 < r ^ 2 + ε ^ 2 := by positivity
  rw [Real.div_rpow (by positivity) hq.le, show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring,
    Real.rpow_neg hq.le, div_eq_mul_inv]
  congr 1
  rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le, ← Real.rpow_natCast]
  congr 1
  ring

theorem regularizedLaplacian_eq_comp_norm (ε : ℝ) (x : Euc d) :
    regularizedLaplacian d ε x =
      (fun r : ℝ => (d : ℝ) * ε ^ 2 / unitSphereArea d * (r ^ 2 + ε ^ 2) ^ (-(d : ℝ) / 2 - 1)) ‖x‖ :=
  rfl

/-- The mollifier `ψ_ε = -ΔΓ^ε` has total mass one (for every `ε ≠ 0`). -/
theorem integral_regularizedLaplacian (hd : 1 ≤ d) {ε : ℝ} (hε : ε ≠ 0) :
    ∫ x : Euc d, regularizedLaplacian d ε x = 1 := by
  have hσ := unitSphereArea_pos hd
  have hcomp : (∫ x : Euc d, regularizedLaplacian d ε x) = ∫ x : Euc d,
      (fun r : ℝ => (d : ℝ) * ε ^ 2 / unitSphereArea d * (r ^ 2 + ε ^ 2) ^ (-(d : ℝ) / 2 - 1)) ‖x‖ :=
    rfl
  rw [hcomp]
  refine (integral_norm_comp hd (fun r : ℝ => (d : ℝ) * ε ^ 2 / unitSphereArea d *
    (r ^ 2 + ε ^ 2) ^ (-(d : ℝ) / 2 - 1))).trans ?_
  have hI := integral_Ioi_of_hasDerivAt_of_nonneg (a := 0) (l := 1)
    (g := fun r : ℝ => r ^ d * (r ^ 2 + ε ^ 2) ^ (-(d : ℝ) / 2))
    (g' := fun r : ℝ => (d : ℝ) * ε ^ 2 * r ^ (d - 1) * (r ^ 2 + ε ^ 2) ^ (-(d : ℝ) / 2 - 1))
    ((hasDerivAt_massProfile hd hε 0).continuousAt.continuousWithinAt)
    (fun r _ => hasDerivAt_massProfile hd hε r)
    (fun r hr => by
      have : 0 < r ^ 2 + ε ^ 2 := by positivity
      have := Real.rpow_pos_of_pos this (-(d : ℝ) / 2 - 1)
      have : 0 < r := hr
      positivity)
    (tendsto_massProfile hε)
  have h0 : (0 : ℝ) ^ d * ((0 : ℝ) ^ 2 + ε ^ 2) ^ (-(d : ℝ) / 2) = 0 := by
    rw [zero_pow (by omega), zero_mul]
  rw [h0, sub_zero] at hI
  have heq : (fun r : ℝ => r ^ (d - 1) * ((d : ℝ) * ε ^ 2 / unitSphereArea d *
      (r ^ 2 + ε ^ 2) ^ (-(d : ℝ) / 2 - 1))) = fun r : ℝ => (unitSphereArea d)⁻¹ *
      ((d : ℝ) * ε ^ 2 * r ^ (d - 1) * (r ^ 2 + ε ^ 2) ^ (-(d : ℝ) / 2 - 1)) := by
    funext r
    field_simp
  rw [heq, integral_const_mul, hI]
  field_simp

theorem regularizedLaplacian_smul (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) (u : Euc d) :
    regularizedLaplacian d ε (ε • u) = (ε ^ d)⁻¹ * regularizedLaplacian d 1 u := by
  unfold regularizedLaplacian
  have hq : 0 < ‖u‖ ^ 2 + 1 := by positivity
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε, mul_pow,
    show ε ^ 2 * ‖u‖ ^ 2 + ε ^ 2 = ε ^ 2 * (‖u‖ ^ 2 + 1) by ring,
    Real.mul_rpow (by positivity) hq.le, one_pow]
  have hε2 : (ε ^ 2) ^ (-(d : ℝ) / 2 - 1) = (ε ^ d)⁻¹ * (ε ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le, ← Real.rpow_natCast ε d,
      ← Real.rpow_neg hε.le, ← Real.rpow_neg hε.le, ← Real.rpow_add hε]
    congr 1
    push_cast
    ring
  rw [hε2]
  have : ε ≠ 0 := hε.ne'
  field_simp

/-! ### Local integrability of `Γ` and `∇Γ` -/

theorem newtonProfile_sq_of_ne_two (hd : 2 ≤ d) (h2 : d ≠ 2) {r : ℝ} (hr : 0 < r) :
    r ^ (d - 1) * newtonProfile d (r ^ 2) = r / (((d : ℝ) - 2) * unitSphereArea d) := by
  rw [newtonProfile_of_ne_two h2]
  simp only
  have h1 : (r ^ 2) ^ ((2 - (d : ℝ)) / 2) = r ^ ((2 : ℝ) - d) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
    congr 1; push_cast; ring
  have h2' : r ^ (d - 1) * r ^ ((2 : ℝ) - d) = r := by
    rw [← Real.rpow_natCast r (d - 1), ← Real.rpow_add hr, Nat.cast_sub (by omega)]
    push_cast
    rw [show (d : ℝ) - 1 + (2 - d) = 1 by ring, Real.rpow_one]
  rw [h1, mul_div_assoc', h2']

theorem newtonProfile_sq_two (r : ℝ) :
    r ^ (2 - 1) * newtonProfile 2 (r ^ 2) = -(r * Real.log r) / unitSphereArea 2 := by
  rw [newtonProfile_two]
  simp only
  rw [Real.log_pow]
  have := unitSphereArea_pos (d := 2) (by norm_num)
  field_simp
  push_cast
  ring

theorem abs_mul_log_le {r R : ℝ} (hr : 0 < r) (hrR : r < R) : |r * Real.log r| ≤ 1 + R ^ 2 := by
  rcases le_or_gt r 1 with h1 | h1
  · have := Real.abs_log_mul_self_lt r hr h1
    rw [mul_comm]
    nlinarith [sq_nonneg R]
  · have hl : 0 ≤ Real.log r := Real.log_nonneg h1.le
    have hl2 : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos hr
    rw [abs_of_nonneg (mul_nonneg hr.le hl)]
    nlinarith

theorem exists_bound_radial_fundamental (hd : 2 ≤ d) (R : ℝ) :
    ∃ C, ∀ r ∈ Ioo (0 : ℝ) R, |r ^ (d - 1) * newtonProfile d (r ^ 2)| ≤ C := by
  have hσ := unitSphereArea_pos (d := d) (by omega)
  by_cases h2 : d = 2
  · subst h2
    refine ⟨(1 + R ^ 2) / unitSphereArea 2, fun r hr => ?_⟩
    rw [newtonProfile_sq_two r, abs_div, abs_neg, abs_of_pos hσ]
    exact div_le_div_of_nonneg_right (abs_mul_log_le hr.1 hr.2) hσ.le
  · have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast (show 3 ≤ d by omega)
    refine ⟨R / (((d : ℝ) - 2) * unitSphereArea d), fun r hr => ?_⟩
    rw [newtonProfile_sq_of_ne_two hd h2 hr.1, abs_of_pos (by
      have : (0 : ℝ) < (d : ℝ) - 2 := by linarith
      exact div_pos hr.1 (by positivity))]
    have : (0 : ℝ) < ((d : ℝ) - 2) * unitSphereArea d := mul_pos (by linarith) hσ
    exact div_le_div_of_nonneg_right hr.2.le this.le

/-- `Γ` is integrable on every ball centred at the origin. -/
theorem integrableOn_ball_fundamentalSolution (hd : 2 ≤ d) (R : ℝ) :
    IntegrableOn (fundamentalSolution d) (ball (0 : Euc d) R) := by
  rw [ball_zero_eq_preimage]
  refine (integrableOn_norm_preimage_iff (d := d) (S := Iio R) (by omega) measurableSet_Iio
    (f := fun r => newtonProfile d (r ^ 2))).2 ?_
  obtain ⟨C, hC⟩ := exists_bound_radial_fundamental hd R
  refine Measure.integrableOn_of_bounded (M := C) ?_ ?_ ?_
  · rw [Ioi_inter_Iio]
    exact measure_Ioo_lt_top.ne
  · exact ((measurable_id.pow_const _).mul (measurable_newtonProfile.comp
      (measurable_id.pow_const 2))).aestronglyMeasurable
  · rw [Ioi_inter_Iio]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_eq_abs]
    exact hC r hr

theorem locallyIntegrable_fundamentalSolution (hd : 2 ≤ d) :
    LocallyIntegrable (fundamentalSolution d) := by
  intro x
  refine ⟨ball 0 (‖x‖ + 1), isOpen_ball.mem_nhds ?_, integrableOn_ball_fundamentalSolution hd _⟩
  rw [mem_ball, dist_zero_right]
  linarith

/-- Translating an integrable-on-a-ball function. -/
theorem integrableOn_ball_comp_sub {k : Euc d → ℝ} {R : ℝ}
    (hk : IntegrableOn k (ball (0 : Euc d) R)) (x : Euc d) :
    IntegrableOn (fun y => k (y - x)) (ball x R) := by
  rw [← integrable_indicator_iff measurableSet_ball] at hk ⊢
  have := hk.comp_sub_right x
  refine this.congr (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ ball x R
  · have : y - x ∈ ball (0 : Euc d) R := by simpa [mem_ball, dist_eq_norm] using hy
    simp [indicator, hy, this]
  · have : y - x ∉ ball (0 : Euc d) R := by simpa [mem_ball, dist_eq_norm] using hy
    simp [indicator, hy, this]

theorem norm_fundamentalGradient_eq_comp (hd : 1 ≤ d) (x : Euc d) :
    ‖fundamentalGradient d x‖ = (fun r : ℝ => r / (r ^ d * unitSphereArea d)) ‖x‖ :=
  norm_fundamentalGradient hd x

/-- `∫_{B_R(0)} |∇Γ| = R`. -/
theorem integral_ball_norm_fundamentalGradient (hd : 1 ≤ d) {R : ℝ} (hR : 0 ≤ R) :
    ∫ x in ball (0 : Euc d) R, ‖fundamentalGradient d x‖ = R := by
  have hσ := unitSphereArea_pos hd
  simp_rw [norm_fundamentalGradient_eq_comp hd]
  rw [ball_zero_eq_preimage]
  refine (setIntegral_norm_preimage hd measurableSet_Iio
    (fun r : ℝ => r / (r ^ d * unitSphereArea d))).trans ?_
  rw [Ioi_inter_Iio]
  have heq : EqOn (fun r : ℝ => r ^ (d - 1) * (r / (r ^ d * unitSphereArea d)))
      (fun _ => (unitSphereArea d)⁻¹) (Ioo 0 R) := by
    intro r hr
    have hr0 : 0 < r := hr.1
    have : r ^ d = r ^ (d - 1) * r := by rw [← pow_succ]; congr 1; omega
    simp only
    rw [this]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioo heq, setIntegral_const, Real.volume_real_Ioo_of_le hR,
    sub_zero, smul_eq_mul]
  field_simp

theorem integrableOn_ball_norm_fundamentalGradient (hd : 1 ≤ d) (R : ℝ) :
    IntegrableOn (fun x => ‖fundamentalGradient d x‖) (ball (0 : Euc d) R) := by
  have hσ := unitSphereArea_pos hd
  simp_rw [norm_fundamentalGradient_eq_comp hd]
  rw [ball_zero_eq_preimage]
  refine (integrableOn_norm_preimage_iff (d := d) (S := Iio R) hd measurableSet_Iio
    (f := fun r : ℝ => r / (r ^ d * unitSphereArea d))).2 ?_
  rw [Ioi_inter_Iio]
  refine Measure.integrableOn_of_bounded (M := (unitSphereArea d)⁻¹) measure_Ioo_lt_top.ne ?_ ?_
  · exact ((measurable_id.pow_const _).mul (measurable_id.div
      ((measurable_id.pow_const _).mul_const _))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hr0 : 0 < r := hr.1
    have : r ^ d = r ^ (d - 1) * r := by rw [← pow_succ]; congr 1; omega
    rw [this, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    apply le_of_eq
    field_simp

theorem integrableOn_ball_fundamentalGradient (hd : 1 ≤ d) (R : ℝ) :
    IntegrableOn (fundamentalGradient d) (ball (0 : Euc d) R) := by
  refine Integrable.mono' (integrableOn_ball_norm_fundamentalGradient hd R)
    measurable_fundamentalGradient.aestronglyMeasurable (Eventually.of_forall fun x => le_rfl)

/-- `∫_{a ≤ ‖x‖ < b} ‖x‖^{-d} = σ_d log(b/a)`. -/
theorem integral_annulus_inv_norm_pow (hd : 1 ≤ d) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in (fun x : Euc d => ‖x‖) ⁻¹' Ico a b, (‖x‖ ^ d)⁻¹ =
      unitSphereArea d * Real.log (b / a) := by
  refine (setIntegral_norm_preimage hd measurableSet_Ico (fun r : ℝ => (r ^ d)⁻¹)).trans ?_
  have hset : Ioi (0 : ℝ) ∩ Ico a b = Ico a b := by
    ext r; simp only [mem_inter_iff, mem_Ioi, mem_Ico]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨lt_of_lt_of_le ha h.1, h⟩
  rw [hset]
  congr 1
  have heq : EqOn (fun r : ℝ => r ^ (d - 1) * (r ^ d)⁻¹) (fun r => r⁻¹) (Ico a b) := by
    intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le ha hr.1
    have : r ^ d = r ^ (d - 1) * r := by rw [← pow_succ]; congr 1; omega
    simp only
    rw [this]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ico heq, integral_Ico_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    integral_inv_of_pos ha (lt_of_lt_of_le ha hab)]

theorem integrableOn_annulus_inv_norm_pow {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : Euc d => (‖x‖ ^ d)⁻¹) ((fun x : Euc d => ‖x‖) ⁻¹' Ico a b) := by
  refine Measure.integrableOn_of_bounded (M := (a ^ d)⁻¹) ?_ ?_ ?_
  · refine ((measure_mono (fun x (hx : ‖x‖ ∈ Ico a b) => ?_)).trans_lt
      (measure_ball_lt_top (x := (0 : Euc d)) (r := b))).ne
    simpa using hx.2
  · exact ((continuous_norm.pow d).measurable.inv).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (measurable_norm measurableSet_Ico)] with x hx
    have hx' : a ≤ ‖x‖ := hx.1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ ha.le hx' d)

end ParameterizedWalk
