import ThickPoints.NfSlice

/-!
# Step F9b, part 2: all scales

`trM K ι μ` is the function `V_φ` of F9a for `φ = dμ`. **`var_le`**: if the probability measure `μ` on `ℝ^j` lives in the ball of radius `A r` about `z`, `|z| ≤ R`, `r ≤ 1`, and has mass at most `M (s/r)^j` in every ball of
radius `s`, then `‖V_μ - k_{r,1,ι z}‖₂² ≤ V`, with `V` independent of `r`, `z`, `μ`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric
open HigherDimLFPP (scaleKernel bandKernel)
open scoped ENNReal

namespace ThickPoints.Nf

variable {d j : ℕ} {K : Space d → ℝ}

/-! ### Integrals over the scales -/

theorem lintegral_tail {ν B t : ℝ} (hν : 0 < ν) (hB : 0 ≤ B) (ht : 0 < t) :
    ∫⁻ u in Ioi t, ENNReal.ofReal (u⁻¹ * (B / u) ^ (2 * ν)) = ENNReal.ofReal ((B / t) ^ (2 * ν) / (2 * ν)) := by
  have h1 : ∀ u ∈ Ioi t, ENNReal.ofReal (u⁻¹ * (B / u) ^ (2 * ν)) = ENNReal.ofReal (B ^ (2 * ν) * u ^ (-(2 * ν) - 1)) := fun u hu => by
    have hu0 : 0 < u := ht.trans hu
    rw [Real.div_rpow hB hu0.le, Real.rpow_sub hu0, Real.rpow_neg hu0.le, Real.rpow_one]
    congr 1; ring
  rw [setLIntegral_congr_fun measurableSet_Ioi h1, ← ofReal_integral_eq_lintegral_ofReal ((integrableOn_Ioi_rpow_of_lt (by linarith) ht).const_mul _)
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u hu => mul_nonneg (by positivity) (Real.rpow_nonneg (ht.trans hu).le _))),
    integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) ht, Real.div_rpow hB ht.le]
  congr 1
  rw [show -(2 * ν) - 1 + 1 = -(2 * ν) by ring, Real.rpow_neg ht.le]
  field_simp

theorem lintegral_head (k : ℕ) {r : ℝ} (hr : 0 < r) : ∫⁻ u in Ioc 0 r, ENNReal.ofReal (u⁻¹ * (u / r) ^ (k + 1)) ≤ 1 := by
  have h1 : ∀ u ∈ Ioc 0 r, ENNReal.ofReal (u⁻¹ * (u / r) ^ (k + 1)) ≤ ENNReal.ofReal (r⁻¹) := fun u hu => by
    refine ENNReal.ofReal_le_ofReal ?_
    have hu0 : 0 < u := hu.1
    have h2 : (u / r) ^ k ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hr).2 hu.2)
    calc u⁻¹ * (u / r) ^ (k + 1) = r⁻¹ * (u / r) ^ k := by rw [pow_succ]; field_simp
      _ ≤ r⁻¹ := mul_le_of_le_one_right (by positivity) h2
  refine (setLIntegral_mono' measurableSet_Ioc h1).trans_eq ?_
  rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hr.ne', ENNReal.ofReal_one]

/-! ### The slices of `V_μ - k` -/

/-- `V_μ(u, y)` -/
def trM (K : Space d → ℝ) (ι : Space j → Space d) (μ : Measure (Space j)) (p : ℝ × Space d) : ℝ :=
  if 0 < p.1 then p.1 ^ (-((d : ℝ) + 1) / 2) * ∫ x, (K (p.1⁻¹ • (ι x - p.2)) - if 1 ≤ p.1 then K (p.1⁻¹ • (ι 0 - p.2)) else 0) ∂μ else 0

theorem prefactor {u : ℝ} (hu : 0 < u) (d : ℕ) : ‖u ^ (-((d : ℝ) + 1) / 2)‖ₑ ^ 2 * ENNReal.ofReal (u ^ d) = ENNReal.ofReal u⁻¹ := by
  rw [enorm_sq, ← ENNReal.ofReal_mul (sq_nonneg _), ← Real.rpow_natCast (u ^ _) 2, ← Real.rpow_mul hu.le, ← Real.rpow_natCast u d, ← Real.rpow_add hu, ← Real.rpow_neg_one]
  congr 2; push_cast; ring

theorem lintegral_prefactor {u : ℝ} (hu : 0 < u) {f : Space d → ℝ} {D : ℝ≥0∞} (h : ∫⁻ y, ‖f y‖ₑ ^ 2 ≤ ENNReal.ofReal (u ^ d) * D) :
    ∫⁻ y, ‖u ^ (-((d : ℝ) + 1) / 2) * f y‖ₑ ^ 2 ≤ ENNReal.ofReal u⁻¹ * D := by
  simp only [enorm_mul, mul_pow]
  rw [lintegral_const_mul' _ _ (by finiteness), ← prefactor hu d, mul_assoc]
  gcongr

theorem exists_shift_bound (hK : IsBandKernel K) : ∃ ν C : ℝ, 0 < ν ∧ 0 ≤ C ∧ ∀ (v : Space d) (b : ℝ), ‖v‖ ≤ b → shiftSq K v ≤ ENNReal.ofReal (C * b ^ (2 * ν)) := by
  obtain ⟨ν, C, hν, -, hC⟩ := hK.modulus
  refine ⟨ν, |C|, hν, abs_nonneg C, fun v b hb => ?_⟩
  rw [shiftSq_eq hK]
  refine ENNReal.ofReal_le_ofReal ((hC v).trans ?_)
  calc C * min 1 (‖v‖ ^ (2 * ν)) ≤ |C| * min 1 (‖v‖ ^ (2 * ν)) := mul_le_mul_of_nonneg_right (le_abs_self C) (le_min zero_le_one (by positivity))
    _ ≤ _ := mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (Real.rpow_le_rpow (norm_nonneg _) hb (by positivity))) (abs_nonneg C)

section
variable (μ : Measure (Space j)) [IsProbabilityMeasure μ] {ι : Space j → Space d}

/-- One scale `u` with a comparison point `a`: all points of `ι (supp μ)` within `B` of `a`. -/
theorem slice_cmp_le (hK : IsBandKernel K) (hι : Measurable ι) {ν C : ℝ} (hC : 0 ≤ C) (hs : ∀ (v : Space d) (b : ℝ), ‖v‖ ≤ b → shiftSq K v ≤ ENNReal.ofReal (C * b ^ (2 * ν))) {u B : ℝ} (hu : 0 < u)
    (a : Space d) (hB : ∀ᵐ x ∂μ, ‖ι x - a‖ ≤ B) :
    ∫⁻ y, ‖u ^ (-((d : ℝ) + 1) / 2) * ∫ x, (K (u⁻¹ • (ι x - y)) - K (u⁻¹ • (a - y))) ∂μ‖ₑ ^ 2 ≤ ENNReal.ofReal C * ENNReal.ofReal (u⁻¹ * (B / u) ^ (2 * ν)) := by
  refine (lintegral_prefactor hu (slice_diff_le μ hK hι hu a (D := ENNReal.ofReal (C * (B / u) ^ (2 * ν))) (hB.mono fun x hx => hs _ _ ?_))).trans_eq ?_
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg hu.le, inv_mul_eq_div]; gcongr
  · rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC]; congr 1; ring

end

/-- **The variance bound.** -/
theorem var_le (hK : IsBandKernel K) (hj : 1 ≤ j) (ι : Space j →ᵃⁱ[ℝ] Space d) (M A R : ℝ) (hM : 0 ≤ M) (hA : 0 ≤ A) (hR : 0 ≤ R) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ (μ : Measure (Space j)) [IsProbabilityMeasure μ] (z : Space j) (r : ℝ), 0 < r → r ≤ 1 → ‖z‖ ≤ R → (∀ᵐ x ∂μ, ‖x - z‖ ≤ A * r) →
      (∀ (y : Space j) (s : ℝ), 0 < s → μ (Metric.closedBall y s) ≤ ENNReal.ofReal (M * (s / r) ^ j)) →
        ∫⁻ p : ℝ × Space d, ‖trM K ι μ p - bandKernel K r 1 (ι z) p‖ₑ ^ 2 ≤ ENNReal.ofReal V := by
  obtain ⟨ν, C, hν, hC, hs⟩ := exists_shift_bound hK
  refine ⟨M * 2 ^ j + (C * (A ^ (2 * ν) / (2 * ν)) + C * ((R + A) ^ (2 * ν) / (2 * ν))), by positivity, fun μ _ z r hr hr1 hz hsupp hball => ?_⟩
  have hι : Measurable ι := ι.continuous.measurable
  have hdist : ∀ x y, ‖ι x - ι y‖ = ‖x - y‖ := fun x y => by rw [← dist_eq_norm, ι.dist_map, dist_eq_norm]
  let F : ℝ → ℝ≥0∞ := fun u => ∫⁻ y, ‖trM K ι μ (u, y) - bandKernel K r 1 (ι z) (u, y)‖ₑ ^ 2
  have hb0 : ∀ u, u ∉ Ioo r 1 → ∀ y, bandKernel K r 1 (ι z) (u, y) = 0 := fun u hu y => indicator_of_notMem hu _
  have F0 : ∀ u ∈ Iic (0 : ℝ), F u ≤ 0 := fun u hu => by
    have h1 : ¬ 0 < u := not_lt.2 hu
    have h2 : u ∉ Ioo r 1 := fun h => h1 (hr.trans h.1)
    simp only [F, hb0 u h2, trM, ite_eq_right h1]; simp
  have F1 : ∀ u ∈ Ioc 0 r ∩ Iio 1, F u ≤ ENNReal.ofReal (M * 2 ^ j) * ENNReal.ofReal (u⁻¹ * (u / r) ^ j) := fun u hu' => by
    have hu := hu'.1
    have h2 : u ∉ Ioo r 1 := fun h => absurd h.1 (not_lt.2 hu.2)
    have e : F u = ∫⁻ y, ‖u ^ (-((d : ℝ) + 1) / 2) * ∫ x, K (u⁻¹ • (ι x - y)) ∂μ‖ₑ ^ 2 := by
      simp only [F, hb0 u h2, trM, ite_eq_left hu.1, ite_eq_right (not_le.2 (mem_Iio.1 hu'.2)), sub_zero]
    rw [e]
    refine (lintegral_prefactor hu.1 (slice_small_le μ hK hι hu.1 (D := ENNReal.ofReal (M * (2 * u / r) ^ j)) fun y => ?_)).trans_eq ?_
    · rcases {x | ‖ι x - y‖ ≤ u}.eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
      · rw [h, measure_empty]; exact zero_le
      · refine (measure_mono fun x hx => ?_).trans (hball x₀ (2 * u) (by linarith [hu.1]))
        rw [Metric.mem_closedBall, dist_eq_norm, ← hdist]
        have := norm_sub_le (ι x - y) (ι x₀ - y)
        rw [sub_sub_sub_cancel_right] at this
        have h3 : ‖ι x - y‖ ≤ u := hx
        have h4 : ‖ι x₀ - y‖ ≤ u := hx₀
        linarith
    · have := hu.1
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]; congr 1; rw [mul_div_assoc, mul_pow]; ring
  have F2 : ∀ u ∈ Ioo r 1, F u ≤ ENNReal.ofReal C * ENNReal.ofReal (u⁻¹ * (A * r / u) ^ (2 * ν)) := fun u hu => by
    have hu0 : 0 < u := hr.trans hu.1
    refine le_trans (lintegral_mono_ae ?_) (slice_cmp_le μ hK hι hC hs hu0 (ι z) (hsupp.mono fun x hx => (hdist x z).trans_le hx))
    filter_upwards [ae_integrable_slice μ hK hι hu0] with y hy
    refine le_of_eq ?_
    congr 2
    rw [integral_sub hy (integrable_const _), integral_const, probReal_univ, one_smul]
    simp only [trM, ite_eq_left hu0, ite_eq_right (not_le.2 hu.2), sub_zero]
    rw [bandKernel, indicator_of_mem hu, scaleKernel]; ring
  have F3 : ∀ u ∈ Ici (1 : ℝ), F u ≤ ENNReal.ofReal C * ENNReal.ofReal (u⁻¹ * ((R + A) / u) ^ (2 * ν)) := fun u hu => by
    have h1 : (1 : ℝ) ≤ u := hu
    have hu0 : 0 < u := zero_lt_one.trans_le h1
    have h2 : u ∉ Ioo r 1 := fun h => absurd h.2 (not_lt.2 h1)
    refine le_trans (le_of_eq ?_) (slice_cmp_le μ hK hι hC hs hu0 (ι 0) (B := R + A) (hsupp.mono fun x hx => ?_))
    · simp only [F, hb0 u h2, trM, ite_eq_left hu0, ite_eq_left h1, sub_zero]
    · rw [hdist, sub_zero]
      have := norm_add_le (x - z) z
      rw [sub_add_cancel] at this
      nlinarith
  have I1 : ∫⁻ u in Ioc 0 r ∩ Iio 1, F u ≤ ENNReal.ofReal (M * 2 ^ j) := by
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    refine (setLIntegral_mono' (measurableSet_Ioc.inter measurableSet_Iio) F1).trans ((lintegral_mono_set inter_subset_left).trans ?_)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_of_le_one_right zero_le (lintegral_head k hr)
  have I2 : ∫⁻ u in Ioo r 1, F u ≤ ENNReal.ofReal (C * (A ^ (2 * ν) / (2 * ν))) := by
    refine (setLIntegral_mono' measurableSet_Ioo F2).trans ((lintegral_mono_set Ioo_subset_Ioi_self).trans_eq ?_)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_tail hν (by positivity) hr, mul_div_cancel_right₀ _ hr.ne', ← ENNReal.ofReal_mul hC]
  have I3 : ∫⁻ u in Ici (1 : ℝ), F u ≤ ENNReal.ofReal (C * ((R + A) ^ (2 * ν) / (2 * ν))) := by
    refine (setLIntegral_mono' measurableSet_Ici F3).trans_eq ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_congr Ioi_ae_eq_Ici.symm, lintegral_tail hν (by positivity) one_pos, div_one, ← ENNReal.ofReal_mul hC]
  have I0 : ∫⁻ u in Iic (0 : ℝ), F u ≤ 0 := (setLIntegral_mono' measurableSet_Iic F0).trans (by simp)
  have hcov : (univ : Set ℝ) ⊆ Iic 0 ∪ (Ioc 0 r ∩ Iio 1 ∪ (Ioo r 1 ∪ Ici 1)) := fun u _ => by
    simp only [mem_union, mem_inter_iff, mem_Iio, mem_Iic, mem_Ioc, mem_Ioo, mem_Ici]
    rcases le_or_gt u 0 with h | h
    · exact Or.inl h
    · rcases lt_or_ge u 1 with h' | h'
      · rcases le_or_gt u r with h'' | h''
        · exact Or.inr (Or.inl ⟨⟨h, h''⟩, h'⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨h'', h'⟩))
      · exact Or.inr (Or.inr (Or.inr h'))
  calc _ ≤ ∫⁻ u, F u := lintegral_prod_le _
    _ = ∫⁻ u in univ, F u := (setLIntegral_univ _).symm
    _ ≤ ∫⁻ u in Iic 0 ∪ (Ioc 0 r ∩ Iio 1 ∪ (Ioo r 1 ∪ Ici 1)), F u := lintegral_mono_set hcov
    _ ≤ 0 + (ENNReal.ofReal (M * 2 ^ j) + (ENNReal.ofReal (C * (A ^ (2 * ν) / (2 * ν))) + ENNReal.ofReal (C * ((R + A) ^ (2 * ν) / (2 * ν))))) :=
        (lintegral_union_le _ _ _).trans (add_le_add I0 ((lintegral_union_le _ _ _).trans (add_le_add I1 ((lintegral_union_le _ _ _).trans (add_le_add I2 I3)))))
    _ = _ := by rw [zero_add, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]

end ThickPoints.Nf
