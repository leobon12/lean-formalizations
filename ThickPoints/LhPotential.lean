import ThickPoints.LhDefs

/-!
# Step L4: the bounds for the potentials, (2.2)

`q(v) = overlap K v` satisfies `0 ≤ q ≤ 1`, `q(v) = 0` for `|v| > 2` and `1 - q(v) = ½ ‖K(· + v) - K‖² ≤ C |v|^{2ν}`; the rest is the integral of `1/u`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric

namespace ThickPoints.Lh

variable {d : ℕ} {K : Space d → ℝ}

/-! ### The overlap -/

theorem integrable_sq (hK : IsBandKernel K) : Integrable fun x => K x ^ 2 := by
  by_contra h
  have := hK.norm_sq
  rw [integral_undef h] at this
  exact zero_ne_one this

theorem integrable_sq_shift (hK : IsBandKernel K) (v : Space d) : Integrable fun x => K (x + v) ^ 2 := (integrable_sq hK).comp_add_right v

theorem integral_sq_shift (hK : IsBandKernel K) (v : Space d) : ∫ x, K (x + v) ^ 2 = 1 := by
  rw [integral_add_right_eq_self fun x => K x ^ 2]; exact hK.norm_sq

theorem measurable_shift (hK : IsBandKernel K) (v : Space d) : Measurable fun x => K (x + v) := hK.measurable.comp (measurable_id.add_const v)

theorem integrable_mul_shift (hK : IsBandKernel K) (v : Space d) : Integrable fun x => K x * K (x + v) := by
  refine ((integrable_sq hK).add (integrable_sq_shift hK v)).mono' (hK.measurable.mul (measurable_shift hK v)).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have h1 := hK.nonneg x
  have h2 := hK.nonneg (x + v)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 h2)]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (K x - K (x + v))]

/-- `1 - q(v) = ½ ‖K(· + v) - K‖²`. -/
theorem one_sub_overlap (hK : IsBandKernel K) (v : Space d) : 1 - overlap K v = 1 / 2 * ∫ x, (K (x + v) - K x) ^ 2 := by
  have h : ∫ x, (K (x + v) - K x) ^ 2 = ∫ x, ((K (x + v) ^ 2 + K x ^ 2) - 2 * (K x * K (x + v))) := integral_congr_ae (Eventually.of_forall fun x => by ring)
  have h1 : Integrable fun x => K (x + v) ^ 2 + K x ^ 2 := (integrable_sq_shift hK v).add (integrable_sq hK)
  rw [h, integral_sub h1 ((integrable_mul_shift hK v).const_mul 2), integral_add (integrable_sq_shift hK v) (integrable_sq hK),
    integral_sq_shift hK v, hK.norm_sq, integral_const_mul, overlap]
  ring

theorem overlap_nonneg (hK : IsBandKernel K) (v : Space d) : 0 ≤ overlap K v := integral_nonneg fun x => mul_nonneg (hK.nonneg x) (hK.nonneg _)

theorem overlap_le_one (hK : IsBandKernel K) (v : Space d) : overlap K v ≤ 1 := by
  have h := one_sub_overlap hK v
  have h2 : 0 ≤ ∫ x, (K (x + v) - K x) ^ 2 := integral_nonneg fun x => sq_nonneg _
  linarith

theorem overlap_eq_zero (hK : IsBandKernel K) {v : Space d} (hv : 2 < ‖v‖) : overlap K v = 0 := by
  have : (fun y => K y * K (y + v)) = fun _ => 0 := by
    funext y
    by_cases h1 : 1 < ‖y‖
    · rw [hK.support y h1, zero_mul]
    · have h2 : 1 < ‖y + v‖ := by
        have h3 : ‖v‖ ≤ ‖y + v‖ + ‖y‖ := by simpa using norm_sub_le (y + v) y
        linarith [not_lt.1 h1]
      rw [hK.support _ h2, mul_zero]
  rw [overlap, this, integral_zero]

theorem measurable_overlap (hK : IsBandKernel K) : Measurable (overlap K) := by
  have h : StronglyMeasurable fun p : Space d × Space d => K p.2 * K (p.2 + p.1) :=
    ((hK.measurable.comp measurable_snd).mul (hK.measurable.comp (measurable_snd.add measurable_fst))).stronglyMeasurable
  exact h.integral_prod_right'.measurable

/-! ### The integral over the scales -/

theorem integrableOn_inv {a b : ℝ} (ha : 0 < a) : IntegrableOn (fun u : ℝ => u⁻¹) (Icc a b) :=
  (continuousOn_inv₀.mono fun _ hu => (ha.trans_le hu.1).ne').integrableOn_Icc

theorem integral_inv_Ioo {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : ∫ u in Ioo a b, u⁻¹ = Real.log (b / a) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha (ha.trans_le hab)]

theorem integrand_bounds (hK : IsBandKernel K) (v : Space d) {u : ℝ} (hu : 0 < u) : 0 ≤ overlap K (u⁻¹ • v) / u ∧ overlap K (u⁻¹ • v) / u ≤ u⁻¹ := by
  refine ⟨div_nonneg (overlap_nonneg hK _) hu.le, ?_⟩
  rw [← one_div]
  exact div_le_div_of_nonneg_right (overlap_le_one hK _) hu.le

theorem integrableOn_integrand (hK : IsBandKernel K) (v : Space d) {a b : ℝ} (ha : 0 < a) : IntegrableOn (fun u : ℝ => overlap K (u⁻¹ • v) / u) (Icc a b) := by
  refine (integrableOn_inv ha).mono' ?_ ?_
  · exact (((measurable_overlap hK).comp (measurable_inv.smul_const v)).div measurable_id).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun u hu => ?_)
    obtain ⟨h1, h2⟩ := integrand_bounds hK v (ha.trans_le hu.1)
    rwa [Real.norm_eq_abs, abs_of_nonneg h1]

theorem two_rpow_neg (n : ℕ) : (2 : ℝ) ^ (-(n : ℝ)) = (2 : ℝ)⁻¹ ^ n := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]

theorem bandCov_eq (n : ℕ) (z x : Space d) : bandCov K 0 n z x = ∫ u in Ioo ((2 : ℝ)⁻¹ ^ n) 1, overlap K (u⁻¹ • (z - x)) / u := by
  rw [bandCov, two_rpow_neg, neg_zero, Real.rpow_zero]

theorem half_pow_pos (n : ℕ) : 0 < (2 : ℝ)⁻¹ ^ n := by positivity

theorem half_pow_le_one (n : ℕ) : (2 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

theorem integral_inv_scales (n : ℕ) : ∫ u in Ioo ((2 : ℝ)⁻¹ ^ n) 1, u⁻¹ = bandTime n := by
  rw [integral_inv_Ioo (half_pow_pos n) (half_pow_le_one n), one_div, ← inv_pow, inv_inv, Real.log_pow, bandTime]

theorem bandCov_nonneg (hK : IsBandKernel K) (n : ℕ) (z x : Space d) : 0 ≤ bandCov K 0 n z x := by
  rw [bandCov_eq]
  exact setIntegral_nonneg measurableSet_Ioo fun u hu => (integrand_bounds hK _ ((half_pow_pos n).trans hu.1)).1

theorem bandCov_le_bandTime (hK : IsBandKernel K) (n : ℕ) (z x : Space d) : bandCov K 0 n z x ≤ bandTime n := by
  rw [bandCov_eq, ← integral_inv_scales]
  exact setIntegral_mono_on ((integrableOn_integrand hK _ (half_pow_pos n)).mono_set Ioo_subset_Icc_self) ((integrableOn_inv (half_pow_pos n)).mono_set Ioo_subset_Icc_self) measurableSet_Ioo
    fun u hu => (integrand_bounds hK _ ((half_pow_pos n).trans hu.1)).2

/-- The potential is at most `log⁺(1/|z-x|) + log 2`. -/
theorem bandCov_le_log (hK : IsBandKernel K) (n : ℕ) {z x : Space d} (hzx : z ≠ x) : bandCov K 0 n z x ≤ max 0 (Real.log (1 / ‖z - x‖)) + Real.log 2 := by
  have hv : 0 < ‖z - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hzx)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set m := ‖z - x‖ / 2 with hm
  have hm0 : 0 < m := by positivity
  have hzero : ∀ u, 0 < u → u < m → overlap K (u⁻¹ • (z - x)) / u = 0 := by
    intro u hu hum
    rw [overlap_eq_zero hK, zero_div]
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hu, inv_mul_eq_div, lt_div_iff₀ hu]
    linarith
  have hr := half_pow_pos n
  rw [bandCov_eq]
  have hsub : ∫ u in Ioo ((2 : ℝ)⁻¹ ^ n) 1, overlap K (u⁻¹ • (z - x)) / u = ∫ u in Ioo ((2 : ℝ)⁻¹ ^ n) 1 ∩ Ici m, overlap K (u⁻¹ • (z - x)) / u := by
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo inter_subset_left fun u hu => ?_)
    exact hzero u (hr.trans hu.1.1) (not_le.1 fun h => hu.2 ⟨hu.1, h⟩)
  rw [hsub]
  rcases le_or_gt 1 m with h1 | h1
  · have : Ioo ((2 : ℝ)⁻¹ ^ n) 1 ∩ Ici m = ∅ := by
      ext u; simp only [mem_inter_iff, mem_Ioo, mem_Ici, mem_empty_iff_false, iff_false]
      rintro ⟨⟨-, h2⟩, h3⟩; linarith
    rw [this, setIntegral_empty]
    have := le_max_left 0 (Real.log (1 / ‖z - x‖))
    linarith
  · have hss : Ioo ((2 : ℝ)⁻¹ ^ n) 1 ∩ Ici m ⊆ Icc m 1 := fun u hu => ⟨hu.2, hu.1.2.le⟩
    calc ∫ u in Ioo ((2 : ℝ)⁻¹ ^ n) 1 ∩ Ici m, overlap K (u⁻¹ • (z - x)) / u
        ≤ ∫ u in Ioo ((2 : ℝ)⁻¹ ^ n) 1 ∩ Ici m, u⁻¹ :=
          setIntegral_mono_on ((integrableOn_integrand hK _ hm0).mono_set hss) ((integrableOn_inv hm0).mono_set hss) (measurableSet_Ioo.inter measurableSet_Ici)
            fun u hu => (integrand_bounds hK _ (hr.trans hu.1.1)).2
      _ ≤ ∫ u in Icc m 1, u⁻¹ :=
          setIntegral_mono_set (integrableOn_inv hm0) ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun u hu => inv_nonneg.2 (hm0.le.trans hu.1))) hss.eventuallyLE
      _ = Real.log (1 / m) := by rw [integral_Icc_eq_integral_Ioo, integral_inv_Ioo hm0 h1.le]
      _ = Real.log (1 / ‖z - x‖) + Real.log 2 := by
          rw [← Real.log_mul (by positivity) (by norm_num), hm]; congr 1; field_simp
      _ ≤ _ := by linarith [le_max_right 0 (Real.log (1 / ‖z - x‖))]

/-- Near the pole the potential is `t_k - O(1)`. -/
theorem bandCov_ge (hK : IsBandKernel K) {R : ℝ} (hR : 0 ≤ R) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (n : ℕ) (x z : Space d), ∀ k ≤ n, ‖z - x‖ ≤ R * (2 : ℝ)⁻¹ ^ k → bandTime k - M ≤ bandCov K 0 n z x := by
  obtain ⟨ν, C, hν, -, hC⟩ := hK.modulus
  have h2ν : 0 < 2 * ν := by linarith
  refine ⟨|C| * R ^ (2 * ν) / (2 * ν), by positivity, fun n x z k hk hzx => ?_⟩
  set v := z - x
  set r := (2 : ℝ)⁻¹ ^ k with hrdef
  have hr : 0 < r := half_pow_pos k
  have hr1 : r ≤ 1 := half_pow_le_one k
  have hnk : (2 : ℝ)⁻¹ ^ n ≤ r := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  have hq : ∀ w : Space d, 1 - |C| * ‖w‖ ^ (2 * ν) ≤ overlap K w := by
    intro w
    have h1 := one_sub_overlap hK w
    have h2 := hC w
    have h3 : C * min 1 (‖w‖ ^ (2 * ν)) ≤ |C| * ‖w‖ ^ (2 * ν) :=
      (mul_le_mul_of_nonneg_right (le_abs_self C) (le_min zero_le_one (by positivity))).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg C))
    have h4 : 0 ≤ |C| * ‖w‖ ^ (2 * ν) := by positivity
    linarith
  -- the integrand from below
  have hlow : ∀ u ∈ Ioo r 1, u⁻¹ - |C| * (R * r) ^ (2 * ν) * u ^ (-(2 * ν) - 1) ≤ overlap K (u⁻¹ • v) / u := by
    intro u hu
    have hu0 : 0 < u := hr.trans hu.1
    have h1 := hq (u⁻¹ • v)
    have h2 : ‖u⁻¹ • v‖ ^ (2 * ν) ≤ (R * r) ^ (2 * ν) * u ^ (-(2 * ν)) := by
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hu0, Real.rpow_neg hu0.le, ← Real.inv_rpow hu0.le, ← Real.mul_rpow (by positivity) (by positivity), mul_comm (R * r)]
      exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hzx (by positivity)) h2ν.le
    have h3 : 1 - |C| * ((R * r) ^ (2 * ν) * u ^ (-(2 * ν))) ≤ overlap K (u⁻¹ • v) := by
      have := mul_le_mul_of_nonneg_left h2 (abs_nonneg C); linarith
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right h3 hu0.le)
    rw [Real.rpow_sub hu0, Real.rpow_one]
    field_simp
  have hcont : ContinuousOn (fun u : ℝ => u ^ (-(2 * ν) - 1)) (Icc r 1) := fun u hu => (Real.continuousAt_rpow_const u _ (Or.inl (hr.trans_le hu.1).ne')).continuousWithinAt
  have hint : IntegrableOn (fun u : ℝ => |C| * (R * r) ^ (2 * ν) * u ^ (-(2 * ν) - 1)) (Ioo r 1) := (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul _
  have hinv : IntegrableOn (fun u : ℝ => u⁻¹) (Ioo r 1) := (integrableOn_inv hr).mono_set Ioo_subset_Icc_self
  have hpow : ∫ u in Ioo r 1, u ^ (-(2 * ν) - 1) ≤ r ^ (-(2 * ν)) / (2 * ν) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr1, integral_rpow (Or.inr ⟨by linarith, by rw [uIcc_of_le hr1]; exact fun h => absurd h.1 (not_le.2 hr)⟩)]
    rw [show -(2 * ν) - 1 + 1 = -(2 * ν) by ring, Real.one_rpow, div_neg, ← neg_div]
    exact div_le_div_of_nonneg_right (by linarith) h2ν.le
  have hcancel : (R * r) ^ (2 * ν) * r ^ (-(2 * ν)) = R ^ (2 * ν) := by
    rw [Real.mul_rpow hR hr.le, mul_assoc, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, mul_one]
  rw [bandCov_eq]
  calc bandTime k - |C| * R ^ (2 * ν) / (2 * ν)
      = bandTime k - |C| * (R * r) ^ (2 * ν) * (r ^ (-(2 * ν)) / (2 * ν)) := by rw [← hcancel]; ring
    _ ≤ bandTime k - |C| * (R * r) ^ (2 * ν) * ∫ u in Ioo r 1, u ^ (-(2 * ν) - 1) := by
        have := mul_le_mul_of_nonneg_left hpow (show 0 ≤ |C| * (R * r) ^ (2 * ν) by positivity)
        linarith
    _ = ∫ u in Ioo r 1, (u⁻¹ - |C| * (R * r) ^ (2 * ν) * u ^ (-(2 * ν) - 1)) := by
        rw [integral_sub hinv hint, integral_const_mul, integral_inv_scales]
    _ ≤ ∫ u in Ioo r 1, overlap K (u⁻¹ • v) / u :=
        setIntegral_mono_on (hinv.sub hint) ((integrableOn_integrand hK _ hr).mono_set Ioo_subset_Icc_self) measurableSet_Ioo hlow
    _ ≤ ∫ u in Ioo ((2 : ℝ)⁻¹ ^ n) 1, overlap K (u⁻¹ • v) / u :=
        setIntegral_mono_set ((integrableOn_integrand hK _ (half_pow_pos n)).mono_set Ioo_subset_Icc_self)
          ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun u hu => (integrand_bounds hK _ ((half_pow_pos n).trans hu.1)).1)) (Ioo_subset_Ioo_left hnk).eventuallyLE

/-- **L4.** -/
theorem main_L4 : StL4 := by
  intro d K hK R hR
  obtain ⟨M, hM, h⟩ := bandCov_ge hK hR
  refine ⟨max M (Real.log 2), fun n x z => ⟨bandCov_nonneg hK n z x, bandCov_le_bandTime hK n z x, fun hzx => ?_, fun k hk hzk => ?_⟩⟩
  · linarith [bandCov_le_log hK n hzx, le_max_right M (Real.log 2)]
  · linarith [h n x z k hk hzk, le_max_left M (Real.log 2)]

end ThickPoints.Lh
