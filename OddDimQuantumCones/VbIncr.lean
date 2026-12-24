import GMCTilings.Forgetting.Memory

/-!
# Bounds for the increments of the primitive of a kernel

`kPrim k x = ∫_0^x k` for `x > 0` and `0` for `x ≤ 0`. If `|k x| ≤ C x^{-1/2}` on `(0, 2]` and `|k x| ≤ C e^{-2x}` on `[1, ∞)`,
then `∫ (kPrim k (x+r) - kPrim k x)² dx ≤ C' r² log(1/r)` for `0 < r ≤ 1/2`; if also `c x^{-1/2} ≤ k x` on `(0, u₀]` with `c > 0`,
then the same integral is `≥ c' r² log(1/r)` for `0 < r ≤ r₀`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology Real

namespace OddDimQuantumCones.Vb

/-- The primitive of the kernel `k` on `(0, ∞)`, extended by `0` to `(-∞, 0]`. -/
noncomputable def kPrim (k : ℝ → ℝ) (x : ℝ) : ℝ := ∫ u in Ioc 0 x, k u

variable {k : ℝ → ℝ} {C : ℝ}

lemma kPrim_of_nonpos (k : ℝ → ℝ) {x : ℝ} (hx : x ≤ 0) : kPrim k x = 0 := by
  simp [kPrim, Ioc_eq_empty_of_le hx]

lemma kPrim_eq_intervalIntegral (k : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) : kPrim k x = ∫ u in (0 : ℝ)..x, k u := by
  rw [kPrim, intervalIntegral.integral_of_le hx]

lemma kPrim_eq_ite (k : ℝ → ℝ) (x : ℝ) : kPrim k x = if 0 < x then ∫ u in (0 : ℝ)..x, k u else 0 := by
  split_ifs with h
  · exact kPrim_eq_intervalIntegral k h.le
  · exact kPrim_of_nonpos k (not_lt.1 h)

lemma intervalIntegrable_rpow_neg_half (a b : ℝ) :
    IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) volume a b :=
  intervalIntegral.intervalIntegrable_rpow' (by norm_num)

/-- The two bounds give integrability. -/
lemma integrableOn_of_bounds (hm : AEStronglyMeasurable k (volume.restrict (Ioi 0)))
    (h0 : ∀ x, 0 < x → x ≤ 2 → |k x| ≤ C * x ^ (-(1 / 2 : ℝ)))
    (h1 : ∀ x, 1 ≤ x → |k x| ≤ C * exp (-2 * x)) : IntegrableOn k (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  refine IntegrableOn.union ?_ ?_
  · have h : IntegrableOn (fun u : ℝ => C * u ^ (-(1 / 2 : ℝ))) (Ioc 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegrable_rpow_neg_half 0 1)).const_mul C
    refine Integrable.mono' h (hm.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl))
      ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun u hu => ?_))
    exact h0 u hu.1 (hu.2.trans one_le_two)
  · have h : IntegrableOn (fun u : ℝ => C * exp (-2 * u)) (Ioi 1) :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 1).const_mul C
    refine Integrable.mono' h
      (hm.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi zero_le_one) le_rfl))
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u hu => ?_))
    exact h1 u (le_of_lt hu)

lemma intervalIntegrable_of_nonneg (hk : IntegrableOn k (Ioi 0)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable k volume a b := by
  rw [intervalIntegrable_iff]
  exact hk.mono_set fun u hu => lt_of_le_of_lt (le_min ha hb) hu.1

lemma kPrim_sub (hk : IntegrableOn k (Ioi 0)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    kPrim k b - kPrim k a = ∫ u in a..b, k u := by
  rw [kPrim_eq_intervalIntegral k ha, kPrim_eq_intervalIntegral k hb,
    intervalIntegral.integral_interval_sub_left (intervalIntegrable_of_nonneg hk le_rfl hb)
      (intervalIntegrable_of_nonneg hk le_rfl ha)]

lemma kPrim_eq_integral_indicator (k : ℝ → ℝ) (x : ℝ) :
    kPrim k x = ∫ u in Iic x, (Ioi (0 : ℝ)).indicator k u := by
  rw [setIntegral_indicator measurableSet_Ioi, kPrim]
  congr 2
  ext u
  simp [and_comm]

lemma continuous_kPrim (hk : IntegrableOn k (Ioi 0)) : Continuous (kPrim k) := by
  have hi : Integrable ((Ioi (0 : ℝ)).indicator k) := (integrable_indicator_iff measurableSet_Ioi).2 hk
  have e : kPrim k = fun x => (∫ u in Iic (0 : ℝ), (Ioi (0 : ℝ)).indicator k u) +
      ∫ u in (0 : ℝ)..x, (Ioi (0 : ℝ)).indicator k u := by
    funext x
    rw [kPrim_eq_integral_indicator, ← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
    ring
  rw [e]
  exact continuous_const.add (intervalIntegral.continuous_primitive (fun a b => hi.intervalIntegrable) 0)

/-- `x^{-1/2}` squared. -/
lemma rpow_neg_half_sq {x : ℝ} (hx : 0 < x) : (x ^ (-(1 / 2 : ℝ))) ^ 2 = x⁻¹ := by
  rw [← rpow_natCast, ← rpow_mul hx.le]
  norm_num [rpow_neg_one]

/-- `|kPrim k y| ≤ 2C √y` for `0 ≤ y ≤ 2`. -/
lemma abs_kPrim_le (h0 : ∀ x, 0 < x → x ≤ 2 → |k x| ≤ C * x ^ (-(1 / 2 : ℝ))) {y : ℝ} (hy : 0 ≤ y) (hy2 : y ≤ 2) :
    |kPrim k y| ≤ 2 * C * √y := by
  rw [kPrim_eq_intervalIntegral k hy]
  have h := intervalIntegral.norm_integral_le_of_norm_le (f := k) (g := fun u => C * u ^ (-(1 / 2 : ℝ)))
    (μ := volume) hy (ae_of_all _ fun u hu => h0 u hu.1 (hu.2.trans hy2))
    ((intervalIntegrable_rpow_neg_half 0 y).const_mul C)
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))] at h
  refine h.trans (le_of_eq ?_)
  rw [sqrt_eq_rpow]
  norm_num
  ring

/-- The increment near `0` (used for `-r ≤ x ≤ r`). -/
lemma incr_sq_near (hC : 0 ≤ C) (h0 : ∀ x, 0 < x → x ≤ 2 → |k x| ≤ C * x ^ (-(1 / 2 : ℝ)))
    {r x : ℝ} (hr : 0 < r) (hr2 : r ≤ 1 / 2) (hx' : x ≤ r) :
    (kPrim k (x + r) - kPrim k x) ^ 2 ≤ 36 * C ^ 2 * r := by
  have hs : ∀ y, y ≤ 2 * r → |kPrim k y| ≤ 3 * C * √r := fun y hy => by
    rcases le_or_gt y 0 with h | h
    · rw [kPrim_of_nonpos k h, abs_zero]; positivity
    · refine (abs_kPrim_le h0 h.le (by linarith)).trans ?_
      have : √y ≤ 3 / 2 * √r := by
        rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt hr.le]
        linarith
      nlinarith
  have h1 : |kPrim k (x + r) - kPrim k x| ≤ 6 * C * √r := by
    have h2 := abs_add_le (kPrim k (x + r)) (-kPrim k x)
    rw [abs_neg, ← sub_eq_add_neg] at h2
    have h3 := hs (x + r) (by linarith)
    have h4 := hs x (by linarith)
    linarith
  calc (kPrim k (x + r) - kPrim k x) ^ 2 = |kPrim k (x + r) - kPrim k x| ^ 2 := (sq_abs _).symm
    _ ≤ (6 * C * √r) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = _ := by rw [mul_pow, sq_sqrt hr.le]; ring

/-- If `|k| ≤ M` on `[x, x+r]` then the increment is `≤ M r`. -/
lemma incr_sq_of_bound (hk : IntegrableOn k (Ioi 0)) {r x M : ℝ} (hr : 0 < r) (hx : 0 < x)
    (hM : ∀ u, x ≤ u → u ≤ x + r → |k u| ≤ M) :
    (kPrim k (x + r) - kPrim k x) ^ 2 ≤ M ^ 2 * r ^ 2 := by
  rw [kPrim_sub hk hx.le (by linarith)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := x + r) (f := k) (C := M)
    fun u hu => by
      rw [uIoc_of_le (by linarith)] at hu
      exact hM u hu.1.le hu.2
  rw [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hr] at h
  calc (∫ u in x..x + r, k u) ^ 2 = |∫ u in x..x + r, k u| ^ 2 := (sq_abs _).symm
    _ ≤ (M * r) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = _ := by ring

/-- The dominating function. -/
noncomputable def dom (C r x : ℝ) : ℝ :=
  (Icc (-r) r).indicator (fun _ => 36 * C ^ 2 * r) x +
    ((Ioc r 1).indicator (fun x => C ^ 2 * r ^ 2 * x⁻¹) x +
      (Ioi (1 : ℝ)).indicator (fun x => C ^ 2 * r ^ 2 * exp (-4 * x)) x)

lemma incr_sq_le_dom (hC : 0 ≤ C) (hk : IntegrableOn k (Ioi 0))
    (h0 : ∀ x, 0 < x → x ≤ 2 → |k x| ≤ C * x ^ (-(1 / 2 : ℝ)))
    (h1 : ∀ x, 1 ≤ x → |k x| ≤ C * exp (-2 * x)) {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 1 / 2) (x : ℝ) :
    (kPrim k (x + r) - kPrim k x) ^ 2 ≤ dom C r x := by
  have n1 : 0 ≤ (Icc (-r) r).indicator (fun _ => 36 * C ^ 2 * r) x :=
    indicator_nonneg (fun _ _ => by positivity) _
  have n2 : 0 ≤ (Ioc r 1).indicator (fun x => C ^ 2 * r ^ 2 * x⁻¹) x :=
    indicator_nonneg (fun y hy => by have := hr.trans hy.1; positivity) _
  have n3 : 0 ≤ (Ioi (1 : ℝ)).indicator (fun x => C ^ 2 * r ^ 2 * exp (-4 * x)) x :=
    indicator_nonneg (fun _ _ => by positivity) _
  unfold dom
  rcases lt_or_ge x (-r) with hx | hx
  · rw [kPrim_of_nonpos k (by linarith : x + r ≤ 0), kPrim_of_nonpos k (by linarith : x ≤ 0)]
    simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  rcases le_or_gt x r with hx' | hx'
  · have e : (Icc (-r) r).indicator (fun _ => 36 * C ^ 2 * r) x = 36 * C ^ 2 * r :=
      indicator_of_mem (show x ∈ Icc (-r) r from ⟨hx, hx'⟩) _
    have := incr_sq_near hC h0 hr hr2 hx'
    linarith
  have hx0 : 0 < x := hr.trans hx'
  rcases le_or_gt x 1 with hx1 | hx1
  · have e : (Ioc r 1).indicator (fun x => C ^ 2 * r ^ 2 * x⁻¹) x = C ^ 2 * r ^ 2 * x⁻¹ :=
      indicator_of_mem (show x ∈ Ioc r 1 from ⟨hx', hx1⟩) _
    have := incr_sq_of_bound (M := C * x ^ (-(1 / 2 : ℝ))) hk hr hx0 fun u hu hu' =>
      (h0 u (hx0.trans_le hu) (by linarith)).trans
        (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hx0 hu (by norm_num)) hC)
    rw [mul_pow, rpow_neg_half_sq hx0] at this
    nlinarith
  · have e : (Ioi (1 : ℝ)).indicator (fun x => C ^ 2 * r ^ 2 * exp (-4 * x)) x = C ^ 2 * r ^ 2 * exp (-4 * x) :=
      indicator_of_mem (show x ∈ Ioi (1 : ℝ) from hx1) _
    have := incr_sq_of_bound (M := C * exp (-2 * x)) hk hr hx0 fun u hu _ =>
      (h1 u (hx1.le.trans hu)).trans
        (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) hC)
    have e2 : exp (-2 * x) ^ 2 = exp (-4 * x) := by
      rw [← exp_nat_mul]; congr 1; push_cast; ring
    rw [mul_pow, e2] at this
    nlinarith

lemma integrableOn_inv_Ioc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : IntegrableOn (fun x : ℝ => x⁻¹) (Ioc a b) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1
    (intervalIntegral.intervalIntegrable_inv (fun x hx => by
      rw [uIcc_of_le hab] at hx
      exact (ha.trans_le hx.1).ne') continuousOn_id)

lemma integral_inv_Ioc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : ∫ x in Ioc a b, x⁻¹ = log (b / a) := by
  rw [← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha (ha.trans_le hab)]

lemma integrable_dom {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 1 / 2) : Integrable (dom C r) := by
  have i1 : Integrable ((Icc (-r) r).indicator fun _ : ℝ => 36 * C ^ 2 * r) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  have i2 : Integrable ((Ioc r 1).indicator fun x : ℝ => C ^ 2 * r ^ 2 * x⁻¹) :=
    (integrable_indicator_iff measurableSet_Ioc).2 ((integrableOn_inv_Ioc hr (by linarith)).const_mul _)
  have i3 : Integrable ((Ioi (1 : ℝ)).indicator fun x : ℝ => C ^ 2 * r ^ 2 * exp (-4 * x)) :=
    (integrable_indicator_iff measurableSet_Ioi).2
      ((integrableOn_exp_mul_Ioi (by norm_num : (-4 : ℝ) < 0) 1).const_mul _)
  exact i1.add (i2.add i3)

lemma integral_dom_le {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 1 / 2) :
    ∫ x, dom C r x ≤ C ^ 2 * r ^ 2 * (73 + log (1 / r)) := by
  have i1 : Integrable ((Icc (-r) r).indicator fun _ : ℝ => 36 * C ^ 2 * r) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  have i2 : Integrable ((Ioc r 1).indicator fun x : ℝ => C ^ 2 * r ^ 2 * x⁻¹) :=
    (integrable_indicator_iff measurableSet_Ioc).2 ((integrableOn_inv_Ioc hr (by linarith)).const_mul _)
  have i3 : Integrable ((Ioi (1 : ℝ)).indicator fun x : ℝ => C ^ 2 * r ^ 2 * exp (-4 * x)) :=
    (integrable_indicator_iff measurableSet_Ioi).2
      ((integrableOn_exp_mul_Ioi (by norm_num : (-4 : ℝ) < 0) 1).const_mul _)
  have e : ∫ x, dom C r x = 72 * C ^ 2 * r ^ 2 + (C ^ 2 * r ^ 2 * log (1 / r) + C ^ 2 * r ^ 2 * (exp (-4) / 4)) := by
    unfold dom
    refine (integral_add i1 (i2.add i3)).trans ?_
    rw [integral_add' i2 i3, integral_indicator measurableSet_Icc, integral_indicator measurableSet_Ioc,
      integral_indicator measurableSet_Ioi, setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul,
      integral_const_mul (C ^ 2 * r ^ 2) (fun x : ℝ => x⁻¹),
      integral_const_mul (C ^ 2 * r ^ 2) (fun x : ℝ => exp (-4 * x)), integral_inv_Ioc hr (by linarith),
      integral_exp_mul_Ioi (by norm_num)]
    norm_num
    ring
  have h4 : exp (-4) / 4 ≤ 1 := by
    have : exp (-4) ≤ 1 := exp_le_one_iff.2 (by norm_num)
    linarith
  rw [e]
  have : 0 ≤ C ^ 2 * r ^ 2 := by positivity
  nlinarith

/-- The square of the increment is integrable. -/
theorem integrable_kPrim_incr_sq (hC : 0 ≤ C) (hk : IntegrableOn k (Ioi 0))
    (h0 : ∀ x, 0 < x → x ≤ 2 → |k x| ≤ C * x ^ (-(1 / 2 : ℝ)))
    (h1 : ∀ x, 1 ≤ x → |k x| ≤ C * exp (-2 * x)) {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 1 / 2) :
    Integrable fun x => (kPrim k (x + r) - kPrim k x) ^ 2 := by
  have hc := continuous_kPrim hk
  refine (integrable_dom (C := C) hr hr2).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact incr_sq_le_dom hC hk h0 h1 hr hr2 x

/-- **Upper bound**: the square integral of the increment is at most `C' r² log(1/r)`. -/
theorem kPrim_incr_sq_le (hC : 0 ≤ C) (hk : IntegrableOn k (Ioi 0))
    (h0 : ∀ x, 0 < x → x ≤ 2 → |k x| ≤ C * x ^ (-(1 / 2 : ℝ)))
    (h1 : ∀ x, 1 ≤ x → |k x| ≤ C * exp (-2 * x)) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ r : ℝ, 0 < r → r ≤ 1 / 2 →
      ∫ x, (kPrim k (x + r) - kPrim k x) ^ 2 ≤ C' * (r ^ 2 * log (1 / r)) := by
  refine ⟨147 * C ^ 2 + 1, by positivity, fun r hr hr2 => ?_⟩
  have h := (integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg (kPrim k (x + r) - kPrim k x))
    (integrable_dom (C := C) hr hr2) (ae_of_all _ fun x => incr_sq_le_dom hC hk h0 h1 hr hr2 x)).trans
      (integral_dom_le hr hr2)
  have hl : 1 / 2 ≤ log (1 / r) := by
    have h2 := one_sub_inv_le_log_of_pos (show 0 < 1 / r by positivity)
    rw [one_div, inv_inv] at h2
    rw [one_div r]
    linarith
  refine h.trans ?_
  have a1 : 0 ≤ C ^ 2 * r ^ 2 := by positivity
  have a2 : 0 ≤ r ^ 2 * log (1 / r) := by positivity
  nlinarith

/-- **Lower bound**: it is at least `c' r² log(1/r)`. -/
theorem kPrim_incr_sq_ge (hC : 0 ≤ C) (hk : IntegrableOn k (Ioi 0))
    (h0 : ∀ x, 0 < x → x ≤ 2 → |k x| ≤ C * x ^ (-(1 / 2 : ℝ)))
    (h1 : ∀ x, 1 ≤ x → |k x| ≤ C * exp (-2 * x))
    (hl : ∃ c u₀ : ℝ, 0 < c ∧ 0 < u₀ ∧ ∀ x ∈ Ioc 0 u₀, c * x ^ (-(1 / 2 : ℝ)) ≤ k x) :
    ∃ c' r₀ : ℝ, 0 < c' ∧ 0 < r₀ ∧ r₀ ≤ 1 / 2 ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      c' * (r ^ 2 * log (1 / r)) ≤ ∫ x, (kPrim k (x + r) - kPrim k x) ^ 2 := by
  obtain ⟨c, u₀, hc, hu₀, hlow⟩ := hl
  set v := min u₀ 1 / 2 with hv
  have hm0 : 0 < min u₀ 1 := lt_min hu₀ one_pos
  have hv0 : 0 < v := by positivity
  have hv1 : v ≤ 1 / 2 := by have := min_le_right u₀ 1; linarith
  have hvu : 2 * v ≤ u₀ := by have := min_le_left u₀ 1; linarith
  refine ⟨c ^ 2 / 4, v ^ 2, by positivity, by positivity, by nlinarith, fun r hr hrv => ?_⟩
  have hrv' : r ≤ v := by nlinarith
  have hr2 : r ≤ 1 / 2 := hrv'.trans hv1
  have hpt : ∀ x ∈ Ioc r v, c ^ 2 * r ^ 2 / 2 * x⁻¹ ≤ (kPrim k (x + r) - kPrim k x) ^ 2 := fun x hx => by
    have hx0 : 0 < x := hr.trans hx.1
    have hxr : 0 < x + r := by linarith
    have hinc : c * (x + r) ^ (-(1 / 2 : ℝ)) * r ≤ kPrim k (x + r) - kPrim k x := by
      rw [kPrim_sub hk hx0.le hxr.le]
      have hmono := intervalIntegral.integral_mono_on (a := x) (b := x + r) (μ := volume)
        (f := fun _ => c * (x + r) ^ (-(1 / 2 : ℝ))) (g := k) (by linarith) intervalIntegrable_const
        (intervalIntegrable_of_nonneg hk hx0.le hxr.le) fun u hu =>
          (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (hx0.trans_le hu.1) hu.2 (by norm_num)) hc.le).trans
            (hlow u ⟨hx0.trans_le hu.1, by have := hu.2; have := hx.2; linarith⟩)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      linarith
    have hsq := pow_le_pow_left₀ (by positivity) hinc 2
    rw [mul_pow, mul_pow, rpow_neg_half_sq hxr] at hsq
    refine le_trans ?_ hsq
    have h3 : (2 * x)⁻¹ ≤ (x + r)⁻¹ := inv_anti₀ hxr (by linarith [hx.1])
    have h4 : c ^ 2 * r ^ 2 / 2 * x⁻¹ = c ^ 2 * r ^ 2 * (2 * x)⁻¹ := by rw [mul_inv]; ring
    rw [h4]
    calc c ^ 2 * r ^ 2 * (2 * x)⁻¹ ≤ c ^ 2 * r ^ 2 * (x + r)⁻¹ := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  have hint := integrable_kPrim_incr_sq hC hk h0 h1 hr hr2
  have hA : c ^ 2 * r ^ 2 / 2 * log (v / r) ≤ ∫ x, (kPrim k (x + r) - kPrim k x) ^ 2 := by
    rw [← integral_inv_Ioc hr hrv', ← integral_const_mul]
    exact (setIntegral_mono_on ((integrableOn_inv_Ioc hr hrv').const_mul _) hint.integrableOn measurableSet_Ioc
      hpt).trans (setIntegral_le_integral hint (ae_of_all _ fun x => sq_nonneg _))
  have hlog : log (1 / r) / 2 ≤ log (v / r) := by
    have h5 : log r ≤ 2 * log v := by
      have := log_le_log hr hrv
      rwa [log_pow, Nat.cast_ofNat] at this
    rw [log_div hv0.ne' hr.ne', one_div, log_inv]
    linarith
  refine le_trans ?_ hA
  have a1 : 0 ≤ c ^ 2 * r ^ 2 / 2 := by positivity
  nlinarith

end OddDimQuantumCones.Vb
