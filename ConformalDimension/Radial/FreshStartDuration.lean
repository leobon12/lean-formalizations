import ConformalDimension.Radial.FreshStartLyapunov

/-!
# Fresh start (blueprint B, §B3): exponential moments of durations (Lemma B3.6, constant K3), fresh-start form

Setting: `V ~ driftBMLaw a 0`, `a > 0`, `ξ > 0`, `y > 0`, `τ(ℓ) = fwdTau ξ y V ℓ`.

* `driftBMLaw_exists_lt_window_le`: `P(min_{[T−1,T]} V < h) ≤ e^{a h/2 − 3a²(T−1)/8}` (`T ≥ 1`): weak Doob (B3.2) for
  `M^{−a/2}` (whose rate is `c_{−a/2} = −3a²/8`) **[CHANGED w.r.t. the blueprint: one Doob bound instead of the
  splitting at `V_{T−1}` and the Gaussian tail; same exponential decay in `T`]**;
* `driftBMLaw_lt_fwdTau_le`: for `T ≥ T₀ = 1 + 2 h₊/a`, `h = ξ⁻¹ log x(ℓ)`: `P(τ(ℓ) > T) ≤ e^{−a²(T−1)/8}`;
* **Lemma B3.6 (fresh start)** `lintegral_exp_fwdTau_le`: for `0 < c ≤ a²/16` (the blueprint's range is
  `c ≤ a²/64`), `ℓ ≥ 0`: `E e^{c τ(ℓ)} ≤ K₃ e^{2cℓ/a} (1 + (ξ² y)^{−2c/(ξa)})`, `K₃ = e^c (1 + e^{a²/8})` (`durK3`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace ConformalDimension.Radial

open LBMHigherDim LBMHigherDim.DMS

/-- `K₃ = e^c (1 + e^{a²/8})`. -/
noncomputable def durK3 (a c : ℝ) : ℝ := Real.exp c * (1 + Real.exp (a ^ 2 / 8))

theorem one_le_durK3 (a : ℝ) {c : ℝ} (hc : 0 ≤ c) : 1 ≤ durK3 a c := by
  unfold durK3
  have h1 : 1 ≤ Real.exp c := Real.one_le_exp hc
  have h2 : 0 < Real.exp (a ^ 2 / 8) := Real.exp_pos _
  nlinarith

/-- Pathwise: if `A_T < x` (`x > 0`, `T ≥ 1`), then `V_s < ξ⁻¹ log x` for some `s ∈ [T − 1, T]`. -/
theorem exists_lt_of_fwdA_lt {ξ : ℝ} (hξ : 0 < ξ) (V : C(ℝ≥0, ℝ)) {T x : ℝ} (hT : 1 ≤ T) (hx : 0 < x)
    (h : fwdA ξ V T < x) : ∃ s : ℝ≥0, T - 1 ≤ s ∧ (s : ℝ) ≤ T ∧ V s < ξ⁻¹ * Real.log x := by
  by_contra hcon
  push Not at hcon
  have h1 := fwdA_sub ξ V (T - 1) T
  have h2 : ∫ _ in (T - 1)..T, Real.exp (ξ * (ξ⁻¹ * Real.log x)) ≤
      ∫ r in (T - 1)..T, Real.exp (ξ * V r.toNNReal) := by
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      ((continuous_expFwd ξ V).intervalIntegrable _ _) fun r hr => ?_
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hξ.le)
    have hr0 : 0 ≤ r := by linarith [hr.1]
    exact hcon r.toNNReal (by rw [Real.coe_toNNReal _ hr0]; exact hr.1) (by rw [Real.coe_toNNReal _ hr0]; exact hr.2)
  have e : Real.exp (ξ * (ξ⁻¹ * Real.log x)) = x := by
    rw [← mul_assoc, mul_inv_cancel₀ hξ.ne', one_mul, Real.exp_log hx]
  rw [e] at h2
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel, one_mul] at h2
  have h3 := fwdA_nonneg ξ V (by linarith : (0 : ℝ) ≤ T - 1)
  linarith

/-- `P(∃ s ∈ [T−1, T], V_s < h) ≤ e^{a h/2 − 3a²(T−1)/8}` (`a ≥ 0`, `T ≥ 1`). -/
theorem driftBMLaw_exists_lt_window_le {a : ℝ} (ha : 0 ≤ a) {T : ℝ} (hT : 1 ≤ T) (h : ℝ) :
    driftBMLaw a 0 {V | ∃ s : ℝ≥0, T - 1 ≤ s ∧ (s : ℝ) ≤ T ∧ V s < h} ≤
      ENNReal.ofReal (Real.exp (a * h / 2 - 3 * a ^ 2 * (T - 1) / 8)) := by
  set C := Real.exp (-(a * h / 2) + 3 * a ^ 2 * (T - 1) / 8)
  have hC : 0 < C := Real.exp_pos _
  have hD := measure_exists_ge_le_integral_div (martingale_expMart a (-(a / 2))) continuous_expMart
    (fun t V => (expMart_pos t V).le) T.toNNReal hC
  rw [integral_expMart, one_div, ← Real.exp_neg] at hD
  refine (measure_mono ?_).trans (hD.trans_eq ?_)
  · rintro V ⟨s, hs1, hs2, hsV⟩
    refine ⟨s, Real.le_toNNReal_iff_coe_le (by linarith) |>.2 hs2, ?_⟩
    unfold expMart expRate
    refine Real.exp_le_exp.2 ?_
    nlinarith
  · congr 2
    ring

/-- **Tail of `τ(ℓ)`**: for `ℓ > 0` and `T ≥ T₀ = 1 + 2 h₊/a` (`h = ξ⁻¹ log x(ℓ)`),
`P(τ(ℓ) > T) ≤ e^{−a²(T−1)/8}`. -/
theorem driftBMLaw_lt_fwdTau_le {a ξ y : ℝ} (ha : 0 < a) (hξ : 0 < ξ) (hy : 0 < y) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {T : ℝ} (hT : 1 + 2 * max (ξ⁻¹ * Real.log (levelX ξ y ℓ)) 0 / a ≤ T) :
    driftBMLaw a 0 {V | T < fwdTau ξ y V ℓ} ≤ ENNReal.ofReal (Real.exp (-(a ^ 2 * (T - 1) / 8))) := by
  set x := levelX ξ y ℓ
  set h := ξ⁻¹ * Real.log x
  have hx : 0 < x := levelX_pos hξ hy hℓ
  have hm : 0 ≤ max h 0 := le_max_right _ _
  have hT1 : 1 ≤ T := le_trans (le_add_of_nonneg_right (by positivity)) hT
  have hsub : {V : C(ℝ≥0, ℝ) | T < fwdTau ξ y V ℓ} ⊆ {V | ∃ s : ℝ≥0, T - 1 ≤ s ∧ (s : ℝ) ≤ T ∧ V s < h} := by
    intro V hV
    have hnot : ¬ (Real.exp (ξ * ℓ) - 1 ≤ ξ ^ 2 * y * fwdA ξ V T) := fun hC =>
      (fwdTau_le_of_hit (by linarith) hC).not_gt hV
    push Not at hnot
    have hA : fwdA ξ V T < x := by
      simp only [x, levelX]
      rw [lt_div_iff₀ (by positivity)]
      linarith [mul_comm (fwdA ξ V T) (ξ ^ 2 * y)]
    exact exists_lt_of_fwdA_lt hξ V hT1 hx hA
  refine (measure_mono hsub).trans ((driftBMLaw_exists_lt_window_le ha.le hT1 h).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)))
  have h1 : h ≤ a * (T - 1) / 2 := by
    have : 2 * max h 0 / a ≤ T - 1 := by linarith
    rw [div_le_iff₀ ha] at this
    nlinarith [le_max_left h 0]
  nlinarith

/-- `ofReal (e^{cτ}) = 1 + ofReal (∫_0^τ c e^{ct} dt)` for `c, τ ≥ 0`. -/
theorem ofReal_exp_eq_one_add {c τ : ℝ} (hc : 0 ≤ c) (hτ : 0 ≤ τ) :
    ENNReal.ofReal (Real.exp (c * τ)) = 1 + ENNReal.ofReal (∫ t in (0 : ℝ)..τ, c * Real.exp (c * t)) := by
  have h := mul_integral_exp_mul_sub c 0 τ
  simp only [sub_zero] at h
  rw [intervalIntegral.integral_const_mul, h, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (by linarith [Real.one_le_exp (mul_nonneg hc hτ)])]
  congr 1
  ring

/-- **Lemma B3.6 (fresh start)**: for `0 < c ≤ a²/16` and `ℓ ≥ 0`,
`E e^{c τ(ℓ)} ≤ K₃ e^{2cℓ/a} (1 + (ξ² y)^{−2c/(ξa)})`, `K₃ = e^c (1 + e^{a²/8})`. -/
theorem lintegral_exp_fwdTau_le {a ξ y : ℝ} (ha : 0 < a) (hξ : 0 < ξ) (hy : 0 < y) {c : ℝ} (hc0 : 0 < c)
    (hc : c ≤ a ^ 2 / 16) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    ∫⁻ V, ENNReal.ofReal (Real.exp (c * fwdTau ξ y V ℓ)) ∂(driftBMLaw a 0) ≤
      ENNReal.ofReal (durK3 a c * Real.exp (2 * c * ℓ / a) * (1 + (ξ ^ 2 * y) ^ (-(2 * c / (ξ * a))))) := by
  set P := driftBMLaw a 0
  set β := 2 * c / (ξ * a) with hβ
  have hK3 := one_le_durK3 a hc0.le
  have hq : 0 < ξ ^ 2 * y := by positivity
  have hRHS1 : 1 ≤ durK3 a c * Real.exp (2 * c * ℓ / a) * (1 + (ξ ^ 2 * y) ^ (-β)) := by
    have h1 : 1 ≤ Real.exp (2 * c * ℓ / a) := Real.one_le_exp (by positivity)
    have h2 : 0 ≤ (ξ ^ 2 * y) ^ (-β) := Real.rpow_nonneg hq.le _
    have h3 : 1 ≤ durK3 a c * Real.exp (2 * c * ℓ / a) := one_le_mul_of_one_le_of_one_le hK3 h1
    nlinarith
  rcases eq_or_lt_of_le hℓ with h0 | hℓ'
  · -- `ℓ = 0`: `τ = 0`
    have hτ0 : ∀ V : C(ℝ≥0, ℝ), fwdTau ξ y V ℓ = 0 := fun V =>
      le_antisymm (fwdTau_le_of_hit le_rfl (by rw [← h0, fwdA_zero]; simp)) fwdTau_nonneg
    simp only [hτ0, mul_zero, Real.exp_zero, ENNReal.ofReal_one, lintegral_const, measure_univ, mul_one]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hRHS1
  set x := levelX ξ y ℓ
  set h := ξ⁻¹ * Real.log x
  set T₀ := 1 + 2 * max h 0 / a
  have hx : 0 < x := levelX_pos hξ hy hℓ'
  have hT₀ : 1 ≤ T₀ := le_add_of_nonneg_right (by positivity)
  -- layer cake
  have hlc := lintegral_comp_eq_lintegral_meas_lt_mul P (f := fun V => fwdTau ξ y V ℓ)
    (g := fun t => c * Real.exp (c * t)) (ae_of_all _ fun V => fwdTau_nonneg)
    (measurable_fwdTau ξ y ℓ).aemeasurable
    (fun t _ => (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)
    (ae_of_all _ fun t => by positivity)
  have hsplit : ∫⁻ V, ENNReal.ofReal (Real.exp (c * fwdTau ξ y V ℓ)) ∂P =
      1 + ∫⁻ t in Ioi 0, P {V | t < fwdTau ξ y V ℓ} * ENNReal.ofReal (c * Real.exp (c * t)) := by
    simp_rw [ofReal_exp_eq_one_add hc0.le fwdTau_nonneg]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, hlc]
  rw [hsplit, ← Ioc_union_Ioi_eq_Ioi (zero_le_one.trans hT₀), lintegral_union measurableSet_Ioi
    (Ioc_disjoint_Ioi le_rfl)]
  -- the part `(0, T₀]`
  have hI1 : ∫⁻ t in Ioc 0 T₀, P {V | t < fwdTau ξ y V ℓ} * ENNReal.ofReal (c * Real.exp (c * t)) ≤
      ENNReal.ofReal (Real.exp (c * T₀) - 1) := by
    have hcont : Continuous fun t : ℝ => c * Real.exp (c * t) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    calc ∫⁻ t in Ioc 0 T₀, P {V | t < fwdTau ξ y V ℓ} * ENNReal.ofReal (c * Real.exp (c * t))
        ≤ ∫⁻ t in Ioc 0 T₀, ENNReal.ofReal (c * Real.exp (c * t)) := by
          refine lintegral_mono fun t => ?_
          calc P {V | t < fwdTau ξ y V ℓ} * ENNReal.ofReal (c * Real.exp (c * t))
              ≤ 1 * ENNReal.ofReal (c * Real.exp (c * t)) := by gcongr; exact prob_le_one
            _ = _ := one_mul _
      _ = ENNReal.ofReal (∫ t in (0 : ℝ)..T₀, c * Real.exp (c * t)) := by
          rw [intervalIntegral.integral_of_le (by linarith), ofReal_integral_eq_lintegral_ofReal
            (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self) (ae_of_all _ fun t => by positivity)]
      _ = ENNReal.ofReal (Real.exp (c * T₀) - 1) := by
          rw [intervalIntegral.integral_const_mul]
          have := mul_integral_exp_mul_sub c 0 T₀
          simp only [sub_zero] at this
          rw [this]
  -- the part `(T₀, ∞)`
  have hI2 : ∫⁻ t in Ioi T₀, P {V | t < fwdTau ξ y V ℓ} * ENNReal.ofReal (c * Real.exp (c * t)) ≤
      ENNReal.ofReal (Real.exp (a ^ 2 / 8)) := by
    have hpt : ∀ t ∈ Ioi T₀, P {V | t < fwdTau ξ y V ℓ} * ENNReal.ofReal (c * Real.exp (c * t)) ≤
        ENNReal.ofReal (c * Real.exp (a ^ 2 / 8) * Real.exp (-c * t)) := by
      intro t ht
      have ht' : T₀ ≤ t := le_of_lt ht
      refine (mul_le_mul' (driftBMLaw_lt_fwdTau_le ha hξ hy hℓ' ht') le_rfl).trans ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have ht0 : 0 ≤ t := by linarith
      have : Real.exp (-(a ^ 2 * (t - 1) / 8)) * (c * Real.exp (c * t)) =
          c * Real.exp (-(a ^ 2 * (t - 1) / 8) + c * t) := by rw [Real.exp_add]; ring
      rw [this, mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hc0.le
    refine (setLIntegral_mono' measurableSet_Ioi hpt).trans ?_
    calc ∫⁻ t in Ioi T₀, ENNReal.ofReal (c * Real.exp (a ^ 2 / 8) * Real.exp (-c * t))
        ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal (c * Real.exp (a ^ 2 / 8) * Real.exp (-c * t)) :=
          lintegral_mono_set (Ioi_subset_Ioi (by linarith))
      _ = ENNReal.ofReal (∫ t in Ioi 0, c * Real.exp (a ^ 2 / 8) * Real.exp (-c * t)) := by
          rw [ofReal_integral_eq_lintegral_ofReal ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hc0) 0).const_mul _)
            (ae_of_all _ fun t => by positivity)]
      _ = ENNReal.ofReal (Real.exp (a ^ 2 / 8)) := by
          rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hc0)]
          congr 1
          field_simp
          simp
  -- the algebra
  have hexpT₀ : Real.exp (c * T₀) ≤ Real.exp c * (1 + Real.exp (2 * c * ℓ / a) * (ξ ^ 2 * y) ^ (-β)) := by
    have e1 : Real.exp (c * T₀) = Real.exp c * Real.exp (2 * c * max h 0 / a) := by
      rw [← Real.exp_add]; congr 1; simp only [T₀]; ring
    rw [e1]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have hxβ : Real.exp (2 * c * h / a) = x ^ β := by
      rw [Real.rpow_def_of_pos hx]; congr 1; simp only [h, hβ]; field_simp
    have hxle : x ^ β ≤ Real.exp (2 * c * ℓ / a) * (ξ ^ 2 * y) ^ (-β) := by
      have hxle' : x ≤ Real.exp (ξ * ℓ) / (ξ ^ 2 * y) := by
        simp only [x, levelX]
        exact div_le_div_of_nonneg_right (by linarith) hq.le
      have hβ0 : 0 ≤ β := by positivity
      calc x ^ β ≤ (Real.exp (ξ * ℓ) / (ξ ^ 2 * y)) ^ β := Real.rpow_le_rpow hx.le hxle' hβ0
        _ = Real.exp (2 * c * ℓ / a) * (ξ ^ 2 * y) ^ (-β) := by
            rw [Real.div_rpow (Real.exp_pos _).le hq.le, ← Real.exp_mul, Real.rpow_neg hq.le, div_eq_mul_inv]
            congr 2
            simp only [hβ]; field_simp
    rcases le_total h 0 with hh | hh
    · rw [max_eq_right hh, mul_zero, zero_div, Real.exp_zero]
      have : 0 ≤ Real.exp (2 * c * ℓ / a) * (ξ ^ 2 * y) ^ (-β) :=
        mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hq.le _)
      linarith
    · rw [max_eq_left hh, hxβ]
      linarith
  calc 1 + ((∫⁻ t in Ioc 0 T₀, P {V | t < fwdTau ξ y V ℓ} * ENNReal.ofReal (c * Real.exp (c * t))) +
        ∫⁻ t in Ioi T₀, P {V | t < fwdTau ξ y V ℓ} * ENNReal.ofReal (c * Real.exp (c * t)))
      ≤ 1 + (ENNReal.ofReal (Real.exp (c * T₀) - 1) + ENNReal.ofReal (Real.exp (a ^ 2 / 8))) := by
        gcongr
    _ = ENNReal.ofReal (Real.exp (c * T₀) + Real.exp (a ^ 2 / 8)) := by
        have h1 : 0 ≤ Real.exp (c * T₀) - 1 := by linarith [Real.one_le_exp (by positivity : 0 ≤ c * T₀)]
        rw [← ENNReal.ofReal_add h1 (Real.exp_pos _).le, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one (by positivity)]
        congr 1
        ring
    _ ≤ ENNReal.ofReal (durK3 a c * Real.exp (2 * c * ℓ / a) * (1 + (ξ ^ 2 * y) ^ (-β))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        unfold durK3
        have h1 : 1 ≤ Real.exp (2 * c * ℓ / a) := Real.one_le_exp (by positivity)
        have h2 : 0 ≤ (ξ ^ 2 * y) ^ (-β) := Real.rpow_nonneg hq.le _
        have h3 : 0 < Real.exp c := Real.exp_pos _
        have h4 : 0 < Real.exp (a ^ 2 / 8) := Real.exp_pos _
        have h5 : 1 ≤ Real.exp c := Real.one_le_exp hc0.le
        set E := Real.exp (2 * c * ℓ / a)
        set q := (ξ ^ 2 * y) ^ (-β)
        have k1 : 1 + E * q ≤ E * (1 + q) := by nlinarith
        have k2 : Real.exp c * (1 + E * q) ≤ Real.exp c * (E * (1 + q)) := mul_le_mul_of_nonneg_left k1 h3.le
        have k3 : 1 ≤ Real.exp c * (E * (1 + q)) := by
          have : 1 ≤ E * (1 + q) := by nlinarith
          nlinarith
        have k4 : Real.exp (a ^ 2 / 8) ≤ Real.exp (a ^ 2 / 8) * (Real.exp c * (E * (1 + q))) := by
          nlinarith
        have e : Real.exp c * (1 + Real.exp (a ^ 2 / 8)) * E * (1 + q) =
            Real.exp c * (E * (1 + q)) + Real.exp (a ^ 2 / 8) * (Real.exp c * (E * (1 + q))) := by ring
        rw [e]
        linarith

end ConformalDimension.Radial
