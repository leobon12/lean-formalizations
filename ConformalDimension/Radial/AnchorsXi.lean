import ConformalDimension.Radial.AnchorsMarkov

/-!
# Adaptive radial anchors (blueprint B, §B7): the radial functional `Ξ`

* `radialXi w t = Ξ_t = Σ_{l≥0} e^{−l} osc_{[t+l, t+l+1]} w` (blueprint B6.1/B7.1), and its `ℝ≥0∞` version `xiE`
  (`radialXi = xiE.toReal`); joint measurability; `xiE` is finite on `Ω_good` (linear growth of the path).
* Shift and stopping: `Ξ` at a time `s ≥ 0` is `Ξ_0` of the increments after `s` (`xiE_extF_realShift`); stopping the
  path does not increase `Ξ` (`xiE_extF_stopAt_le`).
* `lintegral_exp_xiE_lt_top`: `E exp(β Ξ_0(V)) < ∞` for every `β ≥ 0` under `driftBMLaw a 0` (Jensen over the
  weights `(1 − e^{−1}) e^{−l}`, stationarity of the windows, exponential moments of the unit-window oscillation).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace ConformalDimension.Radial

open LBMHigherDim LBMHigherDim.DMS HigherDimLQGMetric GMCTilings

/-- **`Ξ_t = Σ_{l≥0} e^{−l} osc_{[t+l, t+l+1]} w`** (blueprint B6.1, B7.1). -/
noncomputable def radialXi (w : C(ℝ, ℝ)) (t : ℝ) : ℝ :=
  ∑' l : ℕ, Real.exp (-(l : ℝ)) * oscR w (t + l) (t + l + 1)

/-- `Ξ_t` as a series in `ℝ≥0∞`. -/
noncomputable def xiE (w : C(ℝ, ℝ)) (t : ℝ) : ℝ≥0∞ :=
  ∑' l : ℕ, ENNReal.ofReal (Real.exp (-(l : ℝ)) * oscR w (t + l) (t + l + 1))

theorem radialXi_eq_toReal (w : C(ℝ, ℝ)) (t : ℝ) : radialXi w t = (xiE w t).toReal := by
  rw [xiE, ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
  refine tsum_congr fun l => ?_
  rw [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (oscR_nonneg _ _ _))]

theorem radialXi_nonneg (w : C(ℝ, ℝ)) (t : ℝ) : 0 ≤ radialXi w t := by
  rw [radialXi_eq_toReal]; exact ENNReal.toReal_nonneg

theorem measurable_xiE_uncurry : Measurable fun q : C(ℝ, ℝ) × ℝ => xiE q.1 q.2 := by
  refine Measurable.tsum fun l => ENNReal.measurable_ofReal.comp (measurable_const.mul ?_)
  exact measurable_oscR.comp (f := fun q : C(ℝ, ℝ) × ℝ => ((q.1, q.2 + l, q.2 + l + 1) : C(ℝ, ℝ) × ℝ × ℝ))
    (measurable_fst.prodMk ((measurable_snd.add measurable_const).prodMk
      ((measurable_snd.add measurable_const).add measurable_const)))

theorem measurable_radialXi_uncurry : Measurable fun q : C(ℝ, ℝ) × ℝ => radialXi q.1 q.2 := by
  simp_rw [radialXi_eq_toReal]
  exact ENNReal.measurable_toReal.comp measurable_xiE_uncurry

/-- On `Ω_good`, `Ξ_t < ∞` for every `t`. -/
theorem xiE_lt_top {d : ℕ} {a : ℝ} (ha : 0 < a) {ω : envSpace d} (hω : ω ∈ goodSet d a) (t : ℝ) :
    xiE ω.1 t < ∞ := by
  obtain ⟨C, hC0, hC⟩ := exists_drift_bound ha hω
  set A := a * (|t| + 2) + 2 * C
  have hosc : ∀ l : ℕ, oscR ω.1 (t + l) (t + l + 1) ≤ A + a * l := fun l => by
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    refine oscR_le (by positivity) fun s hs s' hs' => ?_
    have h1 := hC s
    have h2 := hC s'
    have hs1 : |s| ≤ |t| + l + 1 := abs_le.2 ⟨by linarith [neg_abs_le t, hs.1], by linarith [le_abs_self t, hs.2]⟩
    have hs1' : |s'| ≤ |t| + l + 1 :=
      abs_le.2 ⟨by linarith [neg_abs_le t, hs'.1], by linarith [le_abs_self t, hs'.2]⟩
    have hss : |s - s'| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2]
    calc |ω.1 s - ω.1 s'| = |(ω.1 s - a * s) - (ω.1 s' - a * s') + a * (s - s')| := by congr 1; ring
      _ ≤ |(ω.1 s - a * s) - (ω.1 s' - a * s')| + |a * (s - s')| := abs_add_le _ _
      _ ≤ (|ω.1 s - a * s| + |ω.1 s' - a * s'|) + a * |s - s'| := by
          rw [abs_mul, abs_of_pos ha]; exact add_le_add (abs_sub _ _) le_rfl
      _ ≤ (a / 2 * |s| + C) + (a / 2 * |s'| + C) + a * 1 := by gcongr
      _ ≤ A + a * l := by simp only [A]; nlinarith
  have hsum : Summable fun l : ℕ => Real.exp (-(l : ℝ)) * (A + a * l) := by
    have h1 : Summable fun l : ℕ => Real.exp (-(l : ℝ)) := by
      simpa using Real.summable_exp_nat_mul_iff.2 (by norm_num : (-1 : ℝ) < 0)
    have h2 : Summable fun l : ℕ => (l : ℝ) ^ 1 * Real.exp (-1 * l) := Real.summable_pow_mul_exp_neg_nat_mul 1 one_pos
    refine ((h1.mul_left A).add (h2.mul_left a)).congr fun l => ?_
    simp only [pow_one, neg_mul, one_mul]; ring
  calc xiE ω.1 t ≤ ∑' l : ℕ, ENNReal.ofReal (Real.exp (-(l : ℝ)) * (A + a * l)) :=
        ENNReal.tsum_le_tsum fun l => ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (hosc l) (Real.exp_pos _).le)
    _ = ENNReal.ofReal (∑' l : ℕ, Real.exp (-(l : ℝ)) * (A + a * l)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun l => mul_nonneg (Real.exp_pos _).le (by positivity)) hsum).symm
    _ < ∞ := ENNReal.ofReal_lt_top

/-- On `[0, ∞)`, `Ξ` of a two-sided path is `Ξ` of its forward path. -/
theorem xiE_extF_fwdPath (w : C(ℝ, ℝ)) {t : ℝ} (ht : 0 ≤ t) : xiE (extF (fwdPath w)) t = xiE w t := by
  unfold xiE
  refine tsum_congr fun l => ?_
  rw [oscR_extF_fwdPath w (by positivity)]

/-- `Ξ_s(V) = Ξ_0(V(s + ·) − V(s))`. -/
theorem xiE_extF_realShift (s : ℝ≥0) (V : C(ℝ≥0, ℝ)) : xiE (extF (realShift s V)) 0 = xiE (extF V) s := by
  unfold xiE
  refine tsum_congr fun l => ?_
  rw [oscR_extF_realShift s V (by positivity)]
  congr 3 <;> ring

/-- Stopping the forward path does not increase `Ξ` on `[0, ∞)`. -/
theorem xiE_extF_stopAt_le (s : ℝ≥0) (V : C(ℝ≥0, ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    xiE (extF (stopAt s V)) t ≤ xiE (extF V) t :=
  ENNReal.tsum_le_tsum fun l => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (oscR_extF_stopAt_le s V (by positivity)) (Real.exp_pos _).le)

/-! ### Exponential moments of `Ξ_0` -/

/-- Jensen with a defect: for `p ≥ 0` with `Σ_{l<L} p_l ≤ 1`, `exp(Σ p_l y_l) ≤ 1 + Σ p_l e^{y_l}`. -/
theorem exp_sum_le_one_add (L : ℕ) {p y : ℕ → ℝ} (hp : ∀ l, 0 ≤ p l) (hP : ∑ l ∈ Finset.range L, p l ≤ 1) :
    Real.exp (∑ l ∈ Finset.range L, p l * y l) ≤ 1 + ∑ l ∈ Finset.range L, p l * Real.exp (y l) := by
  set P := ∑ l ∈ Finset.range L, p l with hPdef
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun l _ => hp l
  rcases eq_or_lt_of_le hP0 with h0 | hpos
  · have hz : ∀ l ∈ Finset.range L, p l = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun l _ => hp l).1 h0.symm
    have e1 : ∑ l ∈ Finset.range L, p l * y l = 0 :=
      Finset.sum_eq_zero fun l hl => by rw [hz l hl, zero_mul]
    have e2 : ∑ l ∈ Finset.range L, p l * Real.exp (y l) = 0 :=
      Finset.sum_eq_zero fun l hl => by rw [hz l hl, zero_mul]
    rw [e1, e2, Real.exp_zero, add_zero]
  · set z := ∑ l ∈ Finset.range L, p l / P * y l
    have hJ : Real.exp z ≤ ∑ l ∈ Finset.range L, p l / P * Real.exp (y l) := by
      have h := convexOn_exp.map_sum_le (t := Finset.range L) (w := fun l => p l / P) (p := y)
        (fun l _ => div_nonneg (hp l) hpos.le) (by rw [← Finset.sum_div, div_self hpos.ne'])
        (fun _ _ => mem_univ _)
      simpa only [smul_eq_mul] using h
    have h2 : Real.exp ((1 - P) * 0 + P * z) ≤ (1 - P) * Real.exp 0 + P * Real.exp z := by
      have h := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ z) (by linarith : (0 : ℝ) ≤ 1 - P) hP0 (by ring)
      simpa only [smul_eq_mul] using h
    have e1 : ∑ l ∈ Finset.range L, p l * y l = P * z := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by field_simp
    have e2 : ∑ l ∈ Finset.range L, p l * Real.exp (y l) = P * ∑ l ∈ Finset.range L, p l / P * Real.exp (y l) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by field_simp
    rw [e1, e2]
    rw [mul_zero, zero_add, Real.exp_zero, mul_one] at h2
    nlinarith [mul_le_mul_of_nonneg_left hJ hP0]

/-- **`E exp(β Ξ_0(V)) < ∞`** for every `β ≥ 0`, `V ~ driftBMLaw a 0` (`a ≥ 0`). -/
theorem lintegral_exp_xiE_lt_top {a : ℝ} (ha : 0 ≤ a) (β : ℝ) :
    ∫⁻ V, ENNReal.ofReal (Real.exp (β * (xiE (extF V) 0).toReal)) ∂(driftBMLaw a 0) < ∞ := by
  set q : ℝ := 1 - Real.exp (-1)
  have hq : 0 < q := by simp only [q]; have := Real.exp_lt_one_iff.2 (by norm_num : (-1 : ℝ) < 0); linarith
  set β' : ℝ := β / q
  set p : ℕ → ℝ := fun l => q * Real.exp (-(l : ℝ))
  have hp : ∀ l, 0 ≤ p l := fun l => by positivity
  have hP : ∀ L, ∑ l ∈ Finset.range L, p l ≤ 1 := fun L => by
    have hgeo : ∑ l ∈ Finset.range L, Real.exp (-(l : ℝ)) = ∑ l ∈ Finset.range L, Real.exp (-1) ^ l :=
      Finset.sum_congr rfl fun l _ => by rw [← Real.exp_nat_mul]; ring_nf
    have hr : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    have hr0 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
    rw [← Finset.mul_sum, hgeo, geom_sum_eq hr.ne, div_eq_mul_inv]
    have : (Real.exp (-1) - 1)⁻¹ = -q⁻¹ := by simp only [q]; rw [← neg_sub, inv_neg]
    rw [this]
    have hpow : 0 ≤ Real.exp (-1) ^ L := pow_nonneg hr0 L
    field_simp
    nlinarith [pow_le_one₀ hr0 hr.le (n := L)]
  -- pointwise bound
  have hpt : ∀ V : C(ℝ≥0, ℝ), ENNReal.ofReal (Real.exp (β * (xiE (extF V) 0).toReal)) ≤
      1 + ∑' l : ℕ, ENNReal.ofReal (p l) * ENNReal.ofReal (Real.exp (β' * winOsc V l)) := by
    intro V
    set R := 1 + ∑' l : ℕ, ENNReal.ofReal (p l) * ENNReal.ofReal (Real.exp (β' * winOsc V l))
    have hterm : ∀ l : ℕ, oscR (extF V) (0 + l) (0 + l + 1) = winOsc V l := fun l => by
      rw [winOsc, zero_add]
    rcases eq_or_ne (xiE (extF V) 0) ∞ with htop | hfin
    · rw [htop, ENNReal.toReal_top, mul_zero, Real.exp_zero, ENNReal.ofReal_one]
      exact le_add_of_nonneg_right bot_le
    -- the real series converges
    have hsumm : Summable fun l : ℕ => Real.exp (-(l : ℝ)) * winOsc V l := by
      have h := ENNReal.summable_toReal (f := fun l : ℕ =>
        ENNReal.ofReal (Real.exp (-(l : ℝ)) * oscR (extF V) (0 + l) (0 + l + 1))) hfin
      refine h.congr fun l => ?_
      rw [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (oscR_nonneg _ _ _)), hterm]
    have hx : (xiE (extF V) 0).toReal = ∑' l : ℕ, Real.exp (-(l : ℝ)) * winOsc V l := by
      rw [← radialXi_eq_toReal, radialXi]
      exact tsum_congr fun l => by rw [hterm]
    rw [hx]
    have hlim : Tendsto (fun L => ENNReal.ofReal (Real.exp (β * ∑ l ∈ Finset.range L,
        Real.exp (-(l : ℝ)) * winOsc V l))) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (β * ∑' l : ℕ, Real.exp (-(l : ℝ)) * winOsc V l)))) := by
      refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
      exact (Real.continuous_exp.tendsto _).comp (hsumm.hasSum.tendsto_sum_nat.const_mul β)
    refine le_of_tendsto' hlim fun L => ?_
    have e : β * ∑ l ∈ Finset.range L, Real.exp (-(l : ℝ)) * winOsc V l =
        ∑ l ∈ Finset.range L, p l * (β' * winOsc V l) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [p, β']
      field_simp
    rw [e]
    calc ENNReal.ofReal (Real.exp (∑ l ∈ Finset.range L, p l * (β' * winOsc V l)))
        ≤ ENNReal.ofReal (1 + ∑ l ∈ Finset.range L, p l * Real.exp (β' * winOsc V l)) :=
          ENNReal.ofReal_le_ofReal (exp_sum_le_one_add L hp (hP L))
      _ = 1 + ∑ l ∈ Finset.range L, ENNReal.ofReal (p l) * ENNReal.ofReal (Real.exp (β' * winOsc V l)) := by
          rw [ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg fun l _ => by positivity), ENNReal.ofReal_one,
            ENNReal.ofReal_sum_of_nonneg fun l _ => by positivity]
          congr 1
          exact Finset.sum_congr rfl fun l _ => ENNReal.ofReal_mul (hp l)
      _ ≤ R := add_le_add le_rfl (ENNReal.sum_le_tsum _)
  refine (lintegral_mono hpt).trans_lt ?_
  have hm : ∀ l : ℕ, Measurable fun V : C(ℝ≥0, ℝ) => ENNReal.ofReal (p l) *
      ENNReal.ofReal (Real.exp (β' * winOsc V l)) := fun l =>
    measurable_const.mul (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (measurable_winOsc _))))
  have hstat : ∀ l : ℕ, ∫⁻ V, ENNReal.ofReal (Real.exp (β' * winOsc V l)) ∂(driftBMLaw a 0) =
      ∫⁻ V, ENNReal.ofReal (Real.exp (β' * winOsc V 0)) ∂(driftBMLaw a 0) := fun l => by
    have h := lintegral_comp_realShift_driftBMLaw a (l : ℝ≥0)
      (F := fun V => ENNReal.ofReal (Real.exp (β' * winOsc V 0)))
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul (measurable_winOsc _))))
    rw [← h]
    refine lintegral_congr fun V => ?_
    rw [winOsc_realShift _ V le_rfl, add_zero, NNReal.coe_natCast]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul,
    lintegral_tsum fun l => (hm l).aemeasurable]
  have hterm : ∀ l : ℕ, ∫⁻ V, ENNReal.ofReal (p l) * ENNReal.ofReal (Real.exp (β' * winOsc V l)) ∂(driftBMLaw a 0) =
      ENNReal.ofReal (p l) * ∫⁻ V, ENNReal.ofReal (Real.exp (β' * winOsc V 0)) ∂(driftBMLaw a 0) := fun l => by
    rw [lintegral_const_mul (f := fun V : C(ℝ≥0, ℝ) => ENNReal.ofReal (Real.exp (β' * winOsc V l))) _
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul (measurable_winOsc _)))),
      hstat l]
  rw [tsum_congr hterm, ENNReal.tsum_mul_right]
  refine ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.mul_lt_top ?_ (lintegral_exp_mul_winOsc_lt_top ha β')⟩
  calc ∑' l : ℕ, ENNReal.ofReal (p l) ≤ ∑' l : ℕ, ENNReal.ofReal (Real.exp (-1)) ^ l := by
        refine ENNReal.tsum_le_tsum fun l => ?_
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
        refine ENNReal.ofReal_le_ofReal ?_
        have : q ≤ 1 := by simp only [q]; linarith [Real.exp_pos (-1)]
        calc p l = q * Real.exp (-(l : ℝ)) := rfl
          _ ≤ 1 * Real.exp (-(l : ℝ)) := mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
          _ = Real.exp (l * -1) := by ring_nf
    _ = (1 - ENNReal.ofReal (Real.exp (-1)))⁻¹ := ENNReal.tsum_geometric _
    _ < ∞ := by
        refine ENNReal.inv_lt_top.2 (tsub_pos_of_lt ?_)
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (Real.exp_lt_one_iff.2 (by norm_num))

end ConformalDimension.Radial
