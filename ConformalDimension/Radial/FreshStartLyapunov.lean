import ConformalDimension.Radial.FreshStartDecay

/-!
# Fresh start (blueprint B, §B3): Lyapunov moments (Proposition B3.4, constant K2)

Setting: `V ~ driftBMLaw a 0`, `a > 0`, `ξ > 0`, `y > 0`, `Y_g = fwdY ξ y V g`.

* `lintegral_fwdY_rpow_le_duhamel` (**Duhamel inequality**): for `κ ≥ 0`, `g ≥ 0`,
  `E Y_g^κ ≤ y^κ e^{−κξg} + κ(a + κξ/2) ∫_0^g e^{−κξ(g−w)} E[Y_w^{κ−1}] dw`;
  from optional stopping for `N^{κξ}` at `τ(g)` (B3.1(c)) and the time change `s = τ(w)` (`lintegral_fwdY_rpow`);
* `lintegral_fwdY_le`: `E Y_g ≤ y + a/ξ + 1/2`;
* **Proposition B3.4** `exists_lintegral_fwdY_rpow_le`: for every `κ ≥ 0` there is `K₂(κ) < ∞` with
  `E Y_g^κ ≤ K₂(κ) (1 + y^κ)` for all `y > 0`, `g ≥ 0` (`κ ≤ 1` by Jensen (Hölder), `κ > 1` by induction with
  `K₂(κ) = 1 + (2a/ξ + κ) K₂(κ − 1)`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace ConformalDimension.Radial

open LBMHigherDim LBMHigherDim.DMS

/-- `∫_0^g e^{−b(g−w)} dw ≤ 1/b` for `b > 0`. -/
theorem lintegral_Icc_exp_neg_le {b : ℝ} (hb : 0 < b) (g : ℝ) :
    ∫⁻ w in Icc 0 g, ENNReal.ofReal (Real.exp (-(b * (g - w)))) ≤ ENNReal.ofReal (1 / b) := by
  rcases le_or_gt 0 g with hg | hg
  · have hcont : Continuous fun w : ℝ => Real.exp (-(b * (g - w))) := by fun_prop
    rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc)
      (ae_of_all _ fun _ => (Real.exp_pos _).le), integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hg]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : ∀ w : ℝ, Real.exp (-(b * (g - w))) = Real.exp (-(b * g)) * Real.exp (b * (w - 0)) := fun w => by
      rw [← Real.exp_add]; ring_nf
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul]
    have h := mul_integral_exp_mul_sub b 0 g
    have hI : ∫ r in (0 : ℝ)..g, Real.exp (b * (r - 0)) = (Real.exp (b * (g - 0)) - 1) / b := by
      field_simp; linarith
    rw [hI, sub_zero, mul_div_assoc', mul_sub, ← Real.exp_add, mul_one]
    rw [div_le_div_iff_of_pos_right hb]
    have : 0 < Real.exp (-(b * g)) := Real.exp_pos _
    have h0 : -(b * g) + b * g = 0 := by ring
    rw [h0, Real.exp_zero]
    linarith
  · rw [Icc_eq_empty (not_le.2 hg)]
    simp

/-- **Duhamel inequality** (blueprint B, proof of Proposition B3.4). -/
theorem lintegral_fwdY_rpow_le_duhamel {a ξ y : ℝ} (ha : 0 < a) (hξ : 0 < ξ) (hy : 0 < y) {κ : ℝ}
    (hκ : 0 ≤ κ) {g : ℝ} (hg : 0 ≤ g) :
    ∫⁻ V, ENNReal.ofReal (fwdY ξ y V g ^ κ) ∂(driftBMLaw a 0) ≤
      ENNReal.ofReal (y ^ κ * Real.exp (-(κ * ξ * g))) +
        ENNReal.ofReal (κ * (a + κ * ξ / 2)) * ∫⁻ w in Icc 0 g, ENNReal.ofReal (Real.exp (-(κ * ξ * (g - w)))) *
          ∫⁻ V, ENNReal.ofReal (fwdY ξ y V w ^ (κ - 1)) ∂(driftBMLaw a 0) := by
  set P := driftBMLaw a 0
  set μ := κ * ξ with hμ
  have hc : 0 ≤ expRate a μ := by unfold expRate; positivity
  have hcξ : expRate a μ = (κ * (a + κ * ξ / 2)) * ξ := by unfold expRate; rw [hμ]; ring
  have hk : 0 ≤ κ * (a + κ * ξ / 2) := by positivity
  have hyk : 0 ≤ y ^ κ := Real.rpow_nonneg hy.le κ
  -- Step A: `Y_g^κ = y^κ e^{−κξg} e^{μ V_τ}`
  have hA : ∀ V : C(ℝ≥0, ℝ), ENNReal.ofReal (fwdY ξ y V g ^ κ) =
      ENNReal.ofReal (y ^ κ * Real.exp (-(κ * ξ * g))) *
        ENNReal.ofReal (Real.exp (μ * V (fwdTau ξ y V g).toNNReal)) := by
    intro V
    have e : fwdY ξ y V g ^ κ = y ^ κ * Real.exp (-(κ * ξ * g)) * Real.exp (μ * V (fwdTau ξ y V g).toNNReal) := by
      rw [fwdY, Real.mul_rpow hy.le (Real.exp_pos _).le, ← Real.exp_mul, mul_assoc (y ^ κ), ← Real.exp_add]
      congr 2
      rw [hμ]; ring
    rw [e, ENNReal.ofReal_mul (mul_nonneg hyk (Real.exp_pos _).le)]
  -- Step B: optional stopping for `N^μ` at `τ(g)`
  have hB0 := lintegral_exp_stopped_le a μ hc (isStoppingTime_fwdTauE hξ hy g) (ae_fwdTauE_ne_top ha hξ hy g)
  have hB : ∫⁻ V, ENNReal.ofReal (Real.exp (μ * V (fwdTau ξ y V g).toNNReal)) ∂P ≤
      1 + ENNReal.ofReal (expRate a μ) * ∫⁻ V, ENNReal.ofReal (fwdA μ V (fwdTau ξ y V g)) ∂P := by
    have e1 : ∫⁻ V, ENNReal.ofReal (Real.exp (μ * V (fwdTau ξ y V g).toNNReal)) ∂P =
        ∫⁻ V, ENNReal.ofReal (Real.exp (μ * V (fwdTauE ξ y g V).toNNReal)) ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_hitsLevel ha hξ hy] with V hV
      rw [fwdTauE_toNNReal (hV g)]
    have e2 : ∫⁻ V, ENNReal.ofReal (fwdA μ V (fwdTau ξ y V g)) ∂P =
        ∫⁻ V, ENNReal.ofReal (fwdA μ V (fwdTauE ξ y g V).toReal) ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_hitsLevel ha hξ hy] with V hV
      rw [fwdTauE_toReal (hV g)]
    rw [e1, e2]
    exact hB0
  -- Step C: the time change
  have hC : ∀ᵐ V ∂P, ENNReal.ofReal (ξ * y ^ κ) * ENNReal.ofReal (fwdA μ V (fwdTau ξ y V g)) =
      ∫⁻ w in Icc 0 g, ENNReal.ofReal (fwdY ξ y V w ^ (κ - 1) * Real.exp (κ * ξ * w)) := by
    filter_upwards [ae_hitsLevel ha hξ hy] with V hV
    rw [lintegral_fwdY_rpow hξ hy hg (hV g) κ, lintegral_Icc_exp_eq_ofReal_fwdA μ V fwdTau_nonneg]
  -- Step D: Tonelli
  have hmeasY : Measurable fun q : C(ℝ≥0, ℝ) × ℝ => fwdY ξ y q.1 q.2 := by
    have hf : Measurable fun q : C(ℝ≥0, ℝ) × ℝ => ((y, q.1, q.2) : ℝ × C(ℝ≥0, ℝ) × ℝ) :=
      measurable_const.prodMk (measurable_fst.prodMk measurable_snd)
    exact (measurable_fwdY_uncurry ξ).comp (f := fun q : C(ℝ≥0, ℝ) × ℝ => ((y, q.1, q.2) : ℝ × C(ℝ≥0, ℝ) × ℝ)) hf
  have hD : ∫⁻ V, (∫⁻ w in Icc 0 g, ENNReal.ofReal (fwdY ξ y V w ^ (κ - 1) * Real.exp (κ * ξ * w))) ∂P =
      ∫⁻ w in Icc 0 g, ENNReal.ofReal (Real.exp (κ * ξ * w)) *
        ∫⁻ V, ENNReal.ofReal (fwdY ξ y V w ^ (κ - 1)) ∂P := by
    have hm : Measurable (Function.uncurry fun (V : C(ℝ≥0, ℝ)) (w : ℝ) =>
        ENNReal.ofReal (fwdY ξ y V w ^ (κ - 1) * Real.exp (κ * ξ * w))) := by
      refine ENNReal.measurable_ofReal.comp ((hmeasY.pow_const _).mul ?_)
      exact Real.measurable_exp.comp (measurable_const.mul measurable_snd)
    rw [lintegral_lintegral_swap hm.aemeasurable]
    refine lintegral_congr fun w => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun V => ?_
    have hY : 0 ≤ fwdY ξ y V w := by unfold fwdY; positivity
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
  -- combine
  have hstep : ENNReal.ofReal (y ^ κ * Real.exp (-(κ * ξ * g))) *
      (ENNReal.ofReal (expRate a μ) * ∫⁻ V, ENNReal.ofReal (fwdA μ V (fwdTau ξ y V g)) ∂P) =
      ENNReal.ofReal (κ * (a + κ * ξ / 2)) * ∫⁻ w in Icc 0 g, ENNReal.ofReal (Real.exp (-(κ * ξ * (g - w)))) *
        ∫⁻ V, ENNReal.ofReal (fwdY ξ y V w ^ (κ - 1)) ∂P := by
    have e1 : ENNReal.ofReal (y ^ κ * Real.exp (-(κ * ξ * g))) * ENNReal.ofReal (expRate a μ) =
        ENNReal.ofReal (κ * (a + κ * ξ / 2)) * ENNReal.ofReal (Real.exp (-(κ * ξ * g))) *
          ENNReal.ofReal (ξ * y ^ κ) := by
      rw [hcξ, ← ENNReal.ofReal_mul (mul_nonneg hyk (Real.exp_pos _).le),
        ← ENNReal.ofReal_mul hk, ← ENNReal.ofReal_mul (mul_nonneg hk (Real.exp_pos _).le)]
      congr 1
      ring
    rw [← mul_assoc, e1, mul_assoc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_congr_ae hC, hD,
      mul_assoc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    refine lintegral_congr fun w => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 3
    ring
  calc ∫⁻ V, ENNReal.ofReal (fwdY ξ y V g ^ κ) ∂P
      = ENNReal.ofReal (y ^ κ * Real.exp (-(κ * ξ * g))) *
          ∫⁻ V, ENNReal.ofReal (Real.exp (μ * V (fwdTau ξ y V g).toNNReal)) ∂P := by
        simp_rw [hA]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (y ^ κ * Real.exp (-(κ * ξ * g))) *
          (1 + ENNReal.ofReal (expRate a μ) * ∫⁻ V, ENNReal.ofReal (fwdA μ V (fwdTau ξ y V g)) ∂P) := by
        gcongr
    _ = _ := by rw [mul_add, mul_one, hstep]

/-- `E Y_g ≤ y + a/ξ + 1/2` (the case `κ = 1` of the Duhamel inequality, `E Y^0 = 1`). -/
theorem lintegral_fwdY_le {a ξ y : ℝ} (ha : 0 < a) (hξ : 0 < ξ) (hy : 0 < y) {g : ℝ} (hg : 0 ≤ g) :
    ∫⁻ V, ENNReal.ofReal (fwdY ξ y V g) ∂(driftBMLaw a 0) ≤ ENNReal.ofReal (y + a / ξ + 1 / 2) := by
  have h := lintegral_fwdY_rpow_le_duhamel ha hξ hy (κ := 1) zero_le_one hg
  have e0 : ∀ w : ℝ, ∫⁻ V, ENNReal.ofReal (fwdY ξ y V w ^ ((1 : ℝ) - 1)) ∂(driftBMLaw a 0) = 1 := fun w => by
    simp
  simp only [e0, mul_one, Real.rpow_one, one_mul] at h
  refine h.trans ?_
  have h1 := lintegral_Icc_exp_neg_le hξ g
  have hg' : Real.exp (-(ξ * g)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  calc ENNReal.ofReal (y * Real.exp (-(ξ * g))) + ENNReal.ofReal (a + ξ / 2) *
        ∫⁻ w in Icc 0 g, ENNReal.ofReal (Real.exp (-(ξ * (g - w))))
      ≤ ENNReal.ofReal y + ENNReal.ofReal (a + ξ / 2) * ENNReal.ofReal (1 / ξ) := by
        gcongr
        exact mul_le_of_le_one_right hy.le hg'
    _ = ENNReal.ofReal (y + a / ξ + 1 / 2) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hy.le (by positivity)]
        congr 1
        field_simp
        ring

/-- Jensen's inequality for `x ↦ x^κ`, `0 < κ ≤ 1`, on a probability space (by Hölder). -/
theorem lintegral_rpow_le_rpow_lintegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) :
    ∫⁻ ω, f ω ^ κ ∂P ≤ (∫⁻ ω, f ω ∂P) ^ κ := by
  rcases eq_or_lt_of_le hκ1 with h1 | h1
  · simp [h1]
  have hp : 1 < 1 / κ := by rw [lt_div_iff₀ hκ0]; linarith
  have hH := Real.HolderConjugate.conjExponent hp
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq P hH (hf.pow_const κ) (aemeasurable_const (b := (1 : ℝ≥0∞)))
  have e : ∀ ω, (f ω ^ κ) ^ (1 / κ) = f ω := fun ω => by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hκ0.ne', ENNReal.rpow_one]
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ, e, one_div_one_div] at h
  exact h

theorem rpow_sub_one_le_one_add_rpow {y κ : ℝ} (hy : 0 < y) (hκ : 1 ≤ κ) : y ^ (κ - 1) ≤ 1 + y ^ κ := by
  rcases le_total y 1 with h | h
  · have h1 := Real.rpow_le_one hy.le h (by linarith : (0 : ℝ) ≤ κ - 1)
    have h2 := Real.rpow_nonneg hy.le κ
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le h (by linarith : κ - 1 ≤ κ)
    linarith

/-- Proposition B3.4 for `0 ≤ κ ≤ 1`. -/
theorem exists_lintegral_fwdY_rpow_le_of_le_one {a ξ : ℝ} (ha : 0 < a) (hξ : 0 < ξ) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ1 : κ ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y : ℝ, 0 < y → ∀ g : ℝ, 0 ≤ g →
      ∫⁻ V, ENNReal.ofReal (fwdY ξ y V g ^ κ) ∂(driftBMLaw a 0) ≤ ENNReal.ofReal (K * (1 + y ^ κ)) := by
  rcases eq_or_lt_of_le hκ0 with h0 | h0
  · refine ⟨1, zero_le_one, fun y _ g _ => ?_⟩
    rw [← h0]
    simp only [Real.rpow_zero, ENNReal.ofReal_one, lintegral_const, measure_univ, mul_one, one_mul]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · set c := a / ξ + 1 / 2
    have hc : 0 ≤ c := by positivity
    refine ⟨max 1 (c ^ κ), le_trans zero_le_one (le_max_left _ _), fun y hy g hg => ?_⟩
    have hYm : Measurable fun V : C(ℝ≥0, ℝ) => ENNReal.ofReal (fwdY ξ y V g) :=
      ENNReal.measurable_ofReal.comp (measurable_fwdY ξ y g)
    have hJ := lintegral_rpow_le_rpow_lintegral (P := driftBMLaw a 0) hYm.aemeasurable h0 hκ1
    have e : ∀ V : C(ℝ≥0, ℝ), ENNReal.ofReal (fwdY ξ y V g ^ κ) = ENNReal.ofReal (fwdY ξ y V g) ^ κ := by
      intro V
      have hY : 0 ≤ fwdY ξ y V g := by unfold fwdY; positivity
      rw [ENNReal.ofReal_rpow_of_nonneg hY h0.le]
    simp_rw [e]
    have hyc : 0 ≤ y + a / ξ + 1 / 2 := by positivity
    calc (∫⁻ V, ENNReal.ofReal (fwdY ξ y V g) ^ κ ∂(driftBMLaw a 0))
        ≤ (∫⁻ V, ENNReal.ofReal (fwdY ξ y V g) ∂(driftBMLaw a 0)) ^ κ := hJ
      _ ≤ ENNReal.ofReal (y + a / ξ + 1 / 2) ^ κ :=
          ENNReal.rpow_le_rpow (lintegral_fwdY_le ha hξ hy hg) h0.le
      _ = ENNReal.ofReal ((y + c) ^ κ) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hyc h0.le, add_assoc]
      _ ≤ ENNReal.ofReal (y ^ κ + c ^ κ) :=
          ENNReal.ofReal_le_ofReal (Real.rpow_add_le_add_rpow hy.le hc h0.le hκ1)
      _ ≤ ENNReal.ofReal (max 1 (c ^ κ) * (1 + y ^ κ)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : c ^ κ ≤ max 1 (c ^ κ) := le_max_right _ _
          have h2 : 1 ≤ max 1 (c ^ κ) := le_max_left _ _
          have h3 : 0 ≤ y ^ κ := Real.rpow_nonneg hy.le κ
          nlinarith

/-- Induction step of Proposition B3.4: from `κ − 1` to `κ` (`κ ≥ 1`), with `K₂(κ) = 1 + (2a/ξ + κ) K₂(κ − 1)`. -/
theorem lintegral_fwdY_rpow_le_step {a ξ : ℝ} (ha : 0 < a) (hξ : 0 < ξ) {κ : ℝ} (hκ : 1 ≤ κ) {K : ℝ}
    (hK : 0 ≤ K)
    (hprev : ∀ y : ℝ, 0 < y → ∀ g : ℝ, 0 ≤ g →
      ∫⁻ V, ENNReal.ofReal (fwdY ξ y V g ^ (κ - 1)) ∂(driftBMLaw a 0) ≤ ENNReal.ofReal (K * (1 + y ^ (κ - 1))))
    (y : ℝ) (hy : 0 < y) (g : ℝ) (hg : 0 ≤ g) :
    ∫⁻ V, ENNReal.ofReal (fwdY ξ y V g ^ κ) ∂(driftBMLaw a 0) ≤
      ENNReal.ofReal ((1 + (2 * a / ξ + κ) * K) * (1 + y ^ κ)) := by
  have hκ0 : 0 < κ := by linarith
  have hb : 0 < κ * ξ := mul_pos hκ0 hξ
  have hyk : 0 ≤ y ^ κ := Real.rpow_nonneg hy.le κ
  have hM : 0 ≤ 2 * K * (1 + y ^ κ) := by positivity
  have hD := lintegral_fwdY_rpow_le_duhamel ha hξ hy hκ0.le hg
  have hinner : ∀ w ∈ Icc (0 : ℝ) g, ENNReal.ofReal (Real.exp (-(κ * ξ * (g - w)))) *
      ∫⁻ V, ENNReal.ofReal (fwdY ξ y V w ^ (κ - 1)) ∂(driftBMLaw a 0) ≤
      ENNReal.ofReal (Real.exp (-(κ * ξ * (g - w)))) * ENNReal.ofReal (2 * K * (1 + y ^ κ)) := by
    intro w hw
    gcongr
    refine (hprev y hy w hw.1).trans (ENNReal.ofReal_le_ofReal ?_)
    have := rpow_sub_one_le_one_add_rpow hy hκ
    nlinarith
  have hint : ∫⁻ w in Icc 0 g, ENNReal.ofReal (Real.exp (-(κ * ξ * (g - w)))) *
      ∫⁻ V, ENNReal.ofReal (fwdY ξ y V w ^ (κ - 1)) ∂(driftBMLaw a 0) ≤
      ENNReal.ofReal (1 / (κ * ξ)) * ENNReal.ofReal (2 * K * (1 + y ^ κ)) := by
    refine (setLIntegral_mono' measurableSet_Icc hinner).trans ?_
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    gcongr
    exact lintegral_Icc_exp_neg_le hb g
  refine hD.trans ((add_le_add le_rfl (mul_le_mul' le_rfl hint)).trans ?_)
  have hg' : Real.exp (-(κ * ξ * g)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (mul_nonneg hyk (Real.exp_pos _).le) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : κ * (a + κ * ξ / 2) * (1 / (κ * ξ) * (2 * K * (1 + y ^ κ))) =
      (2 * a / ξ + κ) * K * (1 + y ^ κ) := by
    field_simp
  rw [e]
  have h1 : y ^ κ * Real.exp (-(κ * ξ * g)) ≤ y ^ κ := mul_le_of_le_one_right hyk hg'
  nlinarith

/-- **Proposition B3.4 (Lyapunov moments; K2)**: for every `κ ≥ 0` there is `K₂(κ) < ∞` such that
`E Y_g^κ ≤ K₂(κ) (1 + y^κ)` for all `y > 0` and `g ≥ 0`. -/
theorem exists_lintegral_fwdY_rpow_le {a ξ : ℝ} (ha : 0 < a) (hξ : 0 < ξ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y : ℝ, 0 < y → ∀ g : ℝ, 0 ≤ g →
      ∫⁻ V, ENNReal.ofReal (fwdY ξ y V g ^ κ) ∂(driftBMLaw a 0) ≤ ENNReal.ofReal (K * (1 + y ^ κ)) := by
  suffices h : ∀ n : ℕ, ∀ κ : ℝ, 0 ≤ κ → κ ≤ n + 1 → ∃ K : ℝ, 0 ≤ K ∧ ∀ y : ℝ, 0 < y → ∀ g : ℝ, 0 ≤ g →
      ∫⁻ V, ENNReal.ofReal (fwdY ξ y V g ^ κ) ∂(driftBMLaw a 0) ≤ ENNReal.ofReal (K * (1 + y ^ κ)) by
    obtain ⟨n, hn⟩ := exists_nat_ge κ
    exact h n κ hκ (by linarith)
  intro n
  induction n with
  | zero =>
    intro κ hκ0 hκ1
    exact exists_lintegral_fwdY_rpow_le_of_le_one ha hξ hκ0 (by simpa using hκ1)
  | succ n ih =>
    intro κ hκ0 hκn
    rcases le_or_gt κ 1 with h1 | h1
    · exact exists_lintegral_fwdY_rpow_le_of_le_one ha hξ hκ0 h1
    · obtain ⟨K, hK, hKb⟩ := ih (κ - 1) (by linarith) (by push_cast at hκn; linarith)
      exact ⟨1 + (2 * a / ξ + κ) * K, by positivity,
        lintegral_fwdY_rpow_le_step ha hξ h1.le hK hKb⟩

end ConformalDimension.Radial
