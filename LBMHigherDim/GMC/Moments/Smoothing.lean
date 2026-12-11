import LBMHigherDim.GMC.Moments.Recursion
import LBMHigherDim.GMC.Moments.Gamma

/-!
# Smoothing inequality ⇒ log-normal lower tail ⇒ all negative moments (blueprint L1B, Prop L1B.4)

`L(s) = E e^{−sY}` (`laplace`) for a random variable `Y ≥ 0` with `P(Y > 0) > 0`; `V = κ e^{W − v/2}`, `W ~ N(0, v)`,
`κ, v > 0`. If `L(s) ≤ E[L(sV)²]` for all `s ≥ 0` (the smoothing inequality), then (`negMoment_of_smoothing`):
* `P(Y = 0) = 0`;
* `L(s) ≤ C e^{−c log² s}` for `s ≥ 1`;
* `E Y^{−q} < ∞` for every `q > 0`;
and `measure_le_le_of_laplace` gives `P(Y ≤ y) ≤ e·C e^{−c log²(1/y)}` for `y ∈ (0, 1]`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace LBMHigherDim

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The Laplace transform `L(s) = E e^{−sY}`. -/
noncomputable def laplace (P : Measure Ω) (Y : Ω → ℝ) (s : ℝ) : ℝ := ∫ ω, Real.exp (-(s * Y ω)) ∂P

section Basic

variable {Y : Ω → ℝ}

theorem laplace_nonneg (s : ℝ) : 0 ≤ laplace P Y s := integral_nonneg fun _ => (Real.exp_pos _).le

theorem integrable_exp_neg_mul [IsFiniteMeasure P] (hYm : Measurable Y) (hY0 : ∀ ω, 0 ≤ Y ω) {s : ℝ}
    (hs : 0 ≤ s) : Integrable (fun ω => Real.exp (-(s * Y ω))) P :=
  Integrable.of_bound (C := 1) (Real.measurable_exp.comp (hYm.const_mul s).neg).aestronglyMeasurable
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
      exact mul_nonneg hs (hY0 ω))

theorem laplace_le_one [IsProbabilityMeasure P] (hY0 : ∀ ω, 0 ≤ Y ω) {s : ℝ} (hs : 0 ≤ s) :
    laplace P Y s ≤ 1 := by
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => (Real.exp_pos _).le)
    (integrable_const 1) (Eventually.of_forall fun ω => ?_)).trans (by simp)
  rw [Real.exp_le_one_iff, neg_nonpos]; exact mul_nonneg hs (hY0 ω)

theorem laplace_anti [IsFiniteMeasure P] (hYm : Measurable Y) (hY0 : ∀ ω, 0 ≤ Y ω) {s s' : ℝ} (hs : 0 ≤ s)
    (hss' : s ≤ s') : laplace P Y s' ≤ laplace P Y s :=
  integral_mono (integrable_exp_neg_mul hYm hY0 (hs.trans hss')) (integrable_exp_neg_mul hYm hY0 hs)
    fun ω => Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hss' (hY0 ω)))

theorem measurable_laplace [SFinite P] (hYm : Measurable Y) : Measurable (laplace P Y) := by
  have : StronglyMeasurable (fun p : ℝ × Ω => Real.exp (-(p.1 * Y p.2))) :=
    (Real.measurable_exp.comp (measurable_fst.mul (hYm.comp measurable_snd)).neg).stronglyMeasurable
  exact (this.integral_prod_right' (ν := P)).measurable

/-- `L(s) → P(Y = 0)` as `s → ∞`. -/
theorem tendsto_laplace_atTop [IsProbabilityMeasure P] (hYm : Measurable Y) (hY0 : ∀ ω, 0 ≤ Y ω) :
    Tendsto (laplace P Y) atTop (𝓝 (P.real {ω | Y ω = 0})) := by
  rw [show {ω | Y ω = 0} = Y ⁻¹' {0} from rfl, ← integral_indicator_one (hYm (measurableSet_singleton 0))]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun s => (Real.measurable_exp.comp (hYm.const_mul s).neg).aestronglyMeasurable)
    ((eventually_ge_atTop 0).mono fun s hs => Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
      exact mul_nonneg hs (hY0 ω)) (integrable_const 1) (Eventually.of_forall fun ω => ?_)
  rcases (hY0 ω).eq_or_lt with h0 | hpos
  · have : ω ∈ Y ⁻¹' {0} := by simp [← h0]
    rw [indicator_of_mem this]
    simp [← h0]
  · have : ω ∉ Y ⁻¹' {0} := by simp [hpos.ne']
    rw [indicator_of_notMem this]
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hpos))

end Basic

/-- **Gaussian left tail**: `N(0,v)((−∞, −x]) ≤ e^{−x²/(2v)}` for `x ≥ 0`, `v > 0` (Chernoff). -/
theorem gaussianReal_Iic_neg_le {v : ℝ≥0} (hv : 0 < v) {x : ℝ} (hx : 0 ≤ x) :
    (gaussianReal 0 v).real (Iic (-x)) ≤ Real.exp (-(x ^ 2 / (2 * v))) := by
  have hv' : (0 : ℝ) < v := hv
  set t : ℝ := x / v
  have ht : 0 ≤ t := div_nonneg hx hv'.le
  have hint : Integrable (fun w : ℝ => Real.exp (t * -w)) (gaussianReal 0 v) := by
    simpa [neg_mul, mul_neg] using integrable_exp_mul_gaussianReal (μ := 0) (v := v) (-t)
  have h := measure_ge_le_exp_mul_mgf (X := fun w : ℝ => -w) (μ := gaussianReal 0 v) x ht hint
  have hset : {w : ℝ | x ≤ -w} = Iic (-x) := by ext w; simp [le_neg]
  rw [hset] at h
  refine h.trans (le_of_eq ?_)
  have hm : mgf (fun w : ℝ => -w) (gaussianReal 0 v) t = Real.exp (v * t ^ 2 / 2) := by
    have := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := v)) (-t)
    simp only [mgf] at this ⊢
    simp only [mul_neg, ← neg_mul] at this ⊢
    rw [this]; ring_nf
  rw [hm, ← Real.exp_add]
  congr 1
  simp only [t]
  field_simp
  ring

/-- The smoothing inequality `L(s) ≤ E[L(sV)²]`, `V = κ e^{W − v/2}`, `W ~ N(0, v)` (blueprint L1B, (eq:L1B-smoothing)). -/
def SmoothingIneq (P : Measure Ω) (Y : Ω → ℝ) (κ : ℝ) (v : ℝ≥0) : Prop :=
  ∀ s, 0 ≤ s → laplace P Y s ≤ ∫ w, laplace P Y (s * (κ * Real.exp (w - v / 2))) ^ 2 ∂(gaussianReal 0 v)

section Main

variable [IsProbabilityMeasure P] {Y : Ω → ℝ}

theorem laplace_sq_le_one (hY0 : ∀ ω, 0 ≤ Y ω) {x : ℝ} (hx : 0 ≤ x) : laplace P Y x ^ 2 ≤ 1 := by
  have h1 := laplace_le_one (P := P) hY0 hx
  have h0 := laplace_nonneg (P := P) (Y := Y) x
  nlinarith

theorem measurable_laplace_sq_comp (hYm : Measurable Y) (s κ : ℝ) (v : ℝ≥0) :
    Measurable fun w : ℝ => laplace P Y (s * (κ * Real.exp (w - v / 2))) ^ 2 :=
  ((measurable_laplace hYm).comp (by fun_prop)).pow_const 2

/-- Prop L1B.4, first claim: `P(Y = 0) = 0`. -/
theorem measure_eq_zero_of_smoothing (hYm : Measurable Y) (hY0 : ∀ ω, 0 ≤ Y ω) (hpos : 0 < P {ω | 0 < Y ω})
    {κ : ℝ} (hκ : 0 < κ) {v : ℝ≥0} (hsm : SmoothingIneq P Y κ v) : P {ω | Y ω = 0} = 0 := by
  set ℓ := P.real {ω | Y ω = 0} with hℓ
  have hL := tendsto_laplace_atTop (P := P) hYm hY0
  have hR : Tendsto (fun s => ∫ w, laplace P Y (s * (κ * Real.exp (w - v / 2))) ^ 2 ∂(gaussianReal 0 v))
      atTop (𝓝 (∫ _w, ℓ ^ 2 ∂(gaussianReal 0 v))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun s => (measurable_laplace_sq_comp hYm s κ v).aestronglyMeasurable)
      ((eventually_ge_atTop 0).mono fun s hs => Eventually.of_forall fun w => ?_) (integrable_const 1)
      (Eventually.of_forall fun w => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact laplace_sq_le_one hY0 (mul_nonneg hs (mul_nonneg hκ.le (Real.exp_pos _).le))
    · have hV : 0 < κ * Real.exp (w - v / 2) := mul_pos hκ (Real.exp_pos _)
      exact (hL.comp (tendsto_id.atTop_mul_const hV)).pow 2
  rw [integral_const, probReal_univ, one_smul] at hR
  have hle : ℓ ≤ ℓ ^ 2 := le_of_tendsto_of_tendsto hL hR ((eventually_ge_atTop 0).mono fun s hs => hsm s hs)
  have h0 : 0 ≤ ℓ := measureReal_nonneg
  have hlt : ℓ < 1 := by
    have hsub : {ω | Y ω = 0} ⊆ {ω | 0 < Y ω}ᶜ := fun ω h => by
      simp only [mem_setOf_eq] at h; simp [h]
    have h1 : ℓ ≤ P.real {ω | 0 < Y ω}ᶜ := measureReal_mono hsub
    rw [probReal_compl_eq_one_sub (show MeasurableSet {ω | 0 < Y ω} from hYm measurableSet_Ioi)] at h1
    have h2 : 0 < P.real {ω | 0 < Y ω} := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
    linarith
  have hℓ0 : ℓ = 0 := by nlinarith
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 hℓ0

/-- Prop L1B.4, the log-normal decay of the Laplace transform: `L(s) ≤ C e^{−c log² s}` for `s ≥ 1`. -/
theorem laplace_le_of_smoothing (hYm : Measurable Y) (hY0 : ∀ ω, 0 ≤ Y ω) (hpos : 0 < P {ω | 0 < Y ω})
    {κ : ℝ} (hκ : 0 < κ) {v : ℝ≥0} (hv : 0 < v) (hsm : SmoothingIneq P Y κ v) :
    ∃ c > 0, ∃ C, ∀ s, 1 ≤ s → laplace P Y s ≤ C * Real.exp (-(c * Real.log s ^ 2)) := by
  have hv' : (0 : ℝ) < v := hv
  have hzero := measure_eq_zero_of_smoothing hYm hY0 hpos hκ hsm
  set f : ℝ → ℝ := fun t => laplace P Y (Real.exp t)
  have hlim : Tendsto f atTop (𝓝 0) := by
    have h := (tendsto_laplace_atTop (P := P) hYm hY0).comp Real.tendsto_exp_atTop
    rwa [measureReal_def, hzero, ENNReal.toReal_zero] at h
  set tstar : ℝ := 8 * (v / 2 + |Real.log κ|)
  have hrec : ∀ t, tstar ≤ t → f t ≤ f (3 / 4 * t) ^ 2 + Real.exp (-(1 / (128 * v) * t ^ 2)) := by
    intro t ht
    have ht0 : 0 ≤ t := le_trans (by positivity) ht
    set x : ℝ := t / 4 + Real.log κ - v / 2
    have hx : t / 8 ≤ x := by
      have := neg_abs_le (Real.log κ); simp only [x, tstar] at ht ⊢; linarith
    have hpt : ∀ w, laplace P Y (Real.exp t * (κ * Real.exp (w - v / 2))) ^ 2 ≤
        f (3 / 4 * t) ^ 2 + (Iic (-x)).indicator 1 w := by
      intro w
      by_cases hw : Real.exp (3 / 4 * t) ≤ Real.exp t * (κ * Real.exp (w - v / 2))
      · have h1 := laplace_anti (P := P) hYm hY0 (Real.exp_pos _).le hw
        have h2 := laplace_nonneg (P := P) (Y := Y) (Real.exp t * (κ * Real.exp (w - v / 2)))
        have h3 : 0 ≤ (Iic (-x)).indicator (1 : ℝ → ℝ) w := indicator_nonneg (fun _ _ => zero_le_one) w
        nlinarith
      · have hmem : w ∈ Iic (-x) := by
          push_neg at hw
          rw [← Real.exp_log hκ, ← Real.exp_add, ← Real.exp_add, Real.exp_lt_exp] at hw
          simp only [mem_Iic, x]; linarith
        rw [indicator_of_mem hmem, Pi.one_apply]
        have := laplace_sq_le_one (P := P) hY0
          (mul_nonneg (Real.exp_pos t).le (mul_nonneg hκ.le (Real.exp_pos (w - v / 2)).le))
        nlinarith [sq_nonneg (f (3 / 4 * t))]
    have hint : Integrable (fun w : ℝ => f (3 / 4 * t) ^ 2 + (Iic (-x)).indicator 1 w) (gaussianReal 0 v) :=
      (integrable_const _).add ((integrable_const (1 : ℝ)).indicator measurableSet_Iic)
    calc f t ≤ ∫ w, laplace P Y (Real.exp t * (κ * Real.exp (w - v / 2))) ^ 2 ∂(gaussianReal 0 v) :=
          hsm _ (Real.exp_pos t).le
      _ ≤ ∫ w, (f (3 / 4 * t) ^ 2 + (Iic (-x)).indicator 1 w) ∂(gaussianReal 0 v) :=
          integral_mono_of_nonneg (Eventually.of_forall fun w => sq_nonneg _) hint (Eventually.of_forall hpt)
      _ = f (3 / 4 * t) ^ 2 + (gaussianReal 0 v).real (Iic (-x)) := by
          have h1 : Integrable ((Iic (-x)).indicator (1 : ℝ → ℝ)) (gaussianReal 0 v) :=
            (integrable_const (1 : ℝ)).indicator measurableSet_Iic
          rw [integral_add (integrable_const _) h1,
            integral_const, probReal_univ, one_smul, integral_indicator_one measurableSet_Iic]
      _ ≤ f (3 / 4 * t) ^ 2 + Real.exp (-(1 / (128 * v) * t ^ 2)) := by
          refine add_le_add le_rfl ((gaussianReal_Iic_neg_le hv (by linarith)).trans ?_)
          rw [Real.exp_le_exp, neg_le_neg_iff]
          have hx2 : (t / 8) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) hx 2
          calc 1 / (128 * (v : ℝ)) * t ^ 2 = (t / 8) ^ 2 / (2 * v) := by field_simp; ring
            _ ≤ x ^ 2 / (2 * v) := div_le_div_of_nonneg_right hx2 (by positivity)
  obtain ⟨c, hc, C, hC⟩ := exists_gaussian_bound_of_recursion (f := f)
    (fun t => laplace_nonneg _) (fun t => laplace_le_one hY0 (Real.exp_pos t).le)
    (fun t t' htt' => laplace_anti hYm hY0 (Real.exp_pos t).le (Real.exp_le_exp.2 htt')) hlim
    (by positivity : (0 : ℝ) < 1 / (128 * v)) hrec
  refine ⟨c, hc, C, fun s hs => ?_⟩
  have := hC (Real.log s) (Real.log_nonneg hs)
  simp only [f, Real.exp_log (by linarith : 0 < s)] at this
  exact this

/-- Markov: `P(Y ≤ y) ≤ e L(1/y)` (blueprint L1B, proof of Prop L1B.4). -/
theorem measureReal_le_le_laplace (hYm : Measurable Y) (hY0 : ∀ ω, 0 ≤ Y ω) {y : ℝ} (hy : 0 < y) :
    P.real {ω | Y ω ≤ y} ≤ Real.exp 1 * laplace P Y (1 / y) := by
  have hset : MeasurableSet {ω | Y ω ≤ y} := hYm measurableSet_Iic
  rw [← integral_indicator_one hset, laplace, ← integral_const_mul]
  refine integral_mono ((integrable_const (1 : ℝ)).indicator hset)
    ((integrable_exp_neg_mul hYm hY0 (by positivity)).const_mul _) fun ω => ?_
  by_cases h : Y ω ≤ y
  · rw [indicator_of_mem (show ω ∈ {ω | Y ω ≤ y} from h), Pi.one_apply, ← Real.exp_add, Real.one_le_exp_iff]
    have : 1 / y * Y ω ≤ 1 := by rw [div_mul_eq_mul_div, one_mul, div_le_one hy]; exact h
    linarith
  · rw [indicator_of_notMem (show ω ∉ {ω | Y ω ≤ y} from h)]; positivity

/-- Prop L1B.4, the lower tail: `P(Y ≤ y) ≤ e C e^{−c log²(1/y)}` for `y ∈ (0, 1]`. -/
theorem measureReal_le_le_of_smoothing (hYm : Measurable Y) (hY0 : ∀ ω, 0 ≤ Y ω) (hpos : 0 < P {ω | 0 < Y ω})
    {κ : ℝ} (hκ : 0 < κ) {v : ℝ≥0} (hv : 0 < v) (hsm : SmoothingIneq P Y κ v) :
    ∃ c > 0, ∃ C, ∀ y, 0 < y → y ≤ 1 →
      P.real {ω | Y ω ≤ y} ≤ Real.exp 1 * (C * Real.exp (-(c * Real.log (1 / y) ^ 2))) := by
  obtain ⟨c, hc, C, hC⟩ := laplace_le_of_smoothing hYm hY0 hpos hκ hv hsm
  refine ⟨c, hc, C, fun y hy hy1 => (measureReal_le_le_laplace hYm hY0 hy).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (hC _ (by rw [le_div_iff₀ hy, one_mul]; exact hy1)) (Real.exp_pos 1).le

/-- **Prop L1B.4: all negative moments.** Under the smoothing inequality, `E Y^{−q} < ∞` for every `q > 0`. -/
theorem lintegral_rpow_neg_lt_top_of_smoothing (hYm : Measurable Y) (hY0 : ∀ ω, 0 ≤ Y ω)
    (hpos : 0 < P {ω | 0 < Y ω}) {κ : ℝ} (hκ : 0 < κ) {v : ℝ≥0} (hv : 0 < v) (hsm : SmoothingIneq P Y κ v)
    {q : ℝ} (hq : 0 < q) : ∫⁻ ω, ENNReal.ofReal (Y ω) ^ (-q) ∂P < ⊤ := by
  obtain ⟨c, hc, C, hC⟩ := laplace_le_of_smoothing hYm hY0 hpos hκ hv hsm
  have hC0 : 0 ≤ C := by
    have h := hC 1 le_rfl
    simp only [Real.log_one] at h
    norm_num at h
    exact (laplace_nonneg 1).trans h
  rw [lintegral_rpow_neg_eq_laplace hYm.aemeasurable (Eventually.of_forall hY0) hq]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
  refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
  · -- `(0, 1]`: `L ≤ 1` and `s^{q−1}` is integrable
    have hint : IntegrableOn (fun s : ℝ => s ^ (q - 1)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc fun s hs => ?_) hint.lintegral_lt_top
    calc ENNReal.ofReal (s ^ (q - 1)) * ENNReal.ofReal (∫ ω, Real.exp (-(s * Y ω)) ∂P)
        ≤ ENNReal.ofReal (s ^ (q - 1)) * 1 :=
          mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_one.2 (laplace_le_one hY0 hs.1.le)) zero_le
      _ = ENNReal.ofReal (s ^ (q - 1)) := mul_one _
  · -- `(1, ∞)`: `s^{q−1} L(s) ≤ C C'' s^{−2}`
    set C'' := Real.exp ((q + 1) ^ 2 / (4 * c))
    have hint : IntegrableOn (fun s : ℝ => C * C'' * s ^ (-2 : ℝ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul _
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi fun s hs => ?_) hint.lintegral_lt_top
    have hs1 : 1 ≤ s := le_of_lt hs
    have hs0 : 0 < s := by linarith
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs0.le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hLs := hC s hs1
    have hkey : s ^ (q - 1) * Real.exp (-(c * Real.log s ^ 2)) ≤ C'' * s ^ (-2 : ℝ) := by
      rw [Real.rpow_def_of_pos hs0, Real.rpow_def_of_pos hs0, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      set u := Real.log s
      have hsq : c * (u - (q + 1) / (2 * c)) ^ 2 = c * u ^ 2 - (q + 1) * u + (q + 1) ^ 2 / (4 * c) := by
        field_simp; ring
      nlinarith [mul_nonneg hc.le (sq_nonneg (u - (q + 1) / (2 * c)))]
    calc s ^ (q - 1) * ∫ ω, Real.exp (-(s * Y ω)) ∂P
        = s ^ (q - 1) * laplace P Y s := rfl
      _ ≤ s ^ (q - 1) * (C * Real.exp (-(c * Real.log s ^ 2))) :=
          mul_le_mul_of_nonneg_left hLs (Real.rpow_nonneg hs0.le _)
      _ = C * (s ^ (q - 1) * Real.exp (-(c * Real.log s ^ 2))) := by ring
      _ ≤ C * (C'' * s ^ (-2 : ℝ)) := mul_le_mul_of_nonneg_left hkey hC0
      _ = C * C'' * s ^ (-2 : ℝ) := by ring

end Main

end LBMHigherDim
