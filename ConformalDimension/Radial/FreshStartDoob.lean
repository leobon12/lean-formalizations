import ConformalDimension.Radial.FreshStartMartingale
import QuantumZipper.Proofs.Thm11.AddendumLeftLimit2Max

/-!
# Fresh start (blueprint B, §B3): the weak Doob inequality and maximum bounds (Lemma B3.2)

* `measure_exists_ge_le_integral_div`: **weak Doob inequality in continuous time**: for a nonnegative martingale with
  continuous paths, `P(sup_{s ≤ t} M_s ≥ c) ≤ E M_t / c` (from QuantumZipper's
  `Thm11Add.measure_exists_abs_gt_le_one`, the grid limit of Mathlib's `maximal_ineq`, and `c' ↑ c`);
* `driftBMLaw_exists_mul_ge_le`: `P(∃ r ≤ t, μ V_r ≥ m) ≤ e^{max(c_μ, 0) t − m}` for every `μ` (Doob for `M^μ`);
* `lamA a p = √(a² + 2p) − a` (`λ_a(p)`), `expRate_lamA` (`λ a + λ²/2 = p`), `lamA_pos`, `lamA_lt_lamA`;
* **Lemma B3.2** `driftBMLaw_exists_ge_le`: for `p' > 0`, `λ' = λ_a(p')`: `P(max_{s ≤ t} V_s ≥ h) ≤ e^{p' t − λ' h}`;
* `driftBMLaw_exists_le_neg_le` (running minimum) and `driftBMLaw_le_le` (one-time lower tail), used in B3.6.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace ConformalDimension.Radial

open LBMHigherDim LBMHigherDim.DMS

/-- **Lemma B3.2 (weak Doob inequality in continuous time)**: for a nonnegative martingale `M` with continuous paths,
`t ≥ 0` and `c > 0`, `P(∃ s ≤ t, M_s ≥ c) ≤ E M_t / c`. -/
theorem measure_exists_ge_le_integral_div {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝓕 P)
    (hc : ∀ ω, Continuous fun t => M t ω) (hnn : ∀ t ω, 0 ≤ M t ω) (t : ℝ≥0) {c : ℝ} (hc0 : 0 < c) :
    P {ω | ∃ s ≤ t, c ≤ M s ω} ≤ ENNReal.ofReal ((∫ ω, M t ω ∂P) / c) := by
  have habs : ∫ ω, |M t ω| ∂P = ∫ ω, M t ω ∂P :=
    integral_congr_ae (ae_of_all _ fun ω => abs_of_nonneg (hnn t ω))
  have hlim : Tendsto (fun c' => ENNReal.ofReal ((∫ ω, M t ω ∂P) / c')) (𝓝[<] c)
      (𝓝 (ENNReal.ofReal ((∫ ω, M t ω ∂P) / c))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    exact (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.div tendsto_id hc0.ne')
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hc0] with c' hc'
  refine (measure_mono ?_).trans ((QuantumZipper.Thm11Add.measure_exists_abs_gt_le_one hM hc t hc'.1).trans_eq ?_)
  · rintro ω ⟨s, hs, hcs⟩
    exact ⟨s, hs, by rw [abs_of_nonneg (hnn s ω)]; linarith [hc'.2]⟩
  · rw [habs]

/-- Doob for the exponential martingale: `P(∃ r ≤ t, μ V_r ≥ m) ≤ e^{max(c_μ, 0) t − m}`. -/
theorem driftBMLaw_exists_mul_ge_le (a μ : ℝ) (t : ℝ≥0) (m : ℝ) :
    driftBMLaw a 0 {V | ∃ r ≤ t, m ≤ μ * V r} ≤ ENNReal.ofReal (Real.exp (max (expRate a μ) 0 * t - m)) := by
  have hpos : 0 < Real.exp (m - max (expRate a μ) 0 * t) := Real.exp_pos _
  have h := measure_exists_ge_le_integral_div (martingale_expMart a μ) continuous_expMart
    (fun t V => (expMart_pos t V).le) t hpos
  rw [integral_expMart, one_div, ← Real.exp_neg, neg_sub] at h
  refine (measure_mono ?_).trans h
  rintro V ⟨r, hr, hm⟩
  refine ⟨r, hr, ?_⟩
  unfold expMart
  refine Real.exp_le_exp.2 ?_
  have hr' : (r : ℝ) ≤ t := by exact_mod_cast hr
  have : expRate a μ * r ≤ max (expRate a μ) 0 * t :=
    calc expRate a μ * r ≤ max (expRate a μ) 0 * r := mul_le_mul_of_nonneg_right (le_max_left _ _) r.2
      _ ≤ max (expRate a μ) 0 * t := mul_le_mul_of_nonneg_left hr' (le_max_right _ _)
  linarith

/-! ### The exponent `λ_a(p)` -/

/-- `λ_a(p) = √(a² + 2p) − a`. -/
noncomputable def lamA (a p : ℝ) : ℝ := Real.sqrt (a ^ 2 + 2 * p) - a

/-- `λ_a(p) a + λ_a(p)²/2 = p`, i.e. `c_{λ_a(p)} = p` (for `a² + 2p ≥ 0`). -/
theorem expRate_lamA {a p : ℝ} (hp : 0 ≤ a ^ 2 + 2 * p) : expRate a (lamA a p) = p := by
  unfold expRate lamA
  have h := Real.sq_sqrt hp
  linear_combination h / 2

theorem lamA_pos {a p : ℝ} (ha : 0 ≤ a) (hp : 0 < p) : 0 < lamA a p := by
  unfold lamA
  have : a < Real.sqrt (a ^ 2 + 2 * p) := (Real.lt_sqrt ha).2 (by linarith)
  linarith

theorem lamA_lt_lamA {a p q : ℝ} (hp : 0 ≤ a ^ 2 + 2 * p) (hpq : p < q) : lamA a p < lamA a q := by
  unfold lamA
  have := Real.sqrt_lt_sqrt hp (by linarith : a ^ 2 + 2 * p < a ^ 2 + 2 * q)
  linarith

theorem lamA_mono {a p q : ℝ} (hpq : p ≤ q) : lamA a p ≤ lamA a q := by
  unfold lamA
  have := Real.sqrt_le_sqrt (by linarith : a ^ 2 + 2 * p ≤ a ^ 2 + 2 * q)
  linarith

/-- **Lemma B3.2 (second claim)**: for `p' > 0` and `λ' = λ_a(p')`, `P(max_{s ≤ t} V_s ≥ h) ≤ e^{p' t − λ' h}`. -/
theorem driftBMLaw_exists_ge_le {a : ℝ} (ha : 0 ≤ a) {p' : ℝ} (hp' : 0 < p') (t : ℝ≥0) (h : ℝ) :
    driftBMLaw a 0 {V | ∃ r ≤ t, h ≤ V r} ≤ ENNReal.ofReal (Real.exp (p' * t - lamA a p' * h)) := by
  have hl := lamA_pos ha hp'
  have hrate : expRate a (lamA a p') = p' := expRate_lamA (by positivity)
  have h1 := driftBMLaw_exists_mul_ge_le a (lamA a p') t (lamA a p' * h)
  rw [hrate, max_eq_left hp'.le] at h1
  refine (measure_mono ?_).trans h1
  rintro V ⟨r, hr, hV⟩
  exact ⟨r, hr, mul_le_mul_of_nonneg_left hV hl.le⟩

/-- Running minimum: for `λ ≥ 0`, `z`, `P(∃ r ≤ t, V_r ≤ −z) ≤ e^{λ² t/2 − λ z}` (`a ≥ 0`). -/
theorem driftBMLaw_exists_le_neg_le {a : ℝ} (ha : 0 ≤ a) {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ≥0) (z : ℝ) :
    driftBMLaw a 0 {V | ∃ r ≤ t, V r ≤ -z} ≤ ENNReal.ofReal (Real.exp (lam ^ 2 * t / 2 - lam * z)) := by
  have h1 := driftBMLaw_exists_mul_ge_le a (-lam) t (lam * z)
  refine (measure_mono ?_).trans (h1.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)))
  · rintro V ⟨r, hr, hV⟩
    exact ⟨r, hr, by nlinarith⟩
  · have hmax : max (expRate a (-lam)) 0 ≤ lam ^ 2 / 2 := by
      refine max_le ?_ (by positivity)
      unfold expRate
      nlinarith
    have := mul_le_mul_of_nonneg_right hmax (NNReal.coe_nonneg t)
    linarith

/-- One-time lower tail (exponential Chebyshev): for `λ ≥ 0`, `P(V_s ≤ x) ≤ e^{λ x + c_{−λ} s}`. -/
theorem driftBMLaw_le_le (a : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (s : ℝ≥0) (x : ℝ) :
    driftBMLaw a 0 {V | V s ≤ x} ≤ ENNReal.ofReal (Real.exp (lam * x + expRate a (-lam) * s)) := by
  set P := driftBMLaw a 0
  have hm : Measurable fun V : C(ℝ≥0, ℝ) => ENNReal.ofReal (Real.exp (-lam * V s)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul (continuous_eval_const s).measurable))
  have hM := mul_meas_ge_le_lintegral₀ (μ := P) hm.aemeasurable (ENNReal.ofReal (Real.exp (-lam * x)))
  rw [lintegral_exp_eval (a := a) (μ := -lam) s] at hM
  have hsub : {V : C(ℝ≥0, ℝ) | V s ≤ x} ⊆
      {V | ENNReal.ofReal (Real.exp (-lam * x)) ≤ ENNReal.ofReal (Real.exp (-lam * V s))} := by
    intro V hV
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith [show V s ≤ x from hV]))
  have hpos : ENNReal.ofReal (Real.exp (-lam * x)) ≠ 0 := by simp [Real.exp_pos]
  have hP : P {V | ENNReal.ofReal (Real.exp (-lam * x)) ≤ ENNReal.ofReal (Real.exp (-lam * V s))} ≤
      ENNReal.ofReal (Real.exp (expRate a (-lam) * s)) / ENNReal.ofReal (Real.exp (-lam * x)) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hM
  refine (measure_mono hsub).trans (hP.trans_eq ?_)
  rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
  congr 2
  ring

end ConformalDimension.Radial
