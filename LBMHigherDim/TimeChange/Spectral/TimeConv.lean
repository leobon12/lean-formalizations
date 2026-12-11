import Mathlib

/-!
# Time convolutions on `(0, ∞)` (blueprint L2A, Lemma L2A.5(b), (c))

* `lintegral_conv`: `∫_0^∞ a(v) ∫_0^∞ b(u) F(u+v) du dv = ∫_0^∞ F(w) (∫_0^w a(v) b(w−v) dv) dw` (Tonelli and translation);
* `lintegral_Ioo_exp`: `∫_0^w λ e^{−λv} dv = 1 − e^{−λw}`;
* `gammaDens n λ t = λ^{n+1} t^n e^{−λt}/n!` (the `Gamma(n+1, λ)` density) and `lintegral_Ioo_exp_gammaDens`: the
  exponential density convolved with `gammaDens n` is `gammaDens (n+1)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace LBMHigherDim.Spectral

/-- **Convolution on the half-line.** -/
theorem lintegral_conv {a b F : ℝ → ℝ≥0∞} (ha : Measurable a) (hb : Measurable b) (hF : Measurable F) :
    ∫⁻ v in Ioi 0, a v * ∫⁻ u in Ioi 0, b u * F (u + v) =
      ∫⁻ w in Ioi 0, F w * ∫⁻ v in Ioo 0 w, a v * b (w - v) := by
  -- the inner integral after the substitution `w = u + v`
  have hin : ∀ v : ℝ, ∫⁻ u in Ioi 0, b u * F (u + v) = ∫⁻ w, (Ioi v).indicator (fun w => b (w - v) * F w) w := by
    intro v
    rw [← lintegral_add_right_eq_self (μ := (volume : Measure ℝ)) _ v, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun u => ?_
    by_cases hu : 0 < u
    · rw [indicator_of_mem (show u ∈ Ioi (0 : ℝ) from hu),
        indicator_of_mem (show u + v ∈ Ioi v from by simp [hu])]
      simp
    · rw [indicator_of_notMem (show u ∉ Ioi (0 : ℝ) from hu),
        indicator_of_notMem (show u + v ∉ Ioi v from by simpa using hu)]
  simp_rw [hin]
  have hG : Measurable (Function.uncurry fun v w : ℝ =>
      (Ioi (0 : ℝ)).indicator a v * (Ioi v).indicator (fun w => b (w - v) * F w) w) := by
    have hS : MeasurableSet {q : ℝ × ℝ | q.1 < q.2} := measurableSet_lt measurable_fst measurable_snd
    have h1 : Measurable fun q : ℝ × ℝ => (Ioi (0 : ℝ)).indicator a q.1 :=
      (ha.indicator measurableSet_Ioi).comp measurable_fst
    have h2 : Measurable fun q : ℝ × ℝ => {q : ℝ × ℝ | q.1 < q.2}.indicator (fun q => b (q.2 - q.1) * F q.2) q :=
      ((hb.comp (measurable_snd.sub measurable_fst)).mul (hF.comp measurable_snd)).indicator hS
    convert h1.mul h2 using 1
    funext q
    obtain ⟨v, w⟩ := q
    simp only [Function.uncurry_apply_pair, Pi.mul_apply, Set.indicator, Set.mem_setOf_eq, Set.mem_Ioi]
  have hJ : ∀ v : ℝ, Measurable fun w => (Ioi v).indicator (fun w => b (w - v) * F w) w := fun v =>
    ((hb.comp (measurable_id.sub_const v)).mul hF).indicator measurableSet_Ioi
  have e1 : ∀ v : ℝ, (Ioi (0 : ℝ)).indicator (fun v => a v * ∫⁻ w, (Ioi v).indicator (fun w => b (w - v) * F w) w) v =
      ∫⁻ w, (Ioi (0 : ℝ)).indicator a v * (Ioi v).indicator (fun w => b (w - v) * F w) w := by
    intro v
    rw [lintegral_const_mul _ (hJ v)]
    by_cases hv : 0 < v
    · rw [indicator_of_mem (show v ∈ Ioi (0 : ℝ) from hv), indicator_of_mem (show v ∈ Ioi (0 : ℝ) from hv)]
    · rw [indicator_of_notMem (show v ∉ Ioi (0 : ℝ) from hv), indicator_of_notMem (show v ∉ Ioi (0 : ℝ) from hv),
        zero_mul]
  rw [← lintegral_indicator measurableSet_Ioi]
  simp_rw [e1]
  rw [lintegral_lintegral_swap hG.aemeasurable, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun w => ?_
  have e2 : ∀ v : ℝ, (Ioi (0 : ℝ)).indicator a v * (Ioi v).indicator (fun w => b (w - v) * F w) w =
      F w * (Ioo 0 w).indicator (fun v => a v * b (w - v)) v := by
    intro v
    by_cases h : v ∈ Ioo 0 w
    · rw [indicator_of_mem h, indicator_of_mem (show v ∈ Ioi (0 : ℝ) from h.1),
        indicator_of_mem (show w ∈ Ioi v from h.2)]
      ring
    · rw [indicator_of_notMem h, mul_zero]
      by_cases hv : 0 < v
      · rw [indicator_of_notMem (show w ∉ Ioi v from fun hw => h ⟨hv, hw⟩), mul_zero]
      · rw [indicator_of_notMem (show v ∉ Ioi (0 : ℝ) from hv), zero_mul]
  simp_rw [e2]
  have hm : Measurable fun v => (Ioo 0 w).indicator (fun v => a v * b (w - v)) v :=
    (ha.mul (hb.comp (measurable_const.sub measurable_id))).indicator measurableSet_Ioo
  rw [lintegral_const_mul _ hm, lintegral_indicator measurableSet_Ioo]
  by_cases hw : 0 < w
  · rw [indicator_of_mem (show w ∈ Ioi (0 : ℝ) from hw)]
  · rw [indicator_of_notMem (show w ∉ Ioi (0 : ℝ) from hw), Ioo_eq_empty (by simpa using hw),
      Measure.restrict_empty, lintegral_zero_measure, mul_zero]

/-- `∫⁻_{(0,w)} ofReal g = ofReal (∫_0^w g)` for `g` continuous and nonnegative on `[0, w]`. -/
theorem lintegral_Ioo_ofReal_eq {g : ℝ → ℝ} (hg : Continuous g) {w : ℝ} (hw : 0 ≤ w)
    (hg0 : ∀ v ∈ Icc 0 w, 0 ≤ g v) :
    ∫⁻ v in Ioo 0 w, ENNReal.ofReal (g v) = ENNReal.ofReal (∫ v in (0 : ℝ)..w, g v) := by
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, intervalIntegral.integral_of_le hw,
    ofReal_integral_eq_lintegral_ofReal]
  · exact (hg.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun v hv => hg0 v (Ioc_subset_Icc_self hv))

/-- `∫_0^w λ e^{−λv} dv = 1 − e^{−λw}`. -/
theorem lintegral_Ioo_exp {lam w : ℝ} (hlam : 0 ≤ lam) (hw : 0 ≤ w) :
    ∫⁻ v in Ioo 0 w, ENNReal.ofReal (lam * Real.exp (-lam * v)) = ENNReal.ofReal (1 - Real.exp (-lam * w)) := by
  rw [lintegral_Ioo_ofReal_eq (by fun_prop) hw fun v _ => by positivity]
  congr 1
  have hd : ∀ v ∈ uIcc (0 : ℝ) w, HasDerivAt (fun v => -Real.exp (-lam * v)) (lam * Real.exp (-lam * v)) v := by
    intro v _
    have h1 : HasDerivAt (fun v => -lam * v) (-lam) v := by
      simpa using (hasDerivAt_id v).const_mul (-lam)
    have h3 := h1.exp.fun_neg
    exact h3.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun v =>
    lam * Real.exp (-lam * v)).intervalIntegrable 0 w)]
  simp only [mul_zero, Real.exp_zero]
  ring

/-- The `Gamma(n+1, λ)` density `λ^{n+1} t^n e^{−λt}/n!`. -/
noncomputable def gammaDens (n : ℕ) (lam t : ℝ) : ℝ := lam ^ (n + 1) * t ^ n * Real.exp (-lam * t) / n.factorial

theorem gammaDens_nonneg (n : ℕ) {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) : 0 ≤ gammaDens n lam t := by
  unfold gammaDens; positivity

theorem continuous_gammaDens (n : ℕ) (lam : ℝ) : Continuous (gammaDens n lam) := by
  unfold gammaDens; fun_prop

theorem gammaDens_zero (lam t : ℝ) : gammaDens 0 lam t = lam * Real.exp (-lam * t) := by
  simp [gammaDens]

/-- The exponential density convolved with `gammaDens n` is `gammaDens (n+1)`. -/
theorem lintegral_Ioo_exp_gammaDens (n : ℕ) {lam w : ℝ} (hlam : 0 ≤ lam) (hw : 0 ≤ w) :
    ∫⁻ v in Ioo 0 w, ENNReal.ofReal (lam * Real.exp (-lam * v)) * ENNReal.ofReal (gammaDens n lam (w - v)) =
      ENNReal.ofReal (gammaDens (n + 1) lam w) := by
  have e : ∀ v ∈ Ioo 0 w, ENNReal.ofReal (lam * Real.exp (-lam * v)) * ENNReal.ofReal (gammaDens n lam (w - v)) =
      ENNReal.ofReal (lam ^ (n + 2) * Real.exp (-lam * w) / n.factorial * (w - v) ^ n) := by
    intro v hv
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold gammaDens
    have : Real.exp (-lam * v) * Real.exp (-lam * (w - v)) = Real.exp (-lam * w) := by
      rw [← Real.exp_add]; ring_nf
    rw [← this]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioo e,
    lintegral_Ioo_ofReal_eq (by fun_prop) hw fun v hv => by
      have : 0 ≤ w - v := by linarith [hv.2]
      positivity]
  congr 1
  rw [intervalIntegral.integral_const_mul]
  have h1 : ∫ v in (0 : ℝ)..w, (w - v) ^ n = w ^ (n + 1) / (n + 1) := by
    rw [intervalIntegral.integral_comp_sub_left (fun v => v ^ n) w]
    simp [integral_pow]
  rw [h1]
  unfold gammaDens
  rw [Nat.factorial_succ]
  push_cast
  field_simp

end LBMHigherDim.Spectral
