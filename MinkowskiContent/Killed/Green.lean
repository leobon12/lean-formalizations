import MinkowskiContent.Killed.Drift
import MinkowskiContent.Killed.Laplace

/-!
# Killed Brownian motion with variance rate `σ²` and its Green kernel ([MC] §6.1)

Source: [MC] §6.1 (the displayed Cameron–Martin density `p^μ_t(u,v)` of `V_s = u + μs + γB_s` killed at `0`, its Green
density `G_μ` and the bound `G_μ(u,v) ≤ 2 min(u,v)/γ²`); blueprint `blueprint/C.md` §C.K (the shared toolkit, ruling K4).
Here `σ > 0` is the diffusion coefficient (`σ = γ` in [MC] §6.1) and `μ` the drift (`μ = γδ` there).

* `killedDensVar σ μ t u v` — `e^{μ(v-u)/σ² - μ²t/(2σ²)} (e^{-(u-v)²/(2σ²t)} - e^{-(u+v)²/(2σ²t)})/√(2πσ²t)`;
  `killedDensVar_eq` : it is `σ⁻¹ p^{μ/σ,+}_t(u/σ, v/σ)`;
* `setLIntegral_survVar_eq` : `E[f(u + μt + σw_t); min_{s≤t}(u + μs + σw_s) > 0] = ∫_0^∞ f(v) p^μ_t(u,v) dv`;
* `greenVar σ μ u v = ∫_0^∞ p^μ_t(u,v) dt` and, for `μ > 0`, the exact formulas `greenVar_eq_of_le`
  (`(1 - e^{-2μu/σ²})/μ` for `v ≥ u`), `greenVar_eq_of_lt` (`e^{-2μ(u-v)/σ²}(1 - e^{-2μv/σ²})/μ` for `v < u`),
  the bound `greenVar_le` : `G_μ(u,v) ≤ 2 min(u,v)/σ²`, and the occupation identity `lintegral_greenVar_eq`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace MinkowskiContent.Killed

/-- The killed transition density of `V_s = u + μs + σw_s` ([MC] §6.1, with `σ = γ`):
`p^μ_t(u,v) = e^{μ(v-u)/σ² - μ²t/(2σ²)} (e^{-(u-v)²/(2σ²t)} - e^{-(u+v)²/(2σ²t)})/√(2πσ²t)`. -/
def killedDensVar (σ μ t u v : ℝ) : ℝ :=
  exp (μ * (v - u) / σ ^ 2 - μ ^ 2 * t / (2 * σ ^ 2)) *
    ((exp (-(u - v) ^ 2 / (2 * σ ^ 2 * t)) - exp (-(u + v) ^ 2 / (2 * σ ^ 2 * t))) / √(2 * π * σ ^ 2 * t))

/-- Scaling: `p^μ_t(u,v) = σ⁻¹ p^{μ/σ,+}_t(u/σ, v/σ)`. -/
theorem killedDensVar_eq {σ : ℝ} (hσ : 0 < σ) (μ t u v : ℝ) :
    killedDensVar σ μ t u v = σ⁻¹ * killedDriftDens (μ / σ) t (u / σ) (v / σ) := by
  have hs : √(2 * π * σ ^ 2 * t) = σ * √(2 * π * t) := by
    rw [show 2 * π * σ ^ 2 * t = σ ^ 2 * (2 * π * t) by ring, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
  have e1 : μ * (v - u) / σ ^ 2 - μ ^ 2 * t / (2 * σ ^ 2) = μ / σ * (v / σ - u / σ) - (μ / σ) ^ 2 * t / 2 := by
    field_simp
  have e2 : -(u - v) ^ 2 / (2 * σ ^ 2 * t) = -(v / σ - u / σ) ^ 2 / (2 * t) := by
    field_simp
    ring
  have e3 : -(u + v) ^ 2 / (2 * σ ^ 2 * t) = -(v / σ + u / σ) ^ 2 / (2 * t) := by
    field_simp
    ring
  rw [killedDensVar, killedDriftDens, killedDens, heatDens, heatDens, hs, e1, e2, e3]
  ring

theorem killedDensVar_nonneg {σ : ℝ} (hσ : 0 < σ) (μ t : ℝ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ killedDensVar σ μ t u v := by
  rw [killedDensVar_eq hσ]
  exact mul_nonneg (inv_nonneg.2 hσ.le) (killedDriftDens_nonneg _ _ (div_nonneg hu hσ.le) (div_nonneg hv hσ.le))

theorem measurable_killedDensVar_uncurry (σ μ : ℝ) :
    Measurable fun p : ℝ × ℝ × ℝ => killedDensVar σ μ p.1 p.2.1 p.2.2 := by
  unfold killedDensVar
  fun_prop

/-- Change of variables `v = σz` on `(0,∞)`. -/
theorem setLIntegral_comp_mul_Ioi {σ : ℝ} (hσ : 0 < σ) {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ z in Ioi (0 : ℝ), G (σ * z) = ENNReal.ofReal σ⁻¹ * ∫⁻ v in Ioi (0 : ℝ), G v := by
  have hGi : Measurable ((Ioi (0 : ℝ)).indicator G) := hG.indicator measurableSet_Ioi
  have e : ∀ z : ℝ, (Ioi (0 : ℝ)).indicator (fun z => G (σ * z)) z = (Ioi (0 : ℝ)).indicator G (σ * z) := by
    intro z
    by_cases hz : 0 < z
    · rw [indicator_of_mem (show z ∈ Ioi (0 : ℝ) from hz),
        indicator_of_mem (show σ * z ∈ Ioi (0 : ℝ) from mul_pos hσ hz)]
    · rw [indicator_of_notMem (show z ∉ Ioi (0 : ℝ) from hz),
        indicator_of_notMem (show σ * z ∉ Ioi (0 : ℝ) from fun h => hz (pos_of_mul_pos_right h hσ.le))]
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  simp_rw [e]
  rw [← lintegral_map hGi (measurable_const_mul σ), Real.map_volume_mul_left hσ.ne', lintegral_smul_measure,
    abs_of_pos (inv_pos.2 hσ), smul_eq_mul]

/-- **The killed density with variance rate `σ²`** ([MC] §6.1): for `σ > 0`, `t > 0`, every drift `μ`, every starting
point `u` and Borel `f ≥ 0`, `E[f(u + μt + σw_t); min_{s≤t}(u + μs + σw_s) > 0] = ∫_0^∞ f(v) p^μ_t(u,v) dv`. -/
theorem setLIntegral_survVar_eq {σ : ℝ} (hσ : 0 < σ) (μ u : ℝ) {t : ℝ≥0} (ht : 0 < t) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ w in {w : C(ℝ≥0, ℝ) | ∀ s ≤ t, 0 < u + μ * s + σ * w s}, f (u + μ * t + σ * w t)
        ∂BouRabeeGwynne.realWienerLaw =
      ∫⁻ v in Ioi 0, f v * ENNReal.ofReal (killedDensVar σ μ t u v) := by
  have eS : {w : C(ℝ≥0, ℝ) | ∀ s ≤ t, 0 < u + μ * s + σ * w s} = survSet (u / σ) (μ / σ) t := by
    ext w
    simp only [mem_ofPred_eq, survSet]
    constructor
    · intro h s hs
      have h1 := h s hs
      have : u / σ + μ / σ * s + w s = (u + μ * s + σ * w s) / σ := by field_simp
      rw [this]
      exact div_pos h1 hσ
    · intro h s hs
      have h1 := h s hs
      have : u + μ * s + σ * w s = σ * (u / σ + μ / σ * s + w s) := by field_simp
      rw [this]
      exact mul_pos hσ h1
  have hg : Measurable fun z => f (σ * z) := hf.comp (measurable_const_mul σ)
  have e2 : ∀ w : C(ℝ≥0, ℝ), f (u + μ * t + σ * w t) = (fun z => f (σ * z)) (u / σ + μ / σ * t + w t) := by
    intro w
    simp only
    congr 1
    field_simp
  simp_rw [eS, e2]
  rw [setLIntegral_survSet_drift_eq (μ / σ) (u / σ) ht hg]
  have hG : Measurable fun v => f v * ENNReal.ofReal (killedDriftDens (μ / σ) t (u / σ) (v / σ)) :=
    hf.mul ((measurable_killedDriftDens (μ / σ) t (u / σ)).comp (measurable_id.div_const σ)).ennreal_ofReal
  have h := setLIntegral_comp_mul_Ioi hσ hG
  simp only [mul_div_cancel_left₀ _ hσ.ne'] at h
  rw [h, ← lintegral_const_mul _ hG]
  refine setLIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
  rw [killedDensVar_eq hσ, ENNReal.ofReal_mul (inv_nonneg.2 hσ.le)]
  ring

/-! ### The Green kernel -/

/-- The Green kernel `G_μ(u,v) = ∫_0^∞ p^μ_t(u,v) dt` of the killed process `u + μs + σw_s` ([MC] §6.1). -/
def greenVar (σ μ u v : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), killedDensVar σ μ t u v

theorem integrableOn_killedDensVar {σ μ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ) (u v : ℝ) :
    IntegrableOn (fun t => killedDensVar σ μ t u v) (Ioi 0) := by
  have hm : 0 < μ / σ := div_pos hμ hσ
  have h : IntegrableOn (fun t => σ⁻¹ * (exp (0 * t) * killedDriftDens (μ / σ) t (u / σ) (v / σ))) (Ioi 0) :=
    (integrableOn_exp_mul_killedDriftDens (δ := μ / σ) (Q := μ / σ) (d := 0) hm (by ring)
      (u / σ) (v / σ)).const_mul σ⁻¹
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  rw [killedDensVar_eq hσ]
  simp only [zero_mul, exp_zero, one_mul]

/-- `G_μ(u,v) = σ⁻¹ e^{m(z-y)} R_m(y,z)` with `m = μ/σ`, `y = u/σ`, `z = v/σ`. -/
theorem greenVar_eq_resolventR {σ μ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    greenVar σ μ u v = σ⁻¹ * (exp (μ / σ * (v / σ - u / σ)) * resolventR (μ / σ) (u / σ) (v / σ)) := by
  have hm : 0 < μ / σ := div_pos hμ hσ
  have h := integral_exp_mul_killedDriftDens (δ := μ / σ) (Q := μ / σ) (d := 0) hm (by ring)
    (div_nonneg hu hσ.le) (div_nonneg hv hσ.le)
  simp only [zero_mul, exp_zero, one_mul] at h
  rw [greenVar, ← h, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [killedDensVar_eq hσ]

/-- **Exact formula** ([MC] §6.1), `v ≥ u`: `G_μ(u,v) = (1 - e^{-2μu/σ²})/μ`. -/
theorem greenVar_eq_of_le {σ μ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    greenVar σ μ u v = (1 - exp (-(2 * μ * u / σ ^ 2))) / μ := by
  rw [greenVar_eq_resolventR hσ hμ hu (hu.trans huv), resolventR,
    abs_of_nonneg (sub_nonneg.2 (div_le_div_of_nonneg_right huv hσ.le))]
  have e1 : exp (μ / σ * (v / σ - u / σ)) * exp (-(μ / σ * (v / σ - u / σ))) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  have e2 : exp (μ / σ * (v / σ - u / σ)) * exp (-(μ / σ * (v / σ + u / σ))) = exp (-(2 * μ * u / σ ^ 2)) := by
    rw [← exp_add]
    congr 1
    field_simp
    ring
  calc σ⁻¹ * (exp (μ / σ * (v / σ - u / σ)) *
        ((exp (-(μ / σ * (v / σ - u / σ))) - exp (-(μ / σ * (v / σ + u / σ)))) / (μ / σ)))
      = (exp (μ / σ * (v / σ - u / σ)) * exp (-(μ / σ * (v / σ - u / σ))) -
          exp (μ / σ * (v / σ - u / σ)) * exp (-(μ / σ * (v / σ + u / σ)))) * (σ⁻¹ / (μ / σ)) := by ring
    _ = (1 - exp (-(2 * μ * u / σ ^ 2))) / μ := by
        rw [e1, e2]
        field_simp

/-- **Exact formula** ([MC] §6.1), `v < u`: `G_μ(u,v) = e^{-2μ(u-v)/σ²}(1 - e^{-2μv/σ²})/μ`. -/
theorem greenVar_eq_of_lt {σ μ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ) {u v : ℝ} (hv : 0 ≤ v) (hvu : v < u) :
    greenVar σ μ u v = exp (-(2 * μ * (u - v) / σ ^ 2)) * (1 - exp (-(2 * μ * v / σ ^ 2))) / μ := by
  rw [greenVar_eq_resolventR hσ hμ (hv.trans hvu.le) hv, resolventR,
    abs_of_nonpos (sub_nonpos.2 (div_le_div_of_nonneg_right hvu.le hσ.le))]
  have e1 : exp (μ / σ * (v / σ - u / σ)) * exp (-(μ / σ * -(v / σ - u / σ))) = exp (-(2 * μ * (u - v) / σ ^ 2)) := by
    rw [← exp_add]
    congr 1
    field_simp
    ring
  have e2 : exp (μ / σ * (v / σ - u / σ)) * exp (-(μ / σ * (v / σ + u / σ))) = exp (-(2 * μ * u / σ ^ 2)) := by
    rw [← exp_add]
    congr 1
    field_simp
    ring
  calc σ⁻¹ * (exp (μ / σ * (v / σ - u / σ)) *
        ((exp (-(μ / σ * -(v / σ - u / σ))) - exp (-(μ / σ * (v / σ + u / σ)))) / (μ / σ)))
      = (exp (μ / σ * (v / σ - u / σ)) * exp (-(μ / σ * -(v / σ - u / σ))) -
          exp (μ / σ * (v / σ - u / σ)) * exp (-(μ / σ * (v / σ + u / σ)))) * (σ⁻¹ / (μ / σ)) := by ring
    _ = (exp (-(2 * μ * (u - v) / σ ^ 2)) - exp (-(2 * μ * u / σ ^ 2))) / μ := by
        rw [e1, e2]
        field_simp
    _ = exp (-(2 * μ * (u - v) / σ ^ 2)) * (1 - exp (-(2 * μ * v / σ ^ 2))) / μ := by
        have e3 : exp (-(2 * μ * (u - v) / σ ^ 2)) * (1 - exp (-(2 * μ * v / σ ^ 2))) =
            exp (-(2 * μ * (u - v) / σ ^ 2)) - exp (-(2 * μ * u / σ ^ 2)) := by
          rw [mul_one_sub, ← exp_add]
          congr 2
          ring
        rw [e3]

/-- **The Green bound** ([MC] §6.1): `G_μ(u,v) ≤ 2 min(u,v)/σ²` for `u, v ≥ 0` (`σ, μ > 0`). -/
theorem greenVar_le {σ μ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    greenVar σ μ u v ≤ 2 * min u v / σ ^ 2 := by
  have key : ∀ x : ℝ, 0 ≤ x → (1 - exp (-(2 * μ * x / σ ^ 2))) / μ ≤ 2 * x / σ ^ 2 := by
    intro x _
    rw [div_le_iff₀ hμ]
    have h := add_one_le_exp (-(2 * μ * x / σ ^ 2))
    have e : 2 * x / σ ^ 2 * μ = 2 * μ * x / σ ^ 2 := by ring
    linarith
  rcases le_or_gt u v with huv | hvu
  · rw [greenVar_eq_of_le hσ hμ hu huv, min_eq_left huv]
    exact key u hu
  · rw [greenVar_eq_of_lt hσ hμ hv hvu, min_eq_right hvu.le]
    refine le_trans ?_ (key v hv)
    rw [mul_div_assoc]
    refine mul_le_of_le_one_left (div_nonneg (sub_nonneg.2 ?_) hμ.le) ?_
    · rw [exp_le_one_iff, neg_nonpos]
      positivity
    · rw [exp_le_one_iff, neg_nonpos]
      exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two hμ.le) (by linarith)) (sq_nonneg σ)

theorem greenVar_nonneg {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ greenVar σ μ u v :=
  setIntegral_nonneg measurableSet_Ioi fun t _ => killedDensVar_nonneg hσ μ t hu hv

/-- **The occupation identity**: `∫_0^∞ E[f(V_t); t < τ] dt = ∫_0^∞ G_μ(u,v) f(v) dv` for `V_t = u + μt + σw_t`,
`u ≥ 0`, `σ, μ > 0`, Borel `f ≥ 0`. -/
theorem lintegral_greenVar_eq {σ μ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ) {u : ℝ} (hu : 0 ≤ u) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ t in Ioi (0 : ℝ), ∫⁻ w in {w : C(ℝ≥0, ℝ) | ∀ s ≤ t.toNNReal, 0 < u + μ * s + σ * w s},
        f (u + μ * t + σ * w t.toNNReal) ∂BouRabeeGwynne.realWienerLaw =
      ∫⁻ v in Ioi 0, ENNReal.ofReal (greenVar σ μ u v) * f v := by
  have h1 : ∀ t ∈ Ioi (0 : ℝ),
      ∫⁻ w in {w : C(ℝ≥0, ℝ) | ∀ s ≤ t.toNNReal, 0 < u + μ * s + σ * w s},
        f (u + μ * t + σ * w t.toNNReal) ∂BouRabeeGwynne.realWienerLaw =
        ∫⁻ v in Ioi (0 : ℝ), f v * ENNReal.ofReal (killedDensVar σ μ t u v) := by
    intro t ht
    have ht0 : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.2 ht
    have h := setLIntegral_survVar_eq hσ μ u ht0 hf
    rw [Real.coe_toNNReal t (le_of_lt ht)] at h
    exact h
  rw [setLIntegral_congr_fun measurableSet_Ioi h1]
  have hk : Measurable fun p : ℝ × ℝ => killedDensVar σ μ p.1 u p.2 :=
    (measurable_killedDensVar_uncurry σ μ).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hmeas : Measurable fun p : ℝ × ℝ => f p.2 * ENNReal.ofReal (killedDensVar σ μ p.1 u p.2) :=
    (hf.comp measurable_snd).mul hk.ennreal_ofReal
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
  have hv0 : 0 ≤ v := le_of_lt hv
  have hkt : Measurable fun t => ENNReal.ofReal (killedDensVar σ μ t u v) :=
    ((measurable_killedDensVar_uncurry σ μ).comp
      (measurable_id.prodMk (measurable_const.prodMk measurable_const))).ennreal_ofReal
  rw [lintegral_const_mul _ hkt, greenVar, ofReal_integral_eq_lintegral_ofReal (integrableOn_killedDensVar hσ hμ u v)
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t _ => killedDensVar_nonneg hσ μ t hu hv0)), mul_comm]

end MinkowskiContent.Killed
