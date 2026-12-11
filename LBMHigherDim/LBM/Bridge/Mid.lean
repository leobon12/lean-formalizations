import LBMHigherDim.LBM.Bridge.Tail

/-!
# Theorem 5.15 (D3), part 3: the stopped clock is continuous in the endpoints (blueprint L2, proof of (D3), step (ii))

For `0 < r < t` and bounded continuous `f` on `C([0,t], ℝ)`, `(x,y) ↦ E_{x,y,t}[f(E F)]`, `E F = F(· ∧ r)`, is continuous
(`tendsto_integral_stretch`): by (AC) at time `r` it equals `E_x[f(E F) p_{t−r}(B_r, y)]/p_t(x,y)` (`integral_bridge_eq`),
the numerator is `E_x[Ψ_y((B_s, F_s)_{s ≤ r})]` for the bounded continuous `Ψ_y = midBCF` (`integral_mid_eq`), continuous
in `x` by (B5) (`clockStartContInput`) and uniformly continuous in `y` since the Gaussian kernel is uniformly continuous
(`eventually_heat_close`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace LBMHigherDim.BridgeClock

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ} {ν : Measure (Euc d)}

/-- **(AC) for real functions**: for `s < t` and `𝓕⁰_s`-strongly measurable `G`,
`E_{x,y,t}[G] = E_x[G p_{t−s}(B_s,y)]/p_t(x,y)`. -/
theorem integral_bridge_eq (x y : Euc d) {s t : ℝ≥0} (hst : s < t) {G : BrownianPath d → ℝ}
    (hG : StronglyMeasurable[pathSigma d s] G) :
    ∫ ω, G ω ∂(bridge x y t) = (∫ ω, G ω * heat (t - s) (ω s) y ∂(bm x)) / heat t x y := by
  have hm : pathSigma d s ≤ (inferInstance : MeasurableSpace (BrownianPath d)) := pathSigma_le d s
  have htR : (0 : ℝ) < t := by exact_mod_cast lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ s) hst
  have hts : (0 : ℝ) < (t : ℝ) - s := sub_pos.mpr (by exact_mod_cast hst)
  have hev : Measurable[pathSigma d s] fun ω : BrownianPath d => ω s := measurable_eval_pathSigma le_rfl
  have hh : Measurable fun z : Euc d => ENNReal.ofReal (heat (t - s) z y / heat t x y) := by
    have := (measurable_heat_uncurry ((t : ℝ) - s)).comp (measurable_id.prodMk (measurable_const (a := y)))
    exact ENNReal.measurable_ofReal.comp (this.div_const _)
  set D : BrownianPath d → ℝ≥0∞ := fun ω => ENNReal.ofReal (heat (t - s) (ω s) y / heat t x y) with hD
  have hDm : Measurable[pathSigma d s] D := hh.comp hev
  have htrim : (bridge x y t).trim hm = ((bm x).withDensity D).trim hm := by
    refine @Measure.ext _ (pathSigma d s) _ _ fun A hA => ?_
    rw [trim_measurableSet_eq hm hA, trim_measurableSet_eq hm hA, withDensity_apply _ (hm _ hA)]
    exact bridge_eq_withDensity' x y hst hA
  rw [integral_trim hm hG, htrim, ← integral_trim hm hG,
    integral_withDensity_eq_integral_toReal_smul (hDm.mono hm le_rfl) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [hD, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (div_nonneg (heat_pos hts _ _).le (heat_pos htR _ _).le)]
  ring

theorem continuous_heat_left (u : ℝ) (y : Euc d) : Continuous fun z : Euc d => heat u z y := by
  unfold heat Copy.heatK; fun_prop

/-- The Gaussian kernel is uniformly continuous: `sup_z |p_u(z,y) − p_u(z,y₀)| → 0` as `y → y₀`. -/
theorem eventually_heat_close {u : ℝ} (hu : 0 < u) (y₀ : Euc d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 y₀, ∀ z, |heat u z y - heat u z y₀| < ε := by
  set φ : Euc d → ℝ := fun w => Copy.heatK u w with hφ
  have hφc : Continuous φ := by rw [hφ]; unfold Copy.heatK; fun_prop
  have hlim : Tendsto φ (cocompact (Euc d)) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    have h1 : Tendsto (fun w : Euc d => ‖w‖ ^ 2 / (2 * u)) (Bornology.cobounded (Euc d)) atTop :=
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cobounded_atTop).atTop_div_const (by positivity)
    have h2 := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)).const_mul
      ((2 * Real.pi * u) ^ (-(d : ℝ) / 2))
    rw [mul_zero] at h2
    refine h2.congr fun w => ?_
    simp only [hφ, Copy.heatK, Function.comp_apply, neg_div]
  obtain ⟨δ, hδ, hδφ⟩ := Metric.uniformContinuous_iff.mp (hφc.uniformContinuous_of_tendsto_cocompact hlim) ε hε
  filter_upwards [Metric.ball_mem_nhds y₀ hδ] with y hy z
  have hd : dist (z - y) (z - y₀) < δ := by rw [dist_sub_left]; exact Metric.mem_ball.mp hy
  have := hδφ hd
  rwa [Real.dist_eq] at this

/-- The pair path `(B_s, F_s)_{s ≤ r}` with the measurable clock version. -/
noncomputable def pathVer (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] (r : ℝ≥0) (b : BrownianPath d) :
    C(Icc (0 : ℝ≥0) r, Euc d × ℝ) :=
  ⟨fun s => (b s, clockVer ν r b s), (b.continuous.comp continuous_subtype_val).prodMk (clockVer ν r b).continuous⟩

/-- `Γ ↦ f(Γ₂(· ∧ r)) p_{t−r}(Γ₁(r), y)` on `C([0,r], ℝ^d × ℝ)`. -/
noncomputable def midFun (t r : ℝ≥0) (f : C(Icc (0 : ℝ≥0) t, ℝ) →ᵇ ℝ) (y : Euc d)
    (γ : C(Icc (0 : ℝ≥0) r, Euc d × ℝ)) : ℝ :=
  f (stretch t r ((ContinuousMap.snd).comp γ)) * heat ((t : ℝ) - r) (γ ⟨r, zero_le, le_rfl⟩).1 y

section Mid

variable [IsLocallyFiniteMeasure ν]

theorem measurable_pathVer (r : ℝ≥0) : Measurable (pathVer (d := d) ν r) := by
  refine ContinuousMap.measurable_iff_eval.2 fun s => ?_
  exact (measurable_eval_path (s : ℝ≥0)).prodMk ((ContinuousMap.measurable_eval s).comp (measurable_clockVer r))

theorem pathClockOn_eq_pathVer {r : ℝ≥0} {b : BrownianPath d} (h : CauchyOn ν r b) :
    pathClockOn ν r b = pathVer ν r b := by
  ext s <;> simp [pathClockOn_apply h, pathVer, clockVer_apply h]

theorem continuous_midFun (t r : ℝ≥0) (f : C(Icc (0 : ℝ≥0) t, ℝ) →ᵇ ℝ) (y : Euc d) :
    Continuous (midFun t r f y) := by
  unfold midFun
  refine (f.continuous.comp ((continuous_stretch t r).comp (ContinuousMap.continuous_postcomp _))).mul ?_
  exact (continuous_heat_left _ y).comp (continuous_fst.comp (continuous_eval_const _))

theorem abs_midFun_le {t r : ℝ≥0} (hrt : r < t) (f : C(Icc (0 : ℝ≥0) t, ℝ) →ᵇ ℝ) (y : Euc d)
    (γ : C(Icc (0 : ℝ≥0) r, Euc d × ℝ)) :
    |midFun t r f y γ| ≤ ‖f‖ * (2 * Real.pi * ((t : ℝ) - r)) ^ (-(d : ℝ) / 2) := by
  have hts : (0 : ℝ) < (t : ℝ) - r := sub_pos.mpr (by exact_mod_cast hrt)
  unfold midFun
  rw [abs_mul, abs_of_pos (heat_pos hts _ _)]
  exact mul_le_mul (f.norm_coe_le_norm _) (heat_le hts _ _) (heat_pos hts _ _).le (norm_nonneg _)

/-- `midFun` as a bounded continuous function. -/
noncomputable def midBCF {t r : ℝ≥0} (hrt : r < t) (f : C(Icc (0 : ℝ≥0) t, ℝ) →ᵇ ℝ) (y : Euc d) :
    C(Icc (0 : ℝ≥0) r, Euc d × ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨midFun t r f y, continuous_midFun t r f y⟩
    (2 * (‖f‖ * (2 * Real.pi * ((t : ℝ) - r)) ^ (-(d : ℝ) / 2))) fun a b => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      have h1 := abs_midFun_le hrt f y a
      have h2 := abs_midFun_le hrt f y b
      calc |midFun t r f y a - midFun t r f y b| ≤ |midFun t r f y a| + |midFun t r f y b| := abs_sub _ _
        _ ≤ _ := by linarith

theorem midBCF_apply {t r : ℝ≥0} (hrt : r < t) (f : C(Icc (0 : ℝ≥0) t, ℝ) →ᵇ ℝ) (y : Euc d)
    (γ : C(Icc (0 : ℝ≥0) r, Euc d × ℝ)) : midBCF hrt f y γ = midFun t r f y γ := rfl

end Mid

theorem ae_bm_cauchyOn (hd : 2 ≤ d) (hν : IsTCMeasure ν) (x : Euc d) (T : ℝ≥0) :
    ∀ᵐ b ∂(bm x), CauchyOn ν T b := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (bm_halfGood_compl hd hν T x)] with b hb
  exact (not_not.mp hb).1

theorem continuous_heat_uncurry (u : ℝ) : Continuous fun p : Euc d × Euc d => heat u p.1 p.2 := by
  unfold heat Copy.heatK; fun_prop

section Mid2

variable [IsLocallyFiniteMeasure ν]

/-- `E_{x,y,t}[f(E F)] = E_x[Ψ_y((B_s,F_s)_{s≤r})]/p_t(x,y)` (step (ii) of (D3)). -/
theorem integral_stretch_eq (hd : 2 ≤ d) (hν : IsTCMeasure ν) {t r : ℝ≥0} (hrt : r < t)
    (f : C(Icc (0 : ℝ≥0) t, ℝ) →ᵇ ℝ) (x y : Euc d) :
    ∫ b, f (stretch t r (clockVer ν r b)) ∂(bridge x y t) =
      (∫ b, midBCF hrt f y (pathClockOn ν r b) ∂(bm x)) / heat t x y := by
  have hG : StronglyMeasurable[pathSigma d r] fun b => f (stretch t r (clockVer ν r b)) := by
    refine Measurable.stronglyMeasurable ?_
    refine PCAF.measurable_pathSigma_of_stop ?_ fun b => by
      change f (stretch t r (clockVer ν r (stopPath r b))) = _
      rw [clockVer_stopPath]
    exact f.continuous.measurable.comp ((continuous_stretch t r).measurable.comp (measurable_clockVer r))
  rw [integral_bridge_eq x y hrt hG]
  congr 1
  refine integral_congr_ae ((ae_bm_cauchyOn hd hν x r).mono fun b hb => ?_)
  show f (stretch t r (clockVer ν r b)) * heat _ (b r) y = midBCF hrt f y (pathClockOn ν r b)
  rw [midBCF_apply, pathClockOn_eq_pathVer hb]
  have e : (ContinuousMap.snd).comp (pathVer ν r b) = clockVer ν r b := by ext s; rfl
  simp only [midFun, e]
  rfl

theorem integrable_midBCF {t r : ℝ≥0} (hd : 2 ≤ d) (hν : IsTCMeasure ν) (hrt : r < t)
    (f : C(Icc (0 : ℝ≥0) t, ℝ) →ᵇ ℝ) (x y : Euc d) :
    Integrable (fun b => midBCF hrt f y (pathClockOn ν r b)) (bm x) := by
  have hm : AEStronglyMeasurable (fun b => midBCF hrt f y (pathClockOn ν r b)) (bm x) := by
    refine ((midBCF hrt f y).continuous.measurable.comp (measurable_pathVer (ν := ν) r)).aestronglyMeasurable.congr ?_
    filter_upwards [ae_bm_cauchyOn hd hν x r] with b hb
    simp only [Function.comp_apply, pathClockOn_eq_pathVer hb]
  exact Integrable.of_bound hm ‖midBCF hrt f y‖ (ae_of_all _ fun b => (midBCF hrt f y).norm_coe_le_norm _)

/-- Joint continuity of `(x,y) ↦ E_x[Ψ_y((B_s,F_s)_{s≤r})]` (by (B5) and the uniform continuity of the kernel). -/
theorem tendsto_integral_mid (hd : 2 ≤ d) (hν : IsTCMeasure ν) {t r : ℝ≥0} (hr : 0 < r) (hrt : r < t)
    (f : C(Icc (0 : ℝ≥0) t, ℝ) →ᵇ ℝ) (p₀ : Euc d × Euc d) :
    Tendsto (fun p : Euc d × Euc d => ∫ b, midBCF hrt f p.2 (pathClockOn ν r b) ∂(bm p.1)) (𝓝 p₀)
      (𝓝 (∫ b, midBCF hrt f p₀.2 (pathClockOn ν r b) ∂(bm p₀.1))) := by
  set J : Euc d → ℝ := fun x => ∫ b, midBCF hrt f p₀.2 (pathClockOn ν r b) ∂(bm x) with hJdef
  have hJ : Continuous J := clockStartContInput hd ν hν.1 r hr (midBCF hrt f p₀.2)
  have hJt : Tendsto (fun p : Euc d × Euc d => J p.1) (𝓝 p₀) (𝓝 (J p₀.1)) :=
    (hJ.tendsto _).comp (continuous_fst.tendsto p₀)
  have hts : (0 : ℝ) < (t : ℝ) - r := sub_pos.mpr (by exact_mod_cast hrt)
  have hdiff : Tendsto (fun p : Euc d × Euc d =>
      (∫ b, midBCF hrt f p.2 (pathClockOn ν r b) ∂(bm p.1)) - J p.1) (𝓝 p₀) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set ε' := ε / (‖f‖ + 1) with hε'def
    have hε' : 0 < ε' := by positivity
    filter_upwards [(continuous_snd.tendsto p₀).eventually (eventually_heat_close hts p₀.2 hε')] with p hp
    rw [Real.dist_eq, sub_zero, hJdef]
    simp only
    rw [← integral_sub (integrable_midBCF hd hν hrt f _ _) (integrable_midBCF hd hν hrt f _ _)]
    have hb : ∀ b, ‖midBCF hrt f p.2 (pathClockOn ν r b) - midBCF hrt f p₀.2 (pathClockOn ν r b)‖ ≤ ‖f‖ * ε' := by
      intro b
      simp only [midBCF_apply, midFun, ← mul_sub, norm_mul, Real.norm_eq_abs]
      exact mul_le_mul (f.norm_coe_le_norm _) (hp _).le (abs_nonneg _) (norm_nonneg _)
    have h1 := norm_integral_le_of_norm_le_const (μ := bm p.1) (ae_of_all _ hb)
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at h1
    refine h1.trans_lt ?_
    rw [hε'def, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg f]
  have := hdiff.add hJt
  rw [zero_add] at this
  exact this.congr fun p => by ring

/-- **Step (ii) of (D3)**: for `0 < r < t`, `(x,y) ↦ E_{x,y,t}[f(F(· ∧ r))]` is continuous. -/
theorem tendsto_integral_stretch (hd : 2 ≤ d) (hν : IsTCMeasure ν) {t r : ℝ≥0} (hr : 0 < r) (hrt : r < t)
    (f : C(Icc (0 : ℝ≥0) t, ℝ) →ᵇ ℝ) (p₀ : Euc d × Euc d) :
    Tendsto (fun p : Euc d × Euc d => ∫ b, f (stretch t r (clockVer ν r b)) ∂(bridge p.1 p.2 t)) (𝓝 p₀)
      (𝓝 (∫ b, f (stretch t r (clockVer ν r b)) ∂(bridge p₀.1 p₀.2 t))) := by
  have htR : (0 : ℝ) < t := by exact_mod_cast hr.trans hrt
  simp_rw [integral_stretch_eq hd hν hrt f]
  exact (tendsto_integral_mid hd hν hr hrt f p₀).div ((continuous_heat_uncurry (t : ℝ)).tendsto p₀)
    (heat_pos htR _ _).ne'

end Mid2

end LBMHigherDim.BridgeClock
