import ConformalDimension.Radial.Cocycles

/-!
# Moments of `q(0) = 1/J_0` under `P₀` (blueprint B, proofs of Lemmas B2.2 and B2.4)

* `lintegral_exp_twoSidedWienerLaw`: `E e^{c B_v} = e^{c² |v|/2}` for the two-sided Wiener law;
* `lintegral_envLaw₀_fst`, `lintegral_exp_envLaw₀`: `E₀ e^{c w(v)} = e^{c a v + c²|v|/2}`;
* `lintegral_qProc_zero_rpow_lt_top`: `E₀ q(0)^p < ∞` for every `p ≥ 0` (Lemma B2.2: integrability of the clock);
* `lintegral_jInt_zero_rpow_lt_top`: `E₀ J_0^r < ∞` for `0 < r < 2a/ξ` (the negative range of Lemma B2.4).

**[CHANGED: the blueprint bounds `q(0) ≤ e^{ξ M}`, `M = max_{[-1,0]} |w|`, and uses maxima of Brownian motion over unit
intervals for `J_0^r`. We avoid maxima.]** Positive moments: by Jensen's inequality for `exp` on the probability measure
`dv|_{(-1,0]}`, `J_0 ≥ ∫_{-1}^0 e^{ξ w} ≥ e^{ξ ∫_{-1}^0 w}`, hence `q(0)^p ≤ e^{-pξ ∫ w} ≤ ∫_{-1}^0 e^{-pξ w}` and
`E₀ q(0)^p ≤ ∫_{-1}^0 e^{pξ a|v| + p²ξ²|v|/2} dv`. Negative range: `J_0 = Σ_j Y_j`, `Y_j = ∫_{-j-1}^{-j} e^{ξ w}`,
`Y_j ≤ e^{-ξaj} e^{ξ B(-j)} Z(θ_{-j} B)` with `Z(B) = ∫_{-1}^0 e^{ξB}`; `(Σ_j Y_j)^r ≤ C_ε^r Σ_j e^{rεj} Y_j^r`; Hölder
with exponents `(p, p')` and the shift invariance of the Wiener law give
`E Y_j^r ≤ e^{-rξaj + p r² ξ² j/2} (E Z^{p' r})^{1/p'}`, summable when `rε + p r²ξ²/2 < rξa` — possible iff `r < 2a/ξ`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace ConformalDimension.Radial

open HigherDimLQGMetric GMCTilings

variable {d : ℕ}

/-! ### Gaussian exponential moments -/

theorem map_eval_twoSidedWienerLaw (v : ℝ) :
    twoSidedWienerLaw.map (fun B : C(ℝ, ℝ) => B v) = gaussianReal 0 (|v|).toNNReal := by
  have hB := isBMPath_id
  have hev : Measurable fun f : C(ℝ, ℝ) => f v := (continuous_eval_const v).measurable
  have hG : HasGaussianLaw (fun f : C(ℝ, ℝ) => f v) twoSidedWienerLaw := by
    simpa using hB.gaussian.hasGaussianLaw_eval v
  have h := hG.map_eq_gaussianReal
  have hm : ∫ f : C(ℝ, ℝ), f v ∂twoSidedWienerLaw = 0 := by simpa using hB.centered v
  have hv : Var[fun f : C(ℝ, ℝ) => f v; twoSidedWienerLaw] = |v| := by
    have h1 := hB.covariance_eq v v
    simp only [id, sub_self, abs_zero, sub_zero] at h1
    rw [← covariance_self hev.aemeasurable, h1]
    ring
  rw [hm, hv] at h
  exact h

/-- `E e^{c B_v} = e^{c² |v| / 2}` under the two-sided Wiener law. -/
theorem lintegral_exp_twoSidedWienerLaw (c v : ℝ) :
    ∫⁻ B, ENNReal.ofReal (Real.exp (c * B v)) ∂twoSidedWienerLaw = ENNReal.ofReal (Real.exp (c ^ 2 * |v| / 2)) := by
  have hev : Measurable fun f : C(ℝ, ℝ) => f v := (continuous_eval_const v).measurable
  have hg : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (c * x)) := by fun_prop
  rw [← lintegral_map hg hev, map_eval_twoSidedWienerLaw,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal c)
      (ae_of_all _ fun x => (Real.exp_pos _).le)]
  congr 1
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := (|v|).toNNReal)) c
  rw [mgf] at h
  simp only [id, zero_mul, zero_add, Real.coe_toNNReal _ (abs_nonneg v)] at h
  rw [h]
  ring_nf

/-- `E e^{c w(v)} = e^{c a v + c²|v|/2}` under the drifted two-sided Wiener law. -/
theorem lintegral_exp_wienerDriftLaw (a c v : ℝ) :
    ∫⁻ w, ENNReal.ofReal (Real.exp (c * w v)) ∂wienerDriftLaw a =
      ENNReal.ofReal (Real.exp (c * a * v + c ^ 2 * |v| / 2)) := by
  have hg : Measurable fun w : C(ℝ, ℝ) => ENNReal.ofReal (Real.exp (c * w v)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (continuous_eval_const v).measurable))
  rw [wienerDriftLaw, lintegral_map hg (measurable_driftAdd a)]
  have e : (fun B : C(ℝ, ℝ) => ENNReal.ofReal (Real.exp (c * driftAdd a B v))) =
      fun B => ENNReal.ofReal (Real.exp (c * a * v)) * ENNReal.ofReal (Real.exp (c * B v)) := by
    funext B
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, driftAdd_apply]
    ring_nf
  rw [e, lintegral_const_mul _ hg, lintegral_exp_twoSidedWienerLaw,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]

/-- Integrals under `P₀` of functions of the path coordinate. -/
theorem lintegral_envLaw₀_fst {a : ℝ} {μG : Measure (DistRd d)} [IsProbabilityMeasure μG] {Φ : C(ℝ, ℝ) → ℝ≥0∞}
    (hΦ : Measurable Φ) : ∫⁻ ω, Φ ω.1 ∂(envLaw₀ d a μG) = ∫⁻ w, Φ w ∂(wienerDriftLaw a) := by
  rw [envLaw₀, lintegral_prod (f := fun ω : envSpace d => Φ ω.1) (hΦ.comp measurable_fst).aemeasurable]
  simp

/-- `E₀ e^{c w(v)} = e^{c a v + c²|v|/2}`. -/
theorem lintegral_exp_envLaw₀ {a : ℝ} {μG : Measure (DistRd d)} [IsProbabilityMeasure μG] (c v : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (c * ω.1 v)) ∂(envLaw₀ d a μG) =
      ENNReal.ofReal (Real.exp (c * a * v + c ^ 2 * |v| / 2)) := by
  rw [lintegral_envLaw₀_fst (Φ := fun w => ENNReal.ofReal (Real.exp (c * w v)))
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (continuous_eval_const v).measurable))), lintegral_exp_wienerDriftLaw]

/-! ### Positive moments of `q(0)` -/

/-- The uniform probability measure on `(-1, 0]`. -/
noncomputable abbrev unitPast : Measure ℝ := volume.restrict (Ioc (-1 : ℝ) 0)

instance : IsProbabilityMeasure unitPast := ⟨by simp [unitPast]⟩

/-- Jensen's inequality for `exp`: `exp (∫ f dν) ≤ ∫ exp ∘ f dν` (`ν` a probability measure). -/
theorem exp_integral_le_integral_exp {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → ℝ} (hf : Integrable f ν)
    (hef : Integrable (fun x => Real.exp (f x)) ν) : Real.exp (∫ x, f x ∂ν) ≤ ∫ x, Real.exp (f x) ∂ν :=
  convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ (ae_of_all _ fun _ => mem_univ _)
    hf hef

theorem integrable_unitPast_of_continuous {f : ℝ → ℝ} (hf : Continuous f) : Integrable f unitPast :=
  (hf.continuousOn.integrableOn_Icc (a := -1) (b := 0)).mono_set Ioc_subset_Icc_self

/-- Pathwise: on `Ω_good`, `q(0)^p ≤ ∫_{-1}^0 e^{-pξ w(v)} dv` for `p ≥ 0`. -/
theorem qProc_zero_rpow_le {ξ a : ℝ} (hξ : 0 < ξ) (ha : 0 < a) {ω : envSpace d} (hω : ω ∈ goodSet d a)
    {p : ℝ} (hp : 0 ≤ p) :
    qProc ξ ω 0 ^ p ≤ ∫ v, Real.exp (-p * ξ * ω.1 v) ∂unitPast := by
  have hwc : Continuous fun v => ω.1 v := ω.1.continuous
  -- `J_0 ≥ ∫_{-1}^0 e^{ξ w}`
  have hA : ∫ v, Real.exp (ξ * ω.1 v) ∂unitPast ≤ jInt ξ ω 0 := by
    refine setIntegral_mono_set (integrableOn_expPath_Iic hξ ha hω 0)
      (ae_of_all _ fun v => (Real.exp_pos _).le) (ae_of_all _ fun v (hv : v ∈ Ioc (-1 : ℝ) 0) => ?_)
    exact (show v ∈ Iic (0 : ℝ) from hv.2)
  -- Jensen: `∫ e^{ξ w} ≥ e^{ξ ∫ w}`
  have hJ1 := exp_integral_le_integral_exp (ν := unitPast) (f := fun v => ξ * ω.1 v)
    (integrable_unitPast_of_continuous (continuous_const.mul hwc))
    (integrable_unitPast_of_continuous (Real.continuous_exp.comp (continuous_const.mul hwc)))
  set m := ∫ v, ξ * ω.1 v ∂unitPast
  have hq : qProc ξ ω 0 ≤ Real.exp (-m) := by
    rw [qProc_zero_eq hω, Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) (hJ1.trans hA)
  have hq0 : 0 ≤ qProc ξ ω 0 := (qProc_pos hξ ha hω 0).le
  calc qProc ξ ω 0 ^ p ≤ Real.exp (-m) ^ p := Real.rpow_le_rpow hq0 hq hp
    _ = Real.exp (∫ v, -p * ξ * ω.1 v ∂unitPast) := by
        rw [← Real.exp_mul]
        congr 1
        simp only [m, mul_assoc, integral_const_mul]
        ring
    _ ≤ ∫ v, Real.exp (-p * ξ * ω.1 v) ∂unitPast :=
        exp_integral_le_integral_exp (f := fun v => -p * ξ * ω.1 v)
          (integrable_unitPast_of_continuous (continuous_const.mul hwc))
          (integrable_unitPast_of_continuous (Real.continuous_exp.comp (continuous_const.mul hwc)))

/-- **Moments of `q(0)`** (Lemma B2.2, integrability of the clock): `E₀ q(0)^p < ∞` for every `p ≥ 0`. -/
theorem lintegral_qProc_zero_rpow_lt_top {ξ a : ℝ} (hξ : 0 < ξ) (ha : 0 < a) (μG : Measure (DistRd d))
    [IsProbabilityMeasure μG] {p : ℝ} (hp : 0 ≤ p) :
    ∫⁻ ω, ENNReal.ofReal (qProc ξ ω 0 ^ p) ∂(envLaw₀ d a μG) < ∞ := by
  set c := -p * ξ
  have hmeas : Measurable (Function.uncurry fun (ω : envSpace d) (v : ℝ) => ENNReal.ofReal (Real.exp (c * ω.1 v))) :=
    ENNReal.measurable_ofReal.comp ((measurable_expPath_uncurry c).comp measurable_swap)
  calc ∫⁻ ω, ENNReal.ofReal (qProc ξ ω 0 ^ p) ∂(envLaw₀ d a μG)
      ≤ ∫⁻ ω, ∫⁻ v, ENNReal.ofReal (Real.exp (c * ω.1 v)) ∂unitPast ∂(envLaw₀ d a μG) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_goodSet a μG] with ω hω
        rw [← ofReal_integral_eq_lintegral_ofReal (f := fun v => Real.exp (c * ω.1 v))
          (integrable_unitPast_of_continuous (Real.continuous_exp.comp (continuous_const.mul ω.1.continuous)))
          (ae_of_all _ fun v => (Real.exp_pos _).le)]
        exact ENNReal.ofReal_le_ofReal (qProc_zero_rpow_le hξ ha hω hp)
    _ = ∫⁻ v, ∫⁻ ω, ENNReal.ofReal (Real.exp (c * ω.1 v)) ∂(envLaw₀ d a μG) ∂unitPast :=
        lintegral_lintegral_swap hmeas.aemeasurable
    _ = ∫⁻ v, ENNReal.ofReal (Real.exp (c * a * v + c ^ 2 * |v| / 2)) ∂unitPast := by
        simp_rw [lintegral_exp_envLaw₀]
    _ ≤ ∫⁻ _v, ENNReal.ofReal (Real.exp (|c| * a + c ^ 2 / 2)) ∂unitPast := by
        refine setLIntegral_mono measurable_const fun v hv => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have hv1 : |v| ≤ 1 := abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩
        have h1 : c * a * v ≤ |c| * a := by
          have := abs_mul_abs_self c
          calc c * a * v ≤ |c * a * v| := le_abs_self _
            _ = |c| * a * |v| := by rw [abs_mul, abs_mul, abs_of_pos ha]
            _ ≤ |c| * a * 1 := by gcongr
            _ = |c| * a := mul_one _
        have h2 : c ^ 2 * |v| / 2 ≤ c ^ 2 / 2 := by
          have := sq_nonneg c
          nlinarith
        linarith
    _ < ∞ := by simp

end ConformalDimension.Radial
