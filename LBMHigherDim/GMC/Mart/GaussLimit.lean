import Mathlib

/-!
# Almost-sure limits of centred Gaussian variables (blueprint L1, proof of Proposition L1.10)

* `hasLaw_gaussianReal_of_tendsto_ae`: if `U_k ∼ N(0, v_k)` and `U_k → V` a.s., then `v_k` converges to some `w` and
  `V ∼ N(0, w)` (characteristic functions: `E e^{itU_k} = e^{−v_k t²/2} → E e^{itV}`, continuous at `0`);
* `isGaussianProcess_sumElim_of_tendsto_ae`: a centred Gaussian process `W` together with one extra coordinate `U_k`
  stays jointly Gaussian when `U_k → V` a.s.

These are the two Gaussian-space facts behind the conditioning step of Proposition L1.10 for an arbitrary Gaussian
martingale approximation (`GMC/Mart/GaussCond.lean`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Complex
open scoped ENNReal NNReal

namespace LBMHigherDim

section Limit

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem charFun_gaussianReal_zero (v : ℝ≥0) (t : ℝ) :
    charFun (gaussianReal 0 v) t = ((Real.exp (-(v * t ^ 2 / 2)) : ℝ) : ℂ) := by
  rw [charFun_gaussianReal, ofReal_exp]
  congr 1
  push_cast
  ring

omit [IsProbabilityMeasure P] in
/-- `charFun (P.map U) t = E e^{itU}`. -/
theorem charFun_map_eq_integral {U : Ω → ℝ} (hU : AEMeasurable U P) (t : ℝ) :
    charFun (P.map U) t = ∫ ω, cexp (t * U ω * I) ∂P := by
  rw [charFun_apply_real, integral_map hU (by fun_prop)]

theorem tendsto_integral_cexp_of_tendsto_ae {U : ℕ → Ω → ℝ} {V : Ω → ℝ} (hU : ∀ k, AEMeasurable (U k) P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun k => U k ω) atTop (𝓝 (V ω))) (t : ℝ) :
    Tendsto (fun k => ∫ ω, cexp (t * U k ω * I) ∂P) atTop (𝓝 (∫ ω, cexp (t * V ω * I) ∂P)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun k => ?_) (integrable_const _)
    (fun k => ae_of_all _ fun ω => ?_) ?_
  · exact ((by fun_prop : Continuous fun x : ℝ => cexp (t * x * I)).measurable.comp_aemeasurable
      (hU k)).aestronglyMeasurable
  · have : (t : ℂ) * U k ω * I = ((t * U k ω : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, norm_exp_ofReal_mul_I]
  · filter_upwards [hlim] with ω hω
    exact ((by fun_prop : Continuous fun x : ℝ => cexp (t * x * I)).tendsto _).comp hω

/-- **An a.s. limit of centred Gaussian variables is a centred Gaussian variable, and the variances converge.** -/
theorem hasLaw_gaussianReal_of_tendsto_ae {U : ℕ → Ω → ℝ} {V : Ω → ℝ} {v : ℕ → ℝ≥0}
    (hU : ∀ k, HasLaw (U k) (gaussianReal 0 (v k)) P) (hV : AEMeasurable V P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun k => U k ω) atTop (𝓝 (V ω))) :
    ∃ w : ℝ≥0, Tendsto v atTop (𝓝 w) ∧ HasLaw V (gaussianReal 0 w) P := by
  set φ := charFun (P.map V) with hφ
  have hconv : ∀ t : ℝ, Tendsto (fun k => ((Real.exp (-(v k * t ^ 2 / 2)) : ℝ) : ℂ)) atTop (𝓝 (φ t)) := by
    intro t
    have e : ∀ k, ((Real.exp (-(v k * t ^ 2 / 2)) : ℝ) : ℂ) = ∫ ω, cexp (t * U k ω * I) ∂P := fun k => by
      rw [← charFun_gaussianReal_zero, ← (hU k).map_eq, charFun_map_eq_integral (hU k).aemeasurable]
    simp_rw [e, hφ, charFun_map_eq_integral hV]
    exact tendsto_integral_cexp_of_tendsto_ae (fun k => (hU k).aemeasurable) hlim t
  have : IsProbabilityMeasure (P.map V) := (Measure.isProbabilityMeasure_map_iff hV).2 inferInstance
  have hφc : Continuous φ := continuous_charFun
  have hφ0 : φ 0 = 1 := by simp [hφ]
  -- a point `t₀ ≠ 0` with `‖φ t₀ − 1‖ < 1/2`
  obtain ⟨t₀, ht₀, hφt₀⟩ : ∃ t₀ : ℝ, 0 < t₀ ∧ ‖φ t₀ - 1‖ < 1 / 2 := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ‖φ t - 1‖ < 1 / 2 := by
      have := (hφc.tendsto 0).sub_const 1
      rw [hφ0, sub_self] at this
      exact (this.norm.eventually (gt_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 1 / 2))).mono fun t ht => by
        simpa using ht
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨ε / 2, by positivity, hball ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  set c := (φ t₀).re with hc
  have hc_half : 1 / 2 < c := by
    have h1 : |(φ t₀ - 1).re| ≤ ‖φ t₀ - 1‖ := abs_re_le_norm _
    rw [sub_re, one_re] at h1
    have h2 := (abs_lt.1 (lt_of_le_of_lt h1 hφt₀)).1
    rw [hc]
    linarith
  have hre : Tendsto (fun k => Real.exp (-(v k * t₀ ^ 2 / 2))) atTop (𝓝 c) := by
    refine ((continuous_re.tendsto _).comp (hconv t₀)).congr fun k => ?_
    simp only [Function.comp_apply, Complex.ofReal_re]
  have hlog : Tendsto (fun k => -(v k * t₀ ^ 2 / 2)) atTop (𝓝 (Real.log c)) := by
    have := (Real.continuousAt_log (by linarith : c ≠ 0)).tendsto.comp hre
    simpa [Function.comp_def, Real.log_exp] using this
  set w₀ : ℝ := -2 * Real.log c / t₀ ^ 2 with hw₀
  have hvlim : Tendsto (fun k => (v k : ℝ)) atTop (𝓝 w₀) := by
    have ht2 : t₀ ^ 2 ≠ 0 := by positivity
    have e : (fun k => (v k : ℝ)) = fun k => -2 * (-(v k * t₀ ^ 2 / 2)) / t₀ ^ 2 := by
      funext k; field_simp
    rw [e]
    exact ((hlog.const_mul (-2)).div_const _)
  have hw0 : 0 ≤ w₀ := ge_of_tendsto' hvlim fun k => (v k).2
  set w : ℝ≥0 := ⟨w₀, hw0⟩
  refine ⟨w, NNReal.tendsto_coe.1 hvlim, ⟨hV, ?_⟩⟩
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_gaussianReal_zero]
  refine tendsto_nhds_unique (hconv t) ?_
  refine (continuous_ofReal.tendsto _).comp (Real.continuous_exp.tendsto _ |>.comp ?_)
  exact ((hvlim.mul_const (t ^ 2)).div_const 2).neg

end Limit

section Process

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {T : Type*}

omit [IsProbabilityMeasure P] in
/-- The mean of a continuous linear form of a centred Gaussian vector is `0`. -/
theorem integral_clm_comp_eq_zero {ι : Type*} [Fintype ι] {X : Ω → ι → ℝ} (hX : HasGaussianLaw X P)
    (h0 : ∀ i, ∫ ω, X ω i ∂P = 0) (L : (ι → ℝ) →L[ℝ] ℝ) : ∫ ω, L (X ω) ∂P = 0 := by
  have hi : Integrable X P := hX.integrable
  have hz : ∫ ω, X ω ∂P = 0 := by
    funext i
    have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).integral_comp_comm hi
    simp only [ContinuousLinearMap.proj_apply] at this
    rw [Pi.zero_apply, ← this, h0 i]
  rw [L.integral_comp_comm hi, hz, map_zero]

/-- **Closure of a centred Gaussian process under a.s. limits of one extra coordinate.** -/
theorem isGaussianProcess_sumElim_of_tendsto_ae {W : T → Ω → ℝ} {U : ℕ → Ω → ℝ} {V : Ω → ℝ}
    (hk : ∀ k, IsGaussianProcess (Sum.elim (fun _ : Unit => U k) W) P) (hW0 : ∀ t, ∫ ω, W t ω ∂P = 0)
    (hU0 : ∀ k, ∫ ω, U k ω ∂P = 0) (hWm : ∀ t, AEMeasurable (W t) P) (hV : AEMeasurable V P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun k => U k ω) atTop (𝓝 (V ω))) :
    IsGaussianProcess (Sum.elim (fun _ : Unit => V) W) P := by
  refine ⟨fun I => ?_⟩
  set Q : ℕ → Unit ⊕ T → Ω → ℝ := fun k => Sum.elim (fun _ : Unit => U k) W
  set Q' : Unit ⊕ T → Ω → ℝ := Sum.elim (fun _ : Unit => V) W
  set X : ℕ → Ω → I → ℝ := fun k ω => I.restrict (Q k · ω)
  set Y : Ω → I → ℝ := fun ω => I.restrict (Q' · ω)
  have hQ'm : ∀ i, AEMeasurable (Q' i) P := by
    rintro (u | t)
    · exact hV
    · exact hWm t
  have hYm : AEMeasurable Y P := AEMeasurable.of_eval fun i => hQ'm i.1
  have hX : ∀ k, HasGaussianLaw (X k) P := fun k => (hk k).hasGaussianLaw I
  have hX0 : ∀ k (i : I), ∫ ω, X k ω i ∂P = 0 := by
    rintro k ⟨(u | t), hi⟩
    · exact hU0 k
    · exact hW0 t
  have hXY : ∀ᵐ ω ∂P, Tendsto (fun k => X k ω) atTop (𝓝 (Y ω)) := by
    filter_upwards [hlim] with ω hω
    refine tendsto_pi_nhds.2 fun i => ?_
    rcases i with ⟨(u | t), hi⟩
    · exact hω
    · exact tendsto_const_nhds
  refine ⟨hYm, isGaussian_of_map_eq_gaussianReal fun L => ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable L.continuous.aemeasurable hYm]
  have hLX : ∀ k, HasLaw (fun ω => L (X k ω)) (gaussianReal 0 (Var[fun ω => L (X k ω); P]).toNNReal) P := by
    intro k
    have hG := (hX k).map_fun L
    refine ⟨hG.aemeasurable, ?_⟩
    rw [hG.map_eq_gaussianReal, integral_clm_comp_eq_zero (hX k) (hX0 k) L]
  obtain ⟨w, -, hw⟩ := hasLaw_gaussianReal_of_tendsto_ae hLX (L.continuous.measurable.comp_aemeasurable hYm)
    (hXY.mono fun ω hω => (L.continuous.tendsto _).comp hω)
  exact ⟨0, w, hw.map_eq⟩

end Process

end LBMHigherDim
