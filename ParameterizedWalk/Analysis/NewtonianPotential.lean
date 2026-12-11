import ParameterizedWalk.Analysis.NewtonianKernel
import ParameterizedWalk.Analysis.Representation
import ParameterizedWalk.Frozen.IsC1HolderOn
import ParameterizedWalk.Frozen.IsWeakSolution

/-!
# Newtonian potentials of bounded densities (Paper Prop 9.7(a), bounded densities)

For a measurable `f` with `|f| ≤ M` vanishing outside `B_R(0)` (`IsBoundedDensity f M R`), the Newtonian
potential `w = Γ * f`, `w(x) = ∫ Γ(x - y) f(y) dy` (`newtonPotential`), satisfies:
* `w ∈ C¹(ℝ^d)` with `∇w = ∫ ∇Γ(x - y) f(y) dy` (`hasFDerivAt_newtonPotential`);
* `|∇w(x) - ∇w(x')| ≤ M (5r + c_d σ_d r log⁺(ρ/(2r)))`, `r = |x - x'|`, `ρ = |x| + R`
  (`norm_newtonGradient_sub_le`), hence `∇w` is `α`-Hölder on compacts for every `α < 1`
  (`isC1HolderOn_newtonPotential`);
* `-Δw = f` in `𝒟'(ℝ^d)` (`integral_newtonPotential_mul_neg_laplacian`, in `NewtonianWeak.lean`).

Route (blueprint proof of Prop 9.7(a), with the smooth approximants `Γ^ε` instead of the `C¹` ones):
`w^ε = Γ^ε * f` is differentiable under the integral (bounded derivative), `∇w^ε → ∇w` uniformly near each
point (`∫_{B_ρ} |∇Γ^ε - ∇Γ| → 0` by dominated convergence, `|∇Γ^ε| ≤ |∇Γ|`) and `w^ε → w` pointwise
(`tendsto_integral_regularizedFundamental_mul`); Mathlib's `hasFDerivAt_of_tendstoUniformlyOnFilter`.
-/

open MeasureTheory Metric Filter Set Function
open scoped InnerProductSpace Topology ContDiff NNReal
open InnerProductSpace

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- A bounded measurable density vanishing outside `B_R(0)`: the class of densities of Paper Prop 9.7 used by
§5 (request Q9 of W3: signed bounded densities on balls). -/
structure IsBoundedDensity (f : Euc d → ℝ) (M R : ℝ) : Prop where
  measurable : Measurable f
  bound : ∀ y, |f y| ≤ M
  support : ∀ y, f y ≠ 0 → y ∈ ball (0 : Euc d) R

/-- The Newtonian potential `w(x) = ∫ Γ(x - y) f(y) dy`. -/
noncomputable def newtonPotential (d : ℕ) (f : Euc d → ℝ) (x : Euc d) : ℝ :=
  ∫ y, fundamentalSolution d (x - y) * f y

/-- Its gradient `∫ f(y) ∇Γ(x - y) dy`. -/
noncomputable def newtonGradient (d : ℕ) (f : Euc d → ℝ) (x : Euc d) : Euc d :=
  ∫ y, f y • fundamentalGradient d (x - y)

/-- The regularised potential `w^ε(x) = ∫ Γ^ε(x - y) f(y) dy`. -/
noncomputable def regularizedNewtonPotential (d : ℕ) (ε : ℝ) (f : Euc d → ℝ) (x : Euc d) : ℝ :=
  ∫ y, regularizedFundamental d ε (x - y) * f y

/-- The regularised gradient `∫ f(y) ∇Γ^ε(x - y) dy`. -/
noncomputable def regularizedNewtonGradient (d : ℕ) (ε : ℝ) (f : Euc d → ℝ) (x : Euc d) : Euc d :=
  ∫ y, f y • regularizedGradient d ε (x - y)

namespace IsBoundedDensity

variable {f : Euc d → ℝ} {M R : ℝ}

theorem bound_nonneg (hf : IsBoundedDensity f M R) : 0 ≤ M := (abs_nonneg _).trans (hf.bound 0)

theorem norm_le (hf : IsBoundedDensity f M R) (y : Euc d) : ‖f y‖ ≤ M := by
  rw [Real.norm_eq_abs]; exact hf.bound y

theorem eq_zero_of_notMem (hf : IsBoundedDensity f M R) {y : Euc d} (hy : y ∉ ball (0 : Euc d) R) :
    f y = 0 := by
  by_contra h; exact hy (hf.support y h)

theorem norm_sub_lt (hf : IsBoundedDensity f M R) {x y : Euc d} (hy : f y ≠ 0) :
    ‖x - y‖ < ‖x‖ + R := by
  have := hf.support y hy
  rw [mem_ball, dist_zero_right] at this
  calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
    _ < ‖x‖ + R := by linarith

theorem le_indicator (hf : IsBoundedDensity f M R) (y : Euc d) :
    |f y| ≤ (ball (0 : Euc d) R).indicator (fun _ => M) y := by
  by_cases hy : y ∈ ball (0 : Euc d) R
  · rw [indicator_of_mem hy]; exact hf.bound y
  · rw [indicator_of_notMem hy, hf.eq_zero_of_notMem hy, abs_zero]

theorem integrable (hf : IsBoundedDensity f M R) : Integrable f := by
  refine Integrable.mono' (g := (ball (0 : Euc d) R).indicator (fun _ => M)) ?_
    hf.measurable.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  · exact (integrable_indicator_iff measurableSet_ball).2
      (integrableOn_const measure_ball_lt_top.ne)
  · rw [Real.norm_eq_abs]; exact hf.le_indicator y

/-- A kernel integrable on the ball `B_ρ(x)` times the density is integrable when `ρ ≥ ‖x‖ + R`. -/
theorem integrable_mul (hf : IsBoundedDensity f M R) {k : Euc d → ℝ} {x : Euc d} {ρ : ℝ}
    (hk : IntegrableOn k (ball x ρ)) (hρ : ‖x‖ + R ≤ ρ) : Integrable (fun y => k y * f y) := by
  have hint : Integrable ((ball x ρ).indicator k) := (integrable_indicator_iff measurableSet_ball).2 hk
  refine (hint.mul_bdd hf.measurable.aestronglyMeasurable (Eventually.of_forall hf.norm_le)).congr
    (Eventually.of_forall fun y => ?_)
  by_cases hy : f y = 0
  · simp [hy]
  · have : y ∈ ball x ρ := by
      rw [mem_ball, dist_eq_norm, norm_sub_rev]
      exact lt_of_lt_of_le (hf.norm_sub_lt hy) hρ
    simp [indicator_of_mem this]

/-- Vector-valued version of `integrable_mul`. -/
theorem integrable_smul (hf : IsBoundedDensity f M R) {k : Euc d → Euc d} {x : Euc d} {ρ : ℝ}
    (hk : IntegrableOn k (ball x ρ)) (hρ : ‖x‖ + R ≤ ρ) : Integrable (fun y => f y • k y) := by
  have hint : Integrable ((ball x ρ).indicator k) := (integrable_indicator_iff measurableSet_ball).2 hk
  refine (hint.bdd_smul M hf.measurable.aestronglyMeasurable
    (Eventually.of_forall hf.norm_le)).congr (Eventually.of_forall fun y => ?_)
  by_cases hy : f y = 0
  · simp [hy]
  · have : y ∈ ball x ρ := by
      rw [mem_ball, dist_eq_norm, norm_sub_rev]
      exact lt_of_lt_of_le (hf.norm_sub_lt hy) hρ
    simp [indicator_of_mem this]

end IsBoundedDensity

theorem fundamentalGradient_neg (z : Euc d) : fundamentalGradient d (-z) = -fundamentalGradient d z := by
  simp [fundamentalGradient]

/-- `y ↦ Γ(x - y)` is integrable on balls. -/
theorem integrableOn_ball_fundamentalSolution_sub_left (hd : 2 ≤ d) (x : Euc d) (ρ : ℝ) :
    IntegrableOn (fun y => fundamentalSolution d (x - y)) (ball x ρ) := by
  have := integrableOn_ball_comp_sub (integrableOn_ball_fundamentalSolution hd ρ) x
  refine this.congr_fun (fun y _ => ?_) measurableSet_ball
  simp only
  rw [fundamentalSolution_sub_comm]

/-- `y ↦ ∇Γ(x - y)` is integrable on balls. -/
theorem integrableOn_ball_fundamentalGradient_sub_left (hd : 1 ≤ d) (x : Euc d) (ρ : ℝ) :
    IntegrableOn (fun y => fundamentalGradient d (x - y)) (ball x ρ) := by
  have h := integrableOn_ball_fundamentalGradient hd ρ
  rw [← integrable_indicator_iff measurableSet_ball] at h ⊢
  have := (h.comp_sub_right x).neg
  refine this.congr (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ ball x ρ
  · have h' : y - x ∈ ball (0 : Euc d) ρ := by simpa [mem_ball, dist_eq_norm] using hy
    simp only [Pi.neg_apply, indicator_of_mem hy, indicator_of_mem h']
    rw [← fundamentalGradient_neg, neg_sub]
  · have h' : y - x ∉ ball (0 : Euc d) ρ := by simpa [mem_ball, dist_eq_norm] using hy
    simp [indicator_of_notMem hy, indicator_of_notMem h']

theorem integrable_fundamentalSolution_mul (hd : 2 ≤ d) {f : Euc d → ℝ} {M R : ℝ}
    (hf : IsBoundedDensity f M R) (x : Euc d) :
    Integrable (fun y => fundamentalSolution d (x - y) * f y) :=
  hf.integrable_mul (integrableOn_ball_fundamentalSolution_sub_left hd x _) le_rfl

theorem integrable_smul_fundamentalGradient (hd : 1 ≤ d) {f : Euc d → ℝ} {M R : ℝ}
    (hf : IsBoundedDensity f M R) (x : Euc d) :
    Integrable (fun y => f y • fundamentalGradient d (x - y)) :=
  hf.integrable_smul (integrableOn_ball_fundamentalGradient_sub_left hd x _) le_rfl

theorem continuous_regularizedFundamental (hd : 2 ≤ d) {ε : ℝ} (hε : ε ≠ 0) :
    Continuous (regularizedFundamental d ε) := by
  have := (contDiff_regularizedFundamental_sub (n := 0) hd hε (0 : Euc d)).continuous
  simpa using this

theorem continuous_regularizedGradient {ε : ℝ} (hε : ε ≠ 0) :
    Continuous (regularizedGradient d ε) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  have hs : 0 < 1 * ‖z - 0‖ ^ 2 + ε ^ 2 := by positivity
  exact (hasFDerivAt_quadGrad (d := d) 1 (ε ^ 2) 0 hs).continuousAt

theorem integrable_regularizedFundamental_mul (hd : 2 ≤ d) {ε : ℝ} (hε : ε ≠ 0) {f : Euc d → ℝ}
    {M R : ℝ} (hf : IsBoundedDensity f M R) (x : Euc d) :
    Integrable (fun y => regularizedFundamental d ε (x - y) * f y) := by
  refine hf.integrable_mul (ρ := ‖x‖ + R) ?_ le_rfl
  exact ((continuous_regularizedFundamental hd hε).comp (continuous_const.sub continuous_id)
    ).continuousOn.integrableOn_compact (isCompact_closedBall x _) |>.mono_set ball_subset_closedBall

theorem integrable_smul_regularizedGradient {ε : ℝ} (hε : ε ≠ 0) {f : Euc d → ℝ}
    {M R : ℝ} (hf : IsBoundedDensity f M R) (x : Euc d) :
    Integrable (fun y => f y • regularizedGradient d ε (x - y)) := by
  refine hf.integrable_smul (ρ := ‖x‖ + R) ?_ le_rfl
  exact ((continuous_regularizedGradient hε).comp (continuous_const.sub continuous_id)
    ).continuousOn.integrableOn_compact (isCompact_closedBall x _) |>.mono_set ball_subset_closedBall

/-- The regularised potential is differentiable, with gradient the regularised gradient. -/
theorem hasFDerivAt_regularizedNewtonPotential (hd : 2 ≤ d) {ε : ℝ} (hε : ε ≠ 0) {f : Euc d → ℝ}
    {M R : ℝ} (hf : IsBoundedDensity f M R) (x₀ : Euc d) :
    HasFDerivAt (regularizedNewtonPotential d ε f)
      (innerSL ℝ (regularizedNewtonGradient d ε f x₀)) x₀ := by
  have hσ := unitSphereArea_pos (d := d) (by omega)
  set C : ℝ := (ε ^ 2) ^ (-(d : ℝ) / 2) * (‖x₀‖ + 1 + R) / unitSphereArea d
  have hint := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume)
    (F := fun x y => regularizedFundamental d ε (x - y) * f y)
    (F' := fun x y => f y • innerSL ℝ (regularizedGradient d ε (x - y)))
    (bound := (ball (0 : Euc d) R).indicator fun _ => M * C) (x₀ := x₀) (s := ball x₀ 1)
    (ball_mem_nhds x₀ one_pos)
    (Eventually.of_forall fun x => (integrable_regularizedFundamental_mul hd hε hf x).aestronglyMeasurable)
    (integrable_regularizedFundamental_mul hd hε hf x₀)
    (by
      refine (hf.measurable.aestronglyMeasurable.smul ?_)
      exact ((innerSL ℝ).continuous.comp ((continuous_regularizedGradient hε).comp
        (continuous_const.sub continuous_id))).aestronglyMeasurable)
    (Eventually.of_forall fun y x hx => ?_)
    ((integrable_indicator_iff measurableSet_ball).2 (integrableOn_const measure_ball_lt_top.ne))
    (Eventually.of_forall fun y x _ =>
      (hasFDerivAt_regularizedFundamental_sub hd hε y x).mul_const (f y))
  · have h1 := (ContinuousLinearMap.integral_comp_comm (innerSL ℝ)
      (integrable_smul_regularizedGradient hε hf x₀))
    have h2 : (fun y => f y • innerSL ℝ (regularizedGradient d ε (x₀ - y))) =
        fun y => innerSL ℝ (f y • regularizedGradient d ε (x₀ - y)) := by
      funext y; rw [map_smul]
    rw [h2, h1] at hint
    exact hint
  · -- the bound
    by_cases hy : f y = 0
    · simp only [hy, zero_smul, norm_zero]
      by_cases hyB : y ∈ ball (0 : Euc d) R
      · rw [indicator_of_mem hyB]
        have hR : 0 < R := by
          rw [mem_ball, dist_zero_right] at hyB; linarith [norm_nonneg y]
        have : 0 ≤ (ε ^ 2) ^ (-(d : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
        exact mul_nonneg hf.bound_nonneg (by positivity)
      · rw [indicator_of_notMem hyB]
    have hyB : y ∈ ball (0 : Euc d) R := hf.support y hy
    rw [indicator_of_mem hyB, norm_smul, innerSL_apply_norm]
    refine mul_le_mul (hf.norm_le y) ?_ (norm_nonneg _) hf.bound_nonneg
    refine (norm_regularizedGradient_le' (by omega) hε _).trans ?_
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hσ.le
    rw [mem_ball, dist_eq_norm] at hx
    rw [mem_ball, dist_zero_right] at hyB
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
      _ ≤ ‖x₀‖ + ‖x - x₀‖ + ‖y‖ := by linarith [norm_le_insert' x x₀]
      _ ≤ ‖x₀‖ + 1 + R := by linarith

/-! ### Convergence of the regularised potentials and gradients -/

theorem regularizedFundamental_sub_comm (ε : ℝ) (x y : Euc d) :
    regularizedFundamental d ε (x - y) = regularizedFundamental d ε (y - x) := by
  simp [regularizedFundamental, norm_sub_rev]

/-- `w^ε(x) → w(x)` as `ε → 0⁺`. -/
theorem tendsto_regularizedNewtonPotential (hd : 2 ≤ d) {f : Euc d → ℝ} {M R : ℝ}
    (hf : IsBoundedDensity f M R) (x : Euc d) :
    Tendsto (fun ε => regularizedNewtonPotential d ε f x) (𝓝[>] 0) (𝓝 (newtonPotential d f x)) := by
  have h := tendsto_integral_regularizedFundamental_mul hd hf.measurable.aestronglyMeasurable
    hf.bound hf.support x
  unfold regularizedNewtonPotential newtonPotential
  simp_rw [regularizedFundamental_sub_comm _ x, fundamentalSolution_sub_comm x]
  exact h

theorem measurable_regularizedGradient_sub_norm {ε : ℝ} (hε : ε ≠ 0) :
    Measurable fun z : Euc d => ‖regularizedGradient d ε z - fundamentalGradient d z‖ :=
  ((continuous_regularizedGradient hε).measurable.sub measurable_fundamentalGradient).norm

/-- `∫_{B_ρ(0)} ‖∇Γ^ε - ∇Γ‖ → 0` as `ε → 0⁺`. -/
theorem tendsto_integral_ball_norm_regularizedGradient_sub (hd : 2 ≤ d) (ρ : ℝ) :
    Tendsto (fun ε => ∫ z in ball (0 : Euc d) ρ,
      ‖regularizedGradient d ε z - fundamentalGradient d z‖) (𝓝[>] 0) (𝓝 0) := by
  have := nontrivial_euc (d := d) (by omega)
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (ball (0 : Euc d) ρ))
    (l := 𝓝[>] (0 : ℝ)) (F := fun ε z => ‖regularizedGradient d ε z - fundamentalGradient d z‖)
    (f := fun _ => (0 : ℝ)) (fun z => 2 * ‖fundamentalGradient d z‖)
    (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        exact (measurable_regularizedGradient_sub_norm hε.ne').aestronglyMeasurable)
    (Eventually.of_forall fun ε => Eventually.of_forall fun z => by
      rw [norm_norm]
      refine (norm_sub_le _ _).trans ?_
      linarith [norm_regularizedGradient_le (d := d) (by omega) ε z])
    ((integrableOn_ball_norm_fundamentalGradient (by omega) ρ).const_mul 2)
    (ae_restrict_of_ae (by
      filter_upwards [Measure.ae_ne volume 0] with z hz
      have := (tendsto_regularizedGradient (d := d) hz).sub_const (fundamentalGradient d z)
      simpa using this.norm))
  simpa using hlim

/-- Uniform estimate `‖∇w^ε(x) - ∇w(x)‖ ≤ M ∫_{B_ρ(0)} ‖∇Γ^ε - ∇Γ‖` for `ρ ≥ ‖x‖ + R`. -/
theorem norm_regularizedNewtonGradient_sub_le (hd : 2 ≤ d) {ε : ℝ} (hε : ε ≠ 0) {f : Euc d → ℝ}
    {M R : ℝ} (hf : IsBoundedDensity f M R) (x : Euc d) {ρ : ℝ} (hρ : ‖x‖ + R ≤ ρ) :
    ‖regularizedNewtonGradient d ε f x - newtonGradient d f x‖ ≤
      M * ∫ z in ball (0 : Euc d) ρ, ‖regularizedGradient d ε z - fundamentalGradient d z‖ := by
  set h : Euc d → ℝ := fun z => ‖regularizedGradient d ε z - fundamentalGradient d z‖
  have hhint : IntegrableOn h (ball (0 : Euc d) ρ) := by
    refine Integrable.mono' ((integrableOn_ball_norm_fundamentalGradient (by omega) ρ).const_mul 2)
      (measurable_regularizedGradient_sub_norm hε).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [norm_norm]
    refine (norm_sub_le _ _).trans ?_
    linarith [norm_regularizedGradient_le (d := d) (by omega) ε z]
  have hind : Integrable ((ball (0 : Euc d) ρ).indicator h) :=
    (integrable_indicator_iff measurableSet_ball).2 hhint
  have hcomp : Integrable (fun y => M * (ball (0 : Euc d) ρ).indicator h (x - y)) :=
    (hind.comp_sub_left x).const_mul M
  unfold regularizedNewtonGradient newtonGradient
  rw [← integral_sub (integrable_smul_regularizedGradient hε hf x)
    (integrable_smul_fundamentalGradient (by omega) hf x)]
  refine (norm_integral_le_of_norm_le hcomp (Eventually.of_forall fun y => ?_)).trans (le_of_eq ?_)
  · rw [← smul_sub, norm_smul]
    by_cases hy : f y = 0
    · simp only [hy, norm_zero, zero_mul]
      by_cases hxy : x - y ∈ ball (0 : Euc d) ρ
      · rw [indicator_of_mem hxy]; exact mul_nonneg hf.bound_nonneg (norm_nonneg _)
      · rw [indicator_of_notMem hxy, mul_zero]
    · have hxy : x - y ∈ ball (0 : Euc d) ρ := by
        rw [mem_ball, dist_zero_right]; exact lt_of_lt_of_le (hf.norm_sub_lt hy) hρ
      rw [indicator_of_mem hxy]
      exact mul_le_mul_of_nonneg_right (hf.norm_le y) (norm_nonneg _)
  · rw [integral_const_mul, integral_sub_left_eq_self ((ball (0 : Euc d) ρ).indicator h) volume x,
      integral_indicator measurableSet_ball]

/-- **Differentiability of the Newtonian potential** (Paper Prop 9.7(a)): `∇w = ∫ ∇Γ(x - y) f(y) dy`. -/
theorem hasFDerivAt_newtonPotential (hd : 2 ≤ d) {f : Euc d → ℝ} {M R : ℝ}
    (hf : IsBoundedDensity f M R) (x₀ : Euc d) :
    HasFDerivAt (newtonPotential d f) (innerSL ℝ (newtonGradient d f x₀)) x₀ := by
  set ρ := ‖x₀‖ + 1 + R
  have hunif : TendstoUniformlyOn (fun ε x => innerSL ℝ (regularizedNewtonGradient d ε f x))
      (fun x => innerSL ℝ (newtonGradient d f x)) (𝓝[>] 0) (ball x₀ 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    have hlim := tendsto_integral_ball_norm_regularizedGradient_sub hd (d := d) ρ
    have hev := (hlim.const_mul M).eventually_lt_const (u := η) (by simpa using hη)
    filter_upwards [hev, self_mem_nhdsWithin] with ε hε (hεpos : 0 < ε)
    intro x hx
    rw [dist_eq_norm, ← map_sub, innerSL_apply_norm, norm_sub_rev]
    refine lt_of_le_of_lt (norm_regularizedNewtonGradient_sub_le hd hεpos.ne' hf x ?_) hε
    rw [mem_ball, dist_eq_norm] at hx
    linarith [norm_le_insert' x x₀]
  refine hasFDerivAt_of_tendstoUniformlyOnFilter (l := 𝓝[>] (0 : ℝ))
    (f := fun ε => regularizedNewtonPotential d ε f)
    ((hunif.tendstoUniformlyOnFilter).mono_right (le_principal_iff.2 (ball_mem_nhds x₀ one_pos)))
    ?_ (Eventually.of_forall fun y => tendsto_regularizedNewtonPotential hd hf y)
  have : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  filter_upwards [this.prod_inl (𝓝 x₀)] with p hp
  exact hasFDerivAt_regularizedNewtonPotential hd hp.ne' hf p.2

theorem differentiable_newtonPotential (hd : 2 ≤ d) {f : Euc d → ℝ} {M R : ℝ}
    (hf : IsBoundedDensity f M R) : Differentiable ℝ (newtonPotential d f) :=
  fun x => (hasFDerivAt_newtonPotential hd hf x).differentiableAt

theorem fderiv_newtonPotential (hd : 2 ≤ d) {f : Euc d → ℝ} {M R : ℝ}
    (hf : IsBoundedDensity f M R) (x : Euc d) :
    fderiv ℝ (newtonPotential d f) x = innerSL ℝ (newtonGradient d f x) :=
  (hasFDerivAt_newtonPotential hd hf x).fderiv

theorem gradient_newtonPotential (hd : 2 ≤ d) {f : Euc d → ℝ} {M R : ℝ}
    (hf : IsBoundedDensity f M R) (x : Euc d) :
    gradient (newtonPotential d f) x = newtonGradient d f x := by
  rw [gradient, fderiv_newtonPotential hd hf]
  exact (toDual ℝ (Euc d)).symm_apply_apply _

/-! ### The log-Lipschitz (hence Hölder) estimate for `∇w` -/

theorem integral_indicator_ball_norm_fundamentalGradient_sub (hd : 1 ≤ d) (a : Euc d) {s : ℝ}
    (hs : 0 ≤ s) :
    ∫ y, (ball a s).indicator (fun y => ‖fundamentalGradient d (a - y)‖) y = s := by
  have h : (fun y => (ball a s).indicator (fun y => ‖fundamentalGradient d (a - y)‖) y) =
      fun y => (ball (0 : Euc d) s).indicator (fun z => ‖fundamentalGradient d z‖) (a - y) := by
    funext y
    by_cases hy : y ∈ ball a s
    · have h' : a - y ∈ ball (0 : Euc d) s := by
        rw [mem_ball, dist_zero_right, norm_sub_rev]; rwa [mem_ball, dist_eq_norm] at hy
      rw [indicator_of_mem hy, indicator_of_mem h']
    · have h' : a - y ∉ ball (0 : Euc d) s := by
        rw [mem_ball, dist_zero_right, norm_sub_rev]; rwa [mem_ball, dist_eq_norm] at hy
      rw [indicator_of_notMem hy, indicator_of_notMem h']
  rw [h, integral_sub_left_eq_self _ volume a, integral_indicator measurableSet_ball,
    integral_ball_norm_fundamentalGradient hd hs]

theorem integrable_indicator_ball_norm_fundamentalGradient_sub (hd : 1 ≤ d) (a : Euc d) (s : ℝ) :
    Integrable fun y => (ball a s).indicator (fun y => ‖fundamentalGradient d (a - y)‖) y :=
  (integrable_indicator_iff measurableSet_ball).2
    (integrableOn_ball_fundamentalGradient_sub_left hd a s).norm

/-- The annulus `{y : r₁ ≤ ‖a - y‖ < r₂}`. -/
def annulusAround (a : Euc d) (r₁ r₂ : ℝ) : Set (Euc d) := {y | ‖a - y‖ ∈ Ico r₁ r₂}

theorem measurableSet_annulusAround (a : Euc d) (r₁ r₂ : ℝ) : MeasurableSet (annulusAround a r₁ r₂) :=
  measurableSet_Ico.preimage (continuous_const.sub continuous_id).norm.measurable

theorem indicator_annulusAround_eq (a : Euc d) (r₁ r₂ : ℝ) (y : Euc d) :
    (annulusAround a r₁ r₂).indicator (fun y => (‖a - y‖ ^ d)⁻¹) y =
      ((fun z : Euc d => ‖z‖) ⁻¹' Ico r₁ r₂).indicator (fun z => (‖z‖ ^ d)⁻¹) (a - y) := by
  by_cases hy : y ∈ annulusAround a r₁ r₂
  · have h' : a - y ∈ (fun z : Euc d => ‖z‖) ⁻¹' Ico r₁ r₂ := hy
    rw [indicator_of_mem hy, indicator_of_mem h']
  · have h' : a - y ∉ (fun z : Euc d => ‖z‖) ⁻¹' Ico r₁ r₂ := hy
    rw [indicator_of_notMem hy, indicator_of_notMem h']

theorem integral_indicator_annulusAround (hd : 1 ≤ d) (a : Euc d) {r₁ r₂ : ℝ} (h1 : 0 < r₁)
    (h12 : r₁ ≤ r₂) :
    ∫ y, (annulusAround a r₁ r₂).indicator (fun y => (‖a - y‖ ^ d)⁻¹) y =
      unitSphereArea d * Real.log (r₂ / r₁) := by
  simp_rw [indicator_annulusAround_eq]
  rw [integral_sub_left_eq_self _ volume a, integral_indicator (measurable_norm measurableSet_Ico),
    integral_annulus_inv_norm_pow hd h1 h12]

theorem integrable_indicator_annulusAround (a : Euc d) {r₁ : ℝ} (h1 : 0 < r₁) (r₂ : ℝ) :
    Integrable fun y => (annulusAround a r₁ r₂).indicator (fun y => (‖a - y‖ ^ d)⁻¹) y := by
  simp_rw [indicator_annulusAround_eq]
  exact ((integrable_indicator_iff (measurable_norm measurableSet_Ico)).2
    (integrableOn_annulus_inv_norm_pow h1)).comp_sub_left a

theorem integral_indicator_annulusAround_le (hd : 1 ≤ d) (a : Euc d) {r₁ r₂ : ℝ} (h1 : 0 < r₁) :
    ∫ y, (annulusAround a r₁ r₂).indicator (fun y => (‖a - y‖ ^ d)⁻¹) y ≤
      unitSphereArea d * max 0 (Real.log (r₂ / r₁)) := by
  have hσ := unitSphereArea_pos hd
  rcases le_or_gt r₁ r₂ with h12 | h12
  · rw [integral_indicator_annulusAround hd a h1 h12]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hσ.le
  · have hempty : annulusAround a r₁ r₂ = ∅ := by
      ext y
      simp only [annulusAround, mem_ofPred_eq, mem_Ico, mem_empty_iff_false, iff_false, not_and,
        not_lt]
      intro h; linarith
    rw [hempty]
    simp only [indicator_empty, integral_zero]
    exact mul_nonneg hσ.le (le_max_left _ _)

/-- **Log-Lipschitz estimate for `∇w`** (Paper Prop 9.7(a), proof): with `r = ‖x - x'‖` and
`ρ ≥ ‖x‖ + R`, `‖∇w(x) - ∇w(x')‖ ≤ M (5r + (d+1)2^d r max(0, log(ρ/(2r))))`. -/
theorem norm_newtonGradient_sub_le (hd : 2 ≤ d) {f : Euc d → ℝ} {M R : ℝ}
    (hf : IsBoundedDensity f M R) (x x' : Euc d) {ρ : ℝ} (hρ : ‖x‖ + R ≤ ρ) :
    ‖newtonGradient d f x - newtonGradient d f x'‖ ≤
      M * (5 * ‖x - x'‖ + ((d : ℝ) + 1) * 2 ^ d * ‖x - x'‖ *
        max 0 (Real.log (ρ / (2 * ‖x - x'‖)))) := by
  have hd1 : 1 ≤ d := by omega
  have hσ := unitSphereArea_pos hd1
  have hM := hf.bound_nonneg
  by_cases hxx : x = x'
  · subst hxx; simp
  have hr0 : 0 < ‖x - x'‖ := norm_pos_iff.2 (sub_ne_zero.2 hxx)
  set r := ‖x - x'‖ with hr
  set L : ℝ := ((d : ℝ) + 1) * 2 ^ d / unitSphereArea d
  set g₁ := fun y => (ball x (2 * r)).indicator (fun y => ‖fundamentalGradient d (x - y)‖) y
  set g₂ := fun y => (ball x' (3 * r)).indicator (fun y => ‖fundamentalGradient d (x' - y)‖) y
  set g₃ := fun y => (annulusAround x (2 * r) ρ).indicator (fun y => (‖x - y‖ ^ d)⁻¹) y
  have hg₁ := integrable_indicator_ball_norm_fundamentalGradient_sub hd1 x (2 * r)
  have hg₂ := integrable_indicator_ball_norm_fundamentalGradient_sub hd1 x' (3 * r)
  have hg₃ := integrable_indicator_annulusAround (d := d) x (by positivity : 0 < 2 * r) ρ
  have hG : Integrable fun y => M * g₁ y + M * g₂ y + M * L * r * g₃ y :=
    ((hg₁.const_mul M).add (hg₂.const_mul M)).add (hg₃.const_mul (M * L * r))
  have hpt : ∀ y, ‖f y • (fundamentalGradient d (x - y) - fundamentalGradient d (x' - y))‖ ≤
      M * g₁ y + M * g₂ y + M * L * r * g₃ y := by
    intro y
    have h1 : 0 ≤ g₁ y := indicator_nonneg (fun _ _ => norm_nonneg _) y
    have h2 : 0 ≤ g₂ y := indicator_nonneg (fun _ _ => norm_nonneg _) y
    have h3 : 0 ≤ g₃ y := indicator_nonneg (fun _ _ => by positivity) y
    have hL : 0 ≤ L := by positivity
    by_cases hy : f y = 0
    · simp only [hy, zero_smul, norm_zero]
      positivity
    rw [norm_smul]
    by_cases hnear : ‖x - y‖ < 2 * r
    · have hy1 : y ∈ ball x (2 * r) := by rw [mem_ball, dist_eq_norm, norm_sub_rev]; exact hnear
      have hy2 : y ∈ ball x' (3 * r) := by
        rw [mem_ball, dist_eq_norm, norm_sub_rev]
        calc ‖x' - y‖ = ‖(x' - x) + (x - y)‖ := by rw [sub_add_sub_cancel]
          _ ≤ ‖x' - x‖ + ‖x - y‖ := norm_add_le _ _
          _ < 3 * r := by rw [norm_sub_rev, ← hr]; linarith
      have e1 : g₁ y = ‖fundamentalGradient d (x - y)‖ := indicator_of_mem hy1 _
      have e2 : g₂ y = ‖fundamentalGradient d (x' - y)‖ := indicator_of_mem hy2 _
      have := norm_sub_le (fundamentalGradient d (x - y)) (fundamentalGradient d (x' - y))
      have hfy := hf.norm_le y
      have : 0 ≤ M * L * r * g₃ y := by positivity
      nlinarith [norm_nonneg (f y)]
    · rw [not_lt] at hnear
      have hy3 : y ∈ annulusAround x (2 * r) ρ :=
        ⟨hnear, lt_of_lt_of_le (hf.norm_sub_lt hy) hρ⟩
      have e3 : g₃ y = (‖x - y‖ ^ d)⁻¹ := indicator_of_mem hy3 _
      have ha : x - y ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hnear; linarith
      have hab : ‖(x' - y) - (x - y)‖ ≤ ‖x - y‖ / 2 := by
        rw [sub_sub_sub_cancel_right, norm_sub_rev, ← hr]; linarith
      have hlip := norm_fundamentalGradient_sub_le hd1 ha hab
      have hxx' : ‖x' - x‖ = r := by rw [norm_sub_rev]
      rw [sub_sub_sub_cancel_right, hxx', norm_sub_rev] at hlip
      have hapos : 0 < ‖x - y‖ ^ d := pow_pos (norm_pos_iff.2 ha) d
      have hlip' : ‖fundamentalGradient d (x - y) - fundamentalGradient d (x' - y)‖ ≤
          L * r * g₃ y := by
        rw [e3]
        calc _ ≤ ((d : ℝ) + 1) * 2 ^ d / (unitSphereArea d * ‖x - y‖ ^ d) * r := hlip
          _ = L * r * (‖x - y‖ ^ d)⁻¹ := by
            simp only [L]; field_simp
      have hfy := hf.norm_le y
      have : 0 ≤ M * g₁ y + M * g₂ y := by positivity
      calc ‖f y‖ * ‖fundamentalGradient d (x - y) - fundamentalGradient d (x' - y)‖
          ≤ M * (L * r * g₃ y) := mul_le_mul hfy hlip' (norm_nonneg _) hM
        _ ≤ M * g₁ y + M * g₂ y + M * L * r * g₃ y := by nlinarith
  unfold newtonGradient
  rw [← integral_sub (integrable_smul_fundamentalGradient hd1 hf x)
    (integrable_smul_fundamentalGradient hd1 hf x')]
  simp_rw [← smul_sub]
  refine (norm_integral_le_of_norm_le hG (Eventually.of_forall hpt)).trans ?_
  rw [integral_add (f := fun y => M * g₁ y + M * g₂ y) (g := fun y => M * L * r * g₃ y)
      ((hg₁.const_mul M).add (hg₂.const_mul M)) (hg₃.const_mul _),
    integral_add (f := fun y => M * g₁ y) (g := fun y => M * g₂ y) (hg₁.const_mul M)
      (hg₂.const_mul M), integral_const_mul, integral_const_mul, integral_const_mul]
  simp only [g₁, g₂, g₃]
  rw [integral_indicator_ball_norm_fundamentalGradient_sub hd1 x (by positivity),
    integral_indicator_ball_norm_fundamentalGradient_sub hd1 x' (by positivity)]
  have h3 := integral_indicator_annulusAround_le hd1 x (r₂ := ρ) (by positivity : 0 < 2 * r)
  have hL : 0 ≤ M * L * r := by positivity
  calc M * (2 * r) + M * (3 * r) + M * L * r *
        ∫ y, (annulusAround x (2 * r) ρ).indicator (fun y => (‖x - y‖ ^ d)⁻¹) y
      ≤ M * (2 * r) + M * (3 * r) + M * L * r * (unitSphereArea d * max 0 (Real.log (ρ / (2 * r)))) :=
        by gcongr
    _ = M * (5 * r + ((d : ℝ) + 1) * 2 ^ d * r * max 0 (Real.log (ρ / (2 * r)))) := by
        simp only [L]; field_simp; ring

/-- `r · max(0, log(ρ/(2r))) ≤ r^α (ρ/2)^{1-α}/(1-α)` for `r > 0`, `ρ ≥ 0`, `0 ≤ α < 1`. -/
theorem mul_max_log_le_rpow {r ρ α : ℝ} (hr : 0 < r) (hρ : 0 ≤ ρ) (hα1 : α < 1) :
    r * max 0 (Real.log (ρ / (2 * r))) ≤ r ^ α * (ρ / 2) ^ (1 - α) / (1 - α) := by
  have h1α : 0 < 1 - α := by linarith
  have hrhs : 0 ≤ r ^ α * (ρ / 2) ^ (1 - α) / (1 - α) := by
    have := Real.rpow_nonneg hr.le α
    have := Real.rpow_nonneg (by positivity : 0 ≤ ρ / 2) (1 - α)
    positivity
  rcases le_or_gt (Real.log (ρ / (2 * r))) 0 with hlog | hlog
  · rw [max_eq_left hlog, mul_zero]; exact hrhs
  rw [max_eq_right hlog.le]
  have ht : 0 ≤ ρ / (2 * r) := by positivity
  have hle := Real.log_le_rpow_div ht h1α
  have e1 : (ρ / (2 * r)) ^ (1 - α) = (ρ / 2) ^ (1 - α) / r ^ (1 - α) := by
    rw [show ρ / (2 * r) = (ρ / 2) / r by ring, Real.div_rpow (by positivity) hr.le]
  have e2 : r = r ^ α * r ^ (1 - α) := by
    rw [← Real.rpow_add hr, show α + (1 - α) = 1 by ring, Real.rpow_one]
  have hr1 : 0 < r ^ (1 - α) := Real.rpow_pos_of_pos hr _
  calc r * Real.log (ρ / (2 * r)) ≤ r * ((ρ / (2 * r)) ^ (1 - α) / (1 - α)) :=
        mul_le_mul_of_nonneg_left hle hr.le
    _ = r ^ α * (ρ / 2) ^ (1 - α) / (1 - α) := by
        rw [e1]
        have e3 : r / r ^ (1 - α) = r ^ α := by
          rw [div_eq_iff hr1.ne']; exact e2
        calc r * ((ρ / 2) ^ (1 - α) / r ^ (1 - α) / (1 - α))
            = (r / r ^ (1 - α)) * (ρ / 2) ^ (1 - α) / (1 - α) := by ring
          _ = _ := by rw [e3]

/-- **Hölder estimate for `∇w`** (Paper Prop 9.7(a)): for `α < 1`, `ρ ≥ max(0, ‖x‖ + R)` and
`‖x - x'‖ ≤ D`, `‖∇w(x) - ∇w(x')‖ ≤ M (5 D^{1-α} + (d+1)2^d (ρ/2)^{1-α}/(1-α)) ‖x - x'‖^α`. -/
theorem norm_newtonGradient_sub_le_rpow (hd : 2 ≤ d) {f : Euc d → ℝ} {M R : ℝ}
    (hf : IsBoundedDensity f M R) {α : ℝ} (hα1 : α < 1) {ρ D : ℝ} (x x' : Euc d)
    (hρ : ‖x‖ + R ≤ ρ) (hρ0 : 0 ≤ ρ) (hD : ‖x - x'‖ ≤ D) :
    ‖newtonGradient d f x - newtonGradient d f x'‖ ≤
      M * (5 * D ^ (1 - α) + ((d : ℝ) + 1) * 2 ^ d * ((ρ / 2) ^ (1 - α) / (1 - α))) *
        ‖x - x'‖ ^ α := by
  have hM := hf.bound_nonneg
  have h1α : 0 < 1 - α := by linarith
  have hD0 : 0 ≤ D := (norm_nonneg _).trans hD
  by_cases hxx : x = x'
  · subst hxx
    simp only [sub_self, norm_zero]
    have := Real.rpow_nonneg hD0 (1 - α)
    have := Real.rpow_nonneg (by positivity : 0 ≤ ρ / 2) (1 - α)
    have := Real.rpow_nonneg (le_refl (0 : ℝ)) α
    positivity
  have hr : 0 < ‖x - x'‖ := norm_pos_iff.2 (sub_ne_zero.2 hxx)
  refine (norm_newtonGradient_sub_le hd hf x x' hρ).trans ?_
  have h5 : ‖x - x'‖ ≤ D ^ (1 - α) * ‖x - x'‖ ^ α := by
    have e2 : ‖x - x'‖ = ‖x - x'‖ ^ α * ‖x - x'‖ ^ (1 - α) := by
      rw [← Real.rpow_add hr, show α + (1 - α) = 1 by ring, Real.rpow_one]
    have : ‖x - x'‖ ^ (1 - α) ≤ D ^ (1 - α) := Real.rpow_le_rpow (norm_nonneg _) hD h1α.le
    have hpos : 0 ≤ ‖x - x'‖ ^ α := Real.rpow_nonneg (norm_nonneg _) α
    calc ‖x - x'‖ = ‖x - x'‖ ^ α * ‖x - x'‖ ^ (1 - α) := e2
      _ ≤ ‖x - x'‖ ^ α * D ^ (1 - α) := mul_le_mul_of_nonneg_left this hpos
      _ = D ^ (1 - α) * ‖x - x'‖ ^ α := mul_comm _ _
  have hlog := mul_max_log_le_rpow hr hρ0 hα1
  have hc : (0 : ℝ) ≤ ((d : ℝ) + 1) * 2 ^ d := by positivity
  have key : 5 * ‖x - x'‖ + ((d : ℝ) + 1) * 2 ^ d * ‖x - x'‖ * max 0 (Real.log (ρ / (2 * ‖x - x'‖)))
      ≤ (5 * D ^ (1 - α) + ((d : ℝ) + 1) * 2 ^ d * ((ρ / 2) ^ (1 - α) / (1 - α))) *
        ‖x - x'‖ ^ α := by
    have h2 : ((d : ℝ) + 1) * 2 ^ d * ‖x - x'‖ * max 0 (Real.log (ρ / (2 * ‖x - x'‖))) ≤
        ((d : ℝ) + 1) * 2 ^ d * (‖x - x'‖ ^ α * (ρ / 2) ^ (1 - α) / (1 - α)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlog hc
    calc _ ≤ 5 * (D ^ (1 - α) * ‖x - x'‖ ^ α) +
          ((d : ℝ) + 1) * 2 ^ d * (‖x - x'‖ ^ α * (ρ / 2) ^ (1 - α) / (1 - α)) := by linarith
      _ = _ := by ring
  calc M * (5 * ‖x - x'‖ + ((d : ℝ) + 1) * 2 ^ d * ‖x - x'‖ *
        max 0 (Real.log (ρ / (2 * ‖x - x'‖))))
      ≤ M * ((5 * D ^ (1 - α) + ((d : ℝ) + 1) * 2 ^ d * ((ρ / 2) ^ (1 - α) / (1 - α))) *
        ‖x - x'‖ ^ α) := mul_le_mul_of_nonneg_left key hM
    _ = _ := by ring

theorem continuous_newtonGradient (hd : 2 ≤ d) {f : Euc d → ℝ} {M R : ℝ}
    (hf : IsBoundedDensity f M R) : Continuous (newtonGradient d f) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  set C := M * (5 * (1 : ℝ) ^ (1 - (1 / 2 : ℝ)) + ((d : ℝ) + 1) * 2 ^ d *
    (((‖x₀‖ + |R|) / 2) ^ (1 - (1 / 2 : ℝ)) / (1 - 1 / 2)))
  have hbound : ∀ᶠ x in 𝓝 x₀, ‖newtonGradient d f x - newtonGradient d f x₀‖ ≤
      C * ‖x₀ - x‖ ^ (1 / 2 : ℝ) := by
    filter_upwards [ball_mem_nhds x₀ one_pos] with x hx
    rw [norm_sub_rev]
    refine norm_newtonGradient_sub_le_rpow hd hf (by norm_num) x₀ x
      (by linarith [le_abs_self R]) (by positivity) ?_
    rw [mem_ball, dist_eq_norm, norm_sub_rev] at hx; exact hx.le
  have hlim : Tendsto (fun x => C * ‖x₀ - x‖ ^ (1 / 2 : ℝ)) (𝓝 x₀) (𝓝 0) := by
    have h1 : Tendsto (fun x => ‖x₀ - x‖) (𝓝 x₀) (𝓝 0) := by
      have := ((continuous_const.sub continuous_id).norm.tendsto x₀ (f := fun x : Euc d => ‖x₀ - x‖))
      simpa using this
    have h2 := (h1.rpow_const (p := (1 / 2 : ℝ)) (Or.inr (by norm_num))).const_mul C
    simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using h2
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound hlim

theorem contDiff_newtonPotential (hd : 2 ≤ d) {f : Euc d → ℝ} {M R : ℝ}
    (hf : IsBoundedDensity f M R) : ContDiff ℝ 1 (newtonPotential d f) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨differentiable_newtonPotential hd hf, ?_⟩
  have h : fderiv ℝ (newtonPotential d f) = fun x => innerSL ℝ (newtonGradient d f x) :=
    funext (fderiv_newtonPotential hd hf)
  rw [h]
  exact (innerSL ℝ).continuous.comp (continuous_newtonGradient hd hf)

/-- **Paper Prop 9.7(a) for bounded densities**: the Newtonian potential of a bounded density with
bounded support is `C^{1,α}` on compact sets, for every `α < 1` (in the form `IsC1HolderOn`, on any set). -/
theorem isC1HolderOn_newtonPotential (hd : 2 ≤ d) {f : Euc d → ℝ} {M R : ℝ}
    (hf : IsBoundedDensity f M R) {α : ℝ≥0} (hα : α < 1) (U : Set (Euc d)) :
    IsC1HolderOn (newtonPotential d f) U α := by
  refine ⟨(contDiff_newtonPotential hd hf).contDiffOn, fun K _ hK => ?_⟩
  obtain ⟨ρ₀, hρ₀⟩ := hK.isBounded.subset_closedBall 0
  set ρ := |ρ₀| + |R|
  set D := 2 * |ρ₀|
  have hα1 : (α : ℝ) < 1 := by exact_mod_cast hα
  set C : ℝ := M * (5 * D ^ (1 - (α : ℝ)) + ((d : ℝ) + 1) * 2 ^ d *
    ((ρ / 2) ^ (1 - (α : ℝ)) / (1 - (α : ℝ))))
  refine ⟨C.toNNReal, holderOnWith_of_dist_le fun x hx x' hx' => ?_⟩
  have hxK := hρ₀ hx
  have hx'K := hρ₀ hx'
  rw [mem_closedBall, dist_zero_right] at hxK hx'K
  rw [fderiv_newtonPotential hd hf, fderiv_newtonPotential hd hf, dist_eq_norm, ← map_sub,
    innerSL_apply_norm, dist_eq_norm, Real.coe_toNNReal']
  refine (norm_newtonGradient_sub_le_rpow hd hf hα1 x x'
    (by linarith [le_abs_self ρ₀, le_abs_self R]) (by positivity) ?_).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _))
  calc ‖x - x'‖ ≤ ‖x‖ + ‖x'‖ := norm_sub_le _ _
    _ ≤ D := by simp only [D]; linarith [le_abs_self ρ₀]

end ParameterizedWalk
