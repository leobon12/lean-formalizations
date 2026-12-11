import ParameterizedWalk.Domain.GaussianDensity
import ParameterizedWalk.Brownian.BallGreenFunction
import ParameterizedWalk.Analysis.Weyl
import ParameterizedWalk.Analysis.GreenIdentity
import BouRabeeGwynne.HarmonicPolynomialApproximation
import BouRabeeGwynne.PolynomialAnalyticLaplacian
import BouRabeeGwynne.BrownianExitRestart

/-!
# Exit expectations on an arbitrary bounded open set are continuous and harmonic

Support for Paper Prop 9.7 on a general bounded domain (packet PW2-P1). For a bounded open `U` and a bounded
measurable `f` with bounded support, `h(x) = E_x[f(B_{T_U})]` (`exitExpectation U f`) is

* **continuous in `U`** (`continuousOn_exitExpectation`): by the Markov property at a small time `s`,
  `|h(x) - E_x[h(B_s)]| ≤ 2 sup|f| P_x(T_U ≤ s)`, the right side is small uniformly near `x` (translation to a
  ball centred at the start), and `x ↦ E_x[h(B_s)]` is continuous by the strong Feller property
  (`continuous_integral_add_eval`);
* **weakly harmonic in every ball `B` with `B̄ ⊆ U`** (`isWeaklyHarmonicOn_exitExpectation`): by the strong
  Markov property at the exit of `B`, `h = E_·[h(B_{T_B})]` on `B` (`exitExpectation_eq_ball`); `h` is continuous
  on `∂B`, so by BRG's harmonic polynomial approximation on spheres (`exists_harmonic_polynomial_near_sphere_data`)
  and Dynkin's formula, `E_·[h(B_{T_B})]` is a uniform limit on `B` of harmonic polynomials, hence weakly
  harmonic (`isWeaklyHarmonicOn_exitExpectation_ball`).

No regularity of `∂U` is used. This is Kakutani's solution of the Dirichlet problem in the interior.
-/

open MeasureTheory ProbabilityTheory Filter Set Metric InnerProductSpace Laplacian
open scoped ENNReal NNReal Topology

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- `E_x[f(B_{T_U})]`, the exit expectation (`B` the speed-2 Brownian motion, `T_U` its exit time). -/
noncomputable def exitExpectation (U : Set (Euc d)) (f : Euc d → ℝ) (x : Euc d) : ℝ :=
  ∫ ω, f (startAt x ω (pathExitTime U (startAt x ω)).toNNReal) ∂euclideanWienerLaw d

/-- The exit value functional `y ↦ f(y_{τ_U(y)})` on paths. -/
noncomputable def exitPositionValue (U : Set (Euc d)) (f : Euc d → ℝ) (y : BrownianPath d) : ℝ :=
  f (y (pathExitTime U y).toNNReal)

section General

variable {U : Set (Euc d)} {f : Euc d → ℝ} {M : ℝ}

theorem measurable_exitPositionValue (hU : IsOpen U) (hf : Measurable f) : Measurable (exitPositionValue U f) :=
  hf.comp (measurable_brownian_random_evaluation (measurable_pathExitTime hU).ennreal_toNNReal)

theorem exitExpectation_eq_integral_exitPositionValue (x : Euc d) :
    exitExpectation U f x = ∫ ω, exitPositionValue U f (startAt x ω) ∂euclideanWienerLaw d := rfl

theorem measurable_exitExpectation (hU : IsOpen U) (hf : Measurable f) :
    Measurable (exitExpectation U f) := by
  have hm : Measurable (Function.uncurry fun (x : Euc d) (ω : BrownianPath d) =>
      exitPositionValue U f (startAt x ω)) :=
    (measurable_exitPositionValue hU hf).comp measurable_startAt_uncurry
  exact (hm.stronglyMeasurable.integral_prod_right).measurable

theorem abs_exitExpectation_le (hfb : ∀ y, |f y| ≤ M) (x : Euc d) : |exitExpectation U f x| ≤ M := by
  rw [exitExpectation, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := M) (ae_of_all _ fun ω => ?_)).trans ?_
  · rw [Real.norm_eq_abs]; exact hfb _
  · simp

/-- Off `U` the exit expectation is `f` (the path starts outside `U`, so `T_U = 0`). -/
theorem exitExpectation_of_notMem {x : Euc d} (hx : x ∉ U) : exitExpectation U f x = f x := by
  rw [exitExpectation]
  have : (fun ω => f (startAt x ω (pathExitTime U (startAt x ω)).toNNReal)) =ᵐ[euclideanWienerLaw d]
      fun _ => f x := by
    filter_upwards [ae_startAt_zero x] with ω hω
    have hT : pathExitTime U (startAt x ω) = 0 := by
      refine continuousExitTime_eq_zero_of_not_mem ?_
      simpa [hω] using hx
    rw [hT, ENNReal.toNNReal_zero, hω]
  rw [integral_congr_ae this, integral_const, smul_eq_mul, probReal_univ, one_mul]

/-- The exit expectation is bounded, measurable and has bounded support, hence is Lebesgue integrable. -/
theorem integrable_exitExpectation (hU : IsOpen U) (hb : Bornology.IsBounded U) (hf : Measurable f)
    (hfb : ∀ y, |f y| ≤ M) (hfs : Bornology.IsBounded (Function.support f)) :
    Integrable (exitExpectation U f) := by
  set S := U ∪ Function.support f with hS
  have hSb : Bornology.IsBounded S := hb.union hfs
  have hsupp : Function.support (exitExpectation U f) ⊆ S := by
    intro x hx
    by_contra hxS
    have hxU : x ∉ U := fun h => hxS (Or.inl h)
    have hxf : x ∉ Function.support f := fun h => hxS (Or.inr h)
    exact hx (by rw [exitExpectation_of_notMem hxU]; simpa using hxf)
  have hm := measurable_exitExpectation hU hf
  have hon : IntegrableOn (exitExpectation U f) (closure S) := by
    refine Measure.integrableOn_of_bounded (M := M) ?_ hm.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    · exact (hSb.isCompact_closure.measure_lt_top).ne
    · rw [Real.norm_eq_abs]; exact abs_exitExpectation_le hfb x
  exact (integrableOn_iff_integrable_of_support_subset (hsupp.trans subset_closure)).mp hon

end General

/-! ### The Markov property at a fixed time -/

section MarkovFixed

variable {U : Set (Euc d)} {f : Euc d → ℝ} {M : ℝ}

/-- **The Markov property at a fixed time `s`**: `E_x[1_{s < T} f(B_T)] = E_x[1_{s < T} h(B_s)]`,
`h = exitExpectation U f`. -/
theorem integral_indicator_exit_eq (hd : 1 ≤ d) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hf : Measurable f) (hfb : ∀ y, |f y| ≤ M) (x : Euc d) (s : ℝ≥0) :
    ∫ ω, {ω : BrownianPath d | (s : ℝ≥0∞) < pathExitTime U (startAt x ω)}.indicator (fun _ => (1 : ℝ)) ω *
        f (startAt x ω (pathExitTime U (startAt x ω)).toNNReal) ∂euclideanWienerLaw d =
      ∫ ω, {ω : BrownianPath d | (s : ℝ≥0∞) < pathExitTime U (startAt x ω)}.indicator (fun _ => (1 : ℝ)) ω *
        exitExpectation U f (startAt x ω s) ∂euclideanWienerLaw d := by
  set E : Set (BrownianPath d) := {ω | (s : ℝ≥0∞) < pathExitTime U (startAt x ω)} with hE
  have hτ : IsStoppingTime (speedTwoFiltration d) (fun _ : BrownianPath d => (s : ℝ≥0∞)) :=
    isStoppingTime_const _ s
  have hms : hτ.measurableSpace = speedTwoFiltration d s := IsStoppingTime.measurableSpace_const _ _
  have hEm : MeasurableSet[speedTwoFiltration d s] E := by
    have h := (isStoppingTime_pathExitTime hU x).measurableSet_le s
    have : E = {ω | pathExitTime U (startAt x ω) ≤ (s : ℝ≥0∞)}ᶜ := by
      ext ω; simp [hE, not_le]
    rw [this]
    exact h.compl
  have hg : Measurable[hτ.measurableSpace] (E.indicator fun _ => (1 : ℝ)) := by
    rw [hms]
    exact measurable_const.indicator hEm
  have hgb : ∀ ω, |E.indicator (fun _ => (1 : ℝ)) ω| ≤ 1 := by
    intro ω
    by_cases hω : ω ∈ E <;> simp [hω]
  have hFb : ∀ y, |exitPositionValue U f y| ≤ M := fun y => hfb _
  have hmain := integral_mul_shift_startAt hτ (ae_of_all _ fun _ => ENNReal.coe_ne_top) x hg hgb
    (measurable_exitPositionValue hU hf) hFb
  simp only [ENNReal.toNNReal_coe] at hmain
  -- identify the left side
  have hleft : (fun ω => E.indicator (fun _ => (1 : ℝ)) ω * exitPositionValue U f (shiftPath s (startAt x ω)))
      =ᵐ[euclideanWienerLaw d] fun ω => E.indicator (fun _ => (1 : ℝ)) ω *
        f (startAt x ω (pathExitTime U (startAt x ω)).toNNReal) := by
    filter_upwards [ae_pathExitTime_ne_top hd hb x] with ω hfin
    by_cases hω : ω ∈ E
    · rw [indicator_of_mem hω, one_mul, one_mul]
      have hadd := add_pathExitTime_shiftPath (U := U) (f := startAt x ω) hω
      have hfin' : pathExitTime U (shiftPath s (startAt x ω)) ≠ ⊤ := by
        intro htop; rw [htop, add_top] at hadd; exact hfin hadd.symm
      have htime : s + (pathExitTime U (shiftPath s (startAt x ω))).toNNReal =
          (pathExitTime U (startAt x ω)).toNNReal := by
        rw [← hadd, ENNReal.toNNReal_add ENNReal.coe_ne_top hfin', ENNReal.toNNReal_coe]
      simp only [exitPositionValue, shiftPath_apply, htime]
    · rw [indicator_of_notMem hω, zero_mul, zero_mul]
  rw [← integral_congr_ae hleft, hmain]
  rfl

/-- Splitting an expectation along `{s < T}` and `{T ≤ s}`. -/
theorem integral_eq_indicator_add {E Ec : Set (BrownianPath d)} (hEcm : MeasurableSet Ec)
    (hEEc : E = Ecᶜ) {φ : BrownianPath d → ℝ} (hφ : Integrable φ (euclideanWienerLaw d)) :
    ∫ ω, φ ω ∂euclideanWienerLaw d = ∫ ω, E.indicator (fun _ => (1 : ℝ)) ω * φ ω ∂euclideanWienerLaw d +
      ∫ ω, Ec.indicator φ ω ∂euclideanWienerLaw d := by
  rw [← integral_add]
  · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases hω : ω ∈ Ec
    · have : ω ∉ E := by rw [hEEc]; exact fun h => h hω
      simp [indicator_of_notMem this, indicator_of_mem hω]
    · have : ω ∈ E := by rw [hEEc]; exact hω
      simp [indicator_of_mem this, indicator_of_notMem hω]
  · refine hφ.bdd_mul (c := 1) ?_ (ae_of_all _ fun ω => ?_)
    · exact (measurable_const.indicator (hEEc ▸ hEcm.compl)).aestronglyMeasurable
    · by_cases hω : ω ∈ E <;> simp [hω]
  · exact hφ.indicator hEcm

/-- `|h(x) - E_x[h(B_s)]| ≤ 2M P_x(T_U ≤ s)`. -/
theorem abs_exitExpectation_sub_le (hd : 1 ≤ d) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hf : Measurable f) (hfb : ∀ y, |f y| ≤ M) (x : Euc d) (s : ℝ≥0) :
    |exitExpectation U f x - ∫ ω, exitExpectation U f (startAt x ω s) ∂euclideanWienerLaw d| ≤
      2 * M * (euclideanWienerLaw d).real {ω | pathExitTime U (startAt x ω) ≤ (s : ℝ≥0∞)} := by
  have hkey := integral_indicator_exit_eq hd hU hb hf hfb x s
  have hEcm : MeasurableSet {ω : BrownianPath d | pathExitTime U (startAt x ω) ≤ (s : ℝ≥0∞)} :=
    measurableSet_le ((measurable_pathExitTime hU).comp (measurable_startAt x)) measurable_const
  have hEEc : {ω : BrownianPath d | (s : ℝ≥0∞) < pathExitTime U (startAt x ω)} =
      {ω : BrownianPath d | pathExitTime U (startAt x ω) ≤ (s : ℝ≥0∞)}ᶜ := by
    ext ω; simp [not_le]
  have hfTm : Measurable fun ω => f (startAt x ω (pathExitTime U (startAt x ω)).toNNReal) :=
    hf.comp (measurable_exit_position hU x)
  have hhsm : Measurable fun ω => exitExpectation U f (startAt x ω s) :=
    (measurable_exitExpectation hU hf).comp
      ((continuous_eval_const s).measurable.comp (measurable_startAt x))
  have hfTi : Integrable (fun ω => f (startAt x ω (pathExitTime U (startAt x ω)).toNNReal))
      (euclideanWienerLaw d) :=
    Integrable.of_bound (C := M) hfTm.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact hfb _)
  have hhsi : Integrable (fun ω => exitExpectation U f (startAt x ω s)) (euclideanWienerLaw d) :=
    Integrable.of_bound (C := M) hhsm.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact abs_exitExpectation_le hfb _)
  have h1 := integral_eq_indicator_add hEcm hEEc hfTi
  have h2 := integral_eq_indicator_add hEcm hEEc hhsi
  have hx : exitExpectation U f x =
      ∫ ω, f (startAt x ω (pathExitTime U (startAt x ω)).toNNReal) ∂euclideanWienerLaw d := rfl
  rw [hx, h1, h2, hkey, add_sub_add_left_eq_sub,
    ← integral_sub (hfTi.indicator hEcm) (hhsi.indicator hEcm)]
  have hcongr : (fun ω => {ω : BrownianPath d | pathExitTime U (startAt x ω) ≤ (s : ℝ≥0∞)}.indicator
      (fun ω => f (startAt x ω (pathExitTime U (startAt x ω)).toNNReal)) ω -
      {ω : BrownianPath d | pathExitTime U (startAt x ω) ≤ (s : ℝ≥0∞)}.indicator
      (fun ω => exitExpectation U f (startAt x ω s)) ω) =
      {ω : BrownianPath d | pathExitTime U (startAt x ω) ≤ (s : ℝ≥0∞)}.indicator
      (fun ω => f (startAt x ω (pathExitTime U (startAt x ω)).toNNReal) -
        exitExpectation U f (startAt x ω s)) := by
    funext ω
    by_cases hω : ω ∈ {ω : BrownianPath d | pathExitTime U (startAt x ω) ≤ (s : ℝ≥0∞)} <;> simp [hω]
  rw [hcongr, integral_indicator hEcm, ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := 2 * M) (measure_lt_top _ _) ?_).trans_eq ?_
  · intro ω _
    rw [Real.norm_eq_abs]
    calc |f (startAt x ω (pathExitTime U (startAt x ω)).toNNReal) -
          exitExpectation U f (startAt x ω s)|
        ≤ |f (startAt x ω (pathExitTime U (startAt x ω)).toNNReal)| +
          |exitExpectation U f (startAt x ω s)| := abs_sub _ _
      _ ≤ M + M := add_le_add (hfb _) (abs_exitExpectation_le hfb _)
      _ = 2 * M := by ring
  · ring

end MarkovFixed

/-! ### Continuity in `U` -/

section Continuity

variable {U : Set (Euc d)} {f : Euc d → ℝ} {M : ℝ}

/-- Pathwise: the exit from `B_ρ(x)` (start `x`) is no earlier than the exit from `B_ρ(0)` (start `0`, same
increments); in fact they are equal. -/
theorem pathExitTime_ball_zero_le (x : Euc d) (ρ : ℝ) (ω : BrownianPath d) :
    pathExitTime (ball (0 : Euc d) ρ) (startAt 0 ω) ≤ pathExitTime (ball x ρ) (startAt x ω) := by
  unfold pathExitTime continuousExitTime
  refine le_iInf fun t => ?_
  refine iInf_le_of_le ⟨t.1, ?_⟩ le_rfl
  have ht := t.2
  simp only [zero_add, startAt_apply, mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] at ht ⊢
  exact ht

/-- `P_0(T_{B_ρ(0)} ≤ s)` is small for small `s > 0`. -/
theorem exists_exit_prob_small {ρ : ℝ} (hρ : 0 < ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℝ≥0, 0 < s ∧ (euclideanWienerLaw d).real
      {ω | pathExitTime (ball (0 : Euc d) ρ) (startAt 0 ω) ≤ (s : ℝ≥0∞)} ≤ ε := by
  set T : BrownianPath d → ℝ≥0∞ := fun ω => pathExitTime (ball (0 : Euc d) ρ) (startAt 0 ω) with hT
  have hTm : Measurable T := (measurable_pathExitTime isOpen_ball).comp (measurable_startAt 0)
  set E : ℕ → Set (BrownianPath d) := fun n => {ω | T ω ≤ (((n : ℝ≥0) + 1)⁻¹ : ℝ≥0)} with hE
  have hEm : ∀ n, MeasurableSet (E n) := fun n => measurableSet_le hTm measurable_const
  have hanti : Antitone E := by
    intro m n hmn ω hω
    change T ω ≤ _ at hω ⊢
    refine hω.trans (ENNReal.coe_le_coe.mpr ?_)
    refine inv_anti₀ (by positivity) ?_
    gcongr
  have hlim := tendsto_measure_iInter_atTop (μ := euclideanWienerLaw d)
    (fun n => (hEm n).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  have hnull : euclideanWienerLaw d (⋂ n, E n) = 0 := by
    refine measure_mono_null (t := {ω | T ω = 0}) ?_ ?_
    · intro ω hω
      simp only [mem_iInter] at hω
      by_contra hne
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hne
      have h1 := hω n
      change T ω ≤ _ at h1
      have h2 : (((((n : ℝ≥0) + 1)⁻¹ : ℝ≥0)) : ℝ≥0∞) ≤ (n : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.coe_inv (by positivity), ENNReal.coe_add, ENNReal.coe_natCast, ENNReal.coe_one]
        exact ENNReal.inv_le_inv.mpr le_self_add
      exact absurd (h1.trans h2) (not_le.mpr hn)
    · rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [ae_startAt_zero (0 : Euc d)] with ω hω
      have hpos : 0 < T ω := continuousExitTime_pos_of_mem isOpen_ball (by simp [hω, hρ])
      exact hpos.ne'
  rw [hnull] at hlim
  have hev := (ENNReal.tendsto_nhds_zero.mp hlim) (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨n, hn⟩ := hev.exists
  refine ⟨((n : ℝ≥0) + 1)⁻¹, by positivity, ?_⟩
  exact ENNReal.toReal_le_of_le_ofReal hε.le hn

/-- **Interior continuity of exit expectations** on an arbitrary bounded open set (strong Feller argument). -/
theorem continuousOn_exitExpectation (hd : 1 ≤ d) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hf : Measurable f) (hfb : ∀ y, |f y| ≤ M) (hfs : Bornology.IsBounded (Function.support f)) :
    ContinuousOn (exitExpectation U f) U := by
  intro x₀ hx₀
  refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.2 fun ε hε => ?_)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hfb 0)
  obtain ⟨ρ', hρ', hball⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  have hρ : 0 < ρ' / 2 := half_pos hρ'
  obtain ⟨s, hs, hsmall⟩ := exists_exit_prob_small hρ (ε := ε / (8 * (M + 1))) (by positivity)
  -- the uniform approximation by `E_x[h(B_s)]`
  have happrox : ∀ y ∈ ball x₀ (ρ' / 2),
      |exitExpectation U f y - ∫ ω, exitExpectation U f (startAt y ω s) ∂euclideanWienerLaw d| ≤ ε / 4 := by
    intro y hy
    refine (abs_exitExpectation_sub_le hd hU hb hf hfb y s).trans ?_
    have hsub : ball y (ρ' / 2) ⊆ U := by
      refine (ball_subset_ball' ?_).trans hball
      rw [mem_ball] at hy
      linarith only [hy]
    have hprob : (euclideanWienerLaw d).real {ω | pathExitTime U (startAt y ω) ≤ (s : ℝ≥0∞)} ≤
        (euclideanWienerLaw d).real
          {ω | pathExitTime (ball (0 : Euc d) (ρ' / 2)) (startAt 0 ω) ≤ (s : ℝ≥0∞)} := by
      refine measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)
      change pathExitTime U (startAt y ω) ≤ (s : ℝ≥0∞) at hω
      change pathExitTime (ball (0 : Euc d) (ρ' / 2)) (startAt 0 ω) ≤ (s : ℝ≥0∞)
      exact (pathExitTime_ball_zero_le y _ ω).trans ((pathExitTime_le_of_subset hsub _).trans hω)
    calc 2 * M * (euclideanWienerLaw d).real {ω | pathExitTime U (startAt y ω) ≤ (s : ℝ≥0∞)}
        ≤ 2 * M * (ε / (8 * (M + 1))) :=
          mul_le_mul_of_nonneg_left (hprob.trans hsmall) (by positivity)
      _ ≤ ε / 4 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith only [hε, hM0]
  -- continuity of `E_x[h(B_s)]`
  have hHc : Continuous fun y : Euc d => ∫ ω, exitExpectation U f (startAt y ω s) ∂euclideanWienerLaw d := by
    simp only [startAt_apply]
    exact continuous_integral_add_eval (measurable_exitExpectation hU hf)
      (integrable_exitExpectation hU hb hf hfb hfs) (by positivity)
  obtain ⟨δ', hδ', hδ'c⟩ := Metric.continuousAt_iff.1 hHc.continuousAt (ε / 2) (half_pos hε)
  refine ⟨min δ' (ρ' / 2), lt_min hδ' hρ, fun {y} hy => ?_⟩
  have hy1 : dist y x₀ < δ' := lt_of_lt_of_le hy (min_le_left _ _)
  have hy2 : y ∈ ball x₀ (ρ' / 2) := lt_of_lt_of_le hy (min_le_right _ _)
  have h1 := happrox y hy2
  have h2 := happrox x₀ (mem_ball_self hρ)
  have h3 := hδ'c hy1
  rw [Real.dist_eq] at h3 ⊢
  have htri : |exitExpectation U f y - exitExpectation U f x₀| ≤
      |exitExpectation U f y - ∫ ω, exitExpectation U f (startAt y ω s) ∂euclideanWienerLaw d| +
        (|∫ ω, exitExpectation U f (startAt y ω s) ∂euclideanWienerLaw d -
          ∫ ω, exitExpectation U f (startAt x₀ ω s) ∂euclideanWienerLaw d| +
        |∫ ω, exitExpectation U f (startAt x₀ ω s) ∂euclideanWienerLaw d - exitExpectation U f x₀|) :=
    (abs_sub_le _ _ _).trans (add_le_add_right (abs_sub_le _ _ _) _)
  rw [abs_sub_comm (∫ ω, exitExpectation U f (startAt x₀ ω s) ∂euclideanWienerLaw d)] at htri
  linarith only [h1, h2, h3, htri]

end Continuity

/-! ### Harmonicity in balls -/

section Harmonic

variable {U : Set (Euc d)} {f : Euc d → ℝ} {M : ℝ}

/-- **The strong Markov property at the exit of an interior ball**: for `B̄_r(c) ⊆ U` and `x ∈ B_r(c)`,
`h(x) = E_x[h(B_{T_B})]`, `h = exitExpectation U f`. -/
theorem exitExpectation_eq_ball (hd : 1 ≤ d) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hf : Measurable f) (hfb : ∀ y, |f y| ≤ M) {c : Euc d} {r : ℝ} (hcl : closedBall c r ⊆ U)
    {x : Euc d} (hx : x ∈ ball c r) :
    exitExpectation U f x = exitExpectation (ball c r) (exitExpectation U f) x := by
  have hτ := isStoppingTime_pathExitTime (isOpen_ball (x := c) (ε := r)) x
  have hfin := ae_pathExitTime_ne_top hd (isBounded_ball (x := c) (r := r)) x
  have hmain := integral_mul_shift_startAt hτ hfin x (g := fun _ => (1 : ℝ)) measurable_const
    (Cg := 1) (fun _ => by simp) (measurable_exitPositionValue hU hf) (CF := M) (fun y => hfb _)
  simp only [one_mul] at hmain
  have hR : exitExpectation (ball c r) (exitExpectation U f) x =
      ∫ ω, ∫ ω', exitPositionValue U f (startAt (startAt x ω (pathExitTime (ball c r) (startAt x ω)).toNNReal) ω')
        ∂euclideanWienerLaw d ∂euclideanWienerLaw d := rfl
  rw [hR, ← hmain, exitExpectation]
  refine integral_congr_ae ?_
  filter_upwards [hfin, ae_pathExitTime_ne_top hd hb x, ae_startAt_zero x] with ω hτfin hTfin h0
  set y := startAt x ω with hy
  have hstart : (0 : Euc d) + y 0 ∈ ball c r := by rw [zero_add, h0]; exact hx
  have hyτ := continuousExitTime_mem_frontier isOpen_ball hstart hτfin
  rw [zero_add] at hyτ
  have hyτU : y (pathExitTime (ball c r) y).toNNReal ∈ U :=
    hcl (sphere_subset_closedBall (frontier_ball_subset_sphere hyτ))
  have hle : pathExitTime (ball c r) y ≤ pathExitTime U y :=
    pathExitTime_le_of_subset (ball_subset_closedBall.trans hcl) y
  have hlt : pathExitTime (ball c r) y < pathExitTime U y := by
    refine lt_of_le_of_ne hle fun heq => ?_
    have hout := continuousExitTime_not_mem hU hTfin
    rw [zero_add] at hout
    exact hout (by
      change y (pathExitTime U y).toNNReal ∈ U
      rw [← heq]; exact hyτU)
  set τ := (pathExitTime (ball c r) y).toNNReal with hτdef
  have hτc : (τ : ℝ≥0∞) = pathExitTime (ball c r) y := ENNReal.coe_toNNReal hτfin
  have hτlt : (τ : ℝ≥0∞) < pathExitTime U y := hτc ▸ hlt
  have hadd := add_pathExitTime_shiftPath (U := U) (f := y) hτlt
  have hfin' : pathExitTime U (shiftPath τ y) ≠ ⊤ := by
    intro htop; rw [htop, add_top] at hadd; exact hTfin hadd.symm
  have htime : τ + (pathExitTime U (shiftPath τ y)).toNNReal = (pathExitTime U y).toNNReal := by
    rw [← hadd, ENNReal.toNNReal_add ENNReal.coe_ne_top hfin', ENNReal.toNNReal_coe]
  simp only [exitPositionValue, shiftPath_apply, htime]

/-- **Approximation by harmonic polynomials**: for `g` bounded measurable and continuous on `∂B_r(c)`, the exit
expectation `E_x[g(B_{T_B})]` is uniformly approximated on `B_r(c)` by harmonic polynomials. -/
theorem exists_polynomial_near_exitExpectation_ball (hd : 2 ≤ d) {c : Euc d} {r : ℝ} (hr : 0 < r)
    {g : Euc d → ℝ} (hg : Measurable g) {M : ℝ} (hgb : ∀ y, |g y| ≤ M) (hgc : ContinuousOn g (sphere c r))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : MvPolynomial (Fin d) ℝ, polynomialLaplacian P = 0 ∧
      ∀ x ∈ ball c r, |exitExpectation (ball c r) g x - polynomialEval P x| ≤ ε := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨P, hP, hnear⟩ := exists_harmonic_polynomial_near_sphere_data hd1 c hr
    (fun x : sphere c r => g x) hgc.domRestrict hε
  refine ⟨P, hP, fun x hx => ?_⟩
  have hharm := isHarmonicOn_polynomialEval_of_laplacian_eq_zero P hP univ
  have hdyn := dynkin_formula_exit_top hd1 isOpen_ball isBounded_ball isOpen_univ (subset_univ _)
    hharm.1 hx
  have hzero : ∀ ω : BrownianPath d, timeIntegral (fun u => Δ (polynomialEval P) (startAt x ω u))
      (pathExitTime (ball c r) (startAt x ω)).toNNReal = 0 := by
    intro ω
    rw [show (fun u => Δ (polynomialEval P) (startAt x ω u)) = fun _ => (0 : ℝ) from
      funext fun u => hharm.2 _ (mem_univ _), timeIntegral_const, zero_mul]
  simp only [hzero, integral_zero, add_zero] at hdyn
  have hexit := ae_startAt_exit_mem_frontier hd1 isOpen_ball (isBounded_ball (x := c) (r := r)) hx
  have hmexit := measurable_exit_position (isOpen_ball (x := c) (ε := r)) x (d := d)
  have hPc : Continuous (polynomialEval P) := (contDiff_polynomialEval P (n := 0)).continuous
  obtain ⟨CP, hCP⟩ := (isCompact_sphere c r).exists_bound_of_continuousOn hPc.continuousOn
  have hPi : Integrable (fun ω => polynomialEval P
      (startAt x ω (pathExitTime (ball c r) (startAt x ω)).toNNReal)) (euclideanWienerLaw d) := by
    refine Integrable.of_bound (C := CP) (hPc.measurable.comp hmexit).aestronglyMeasurable ?_
    filter_upwards [hexit] with ω hω
    exact hCP _ (frontier_ball_subset_sphere hω)
  have hgi : Integrable (fun ω => g (startAt x ω (pathExitTime (ball c r) (startAt x ω)).toNNReal))
      (euclideanWienerLaw d) :=
    Integrable.of_bound (C := M) (hg.comp hmexit).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact hgb _)
  rw [← hdyn, exitExpectation, ← integral_sub hgi hPi, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := ε) ?_).trans_eq (by simp)
  filter_upwards [hexit] with ω hω
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact (hnear ⟨_, frontier_ball_subset_sphere hω⟩).le

/-- **Exit expectations of balls are weakly harmonic** (for boundary data continuous on the sphere). -/
theorem isWeaklyHarmonicOn_exitExpectation_ball (hd : 2 ≤ d) {c : Euc d} {r : ℝ} (hr : 0 < r)
    {g : Euc d → ℝ} (hg : Measurable g) {M : ℝ} (hgb : ∀ y, |g y| ≤ M) (hgc : ContinuousOn g (sphere c r)) :
    IsWeaklyHarmonicOn (exitExpectation (ball c r) g) (ball c r) := by
  intro φ hφ hφc hφB
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hΔc : Continuous (Δ φ) := continuous_laplacian hφ2
  have hΔcs : HasCompactSupport (Δ φ) := hasCompactSupport_laplacian hφc
  have hΔi : Integrable (Δ φ) := hΔc.integrable_of_hasCompactSupport hΔcs
  have hhm : Measurable (exitExpectation (ball c r) g) := measurable_exitExpectation isOpen_ball hg
  have hhi : Integrable (fun x => exitExpectation (ball c r) g x * Δ φ x) :=
    hΔi.bdd_mul (c := M) hhm.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact abs_exitExpectation_le hgb x)
  have hbound : ∀ ε > 0, |∫ x, exitExpectation (ball c r) g x * Δ φ x| ≤ ε * ∫ x, |Δ φ x| := by
    intro ε hε
    obtain ⟨P, hP, hnear⟩ := exists_polynomial_near_exitExpectation_ball hd hr hg hgb hgc hε
    have hPharm := isHarmonicOn_polynomialEval_of_laplacian_eq_zero P hP univ
    have hP0 : ∫ x, polynomialEval P x * Δ φ x = 0 := by
      rw [integral_mul_laplacian_eq_integral_laplacian_mul isOpen_univ hPharm.1 hφ2 hφc (subset_univ _)]
      simp [hPharm.2 _ (mem_univ _)]
    have hPi : Integrable (fun x => polynomialEval P x * Δ φ x) :=
      ((contDiff_polynomialEval P (n := 0)).continuous.mul hΔc).integrable_of_hasCompactSupport
        hΔcs.mul_left
    calc |∫ x, exitExpectation (ball c r) g x * Δ φ x|
        = |∫ x, (exitExpectation (ball c r) g x - polynomialEval P x) * Δ φ x| := by
          simp_rw [sub_mul]
          rw [integral_sub hhi hPi, hP0, sub_zero]
      _ ≤ ∫ x, |(exitExpectation (ball c r) g x - polynomialEval P x) * Δ φ x| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x, ε * |Δ φ x| := by
          refine integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _) (hΔi.abs.const_mul ε)
            (ae_of_all _ fun x => ?_)
          dsimp only
          rw [abs_mul]
          by_cases hx : x ∈ ball c r
          · exact mul_le_mul_of_nonneg_right (hnear x hx) (abs_nonneg _)
          · rw [laplacian_eq_zero_of_notMem_tsupport (g := φ) (fun h => hx (hφB h)), abs_zero,
              mul_zero, mul_zero]
      _ = ε * ∫ x, |Δ φ x| := integral_const_mul _ _
  by_contra hne
  have hpos : 0 < |∫ x, exitExpectation (ball c r) g x * Δ φ x| := abs_pos.2 hne
  set J := |∫ x, exitExpectation (ball c r) g x * Δ φ x| with hJ
  set I := ∫ x, |Δ φ x| with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
  have h1 := hbound (J / (2 * (I + 1))) (by positivity)
  have h2 : J / (2 * (I + 1)) * I < J := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- **Exit expectations are weakly harmonic in every ball `B` with `B̄ ⊆ U`.** -/
theorem isWeaklyHarmonicOn_exitExpectation (hd : 2 ≤ d) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hf : Measurable f) (hfb : ∀ y, |f y| ≤ M) (hfs : Bornology.IsBounded (Function.support f))
    {c : Euc d} {r : ℝ} (hr : 0 < r) (hcl : closedBall c r ⊆ U) :
    IsWeaklyHarmonicOn (exitExpectation U f) (ball c r) := by
  have hd1 : 1 ≤ d := by omega
  have hcont := continuousOn_exitExpectation hd1 hU hb hf hfb hfs
  have hharm := isWeaklyHarmonicOn_exitExpectation_ball hd hr (measurable_exitExpectation hU hf)
    (abs_exitExpectation_le hfb) (hcont.mono (sphere_subset_closedBall.trans hcl))
  intro φ hφ hφc hφB
  rw [← hharm φ hφ hφc hφB]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  by_cases hx : x ∈ ball c r
  · rw [exitExpectation_eq_ball hd1 hU hb hf hfb hcl hx]
  · rw [laplacian_eq_zero_of_notMem_tsupport (g := φ) (fun h => hx (hφB h)), mul_zero, mul_zero]

end Harmonic

end ParameterizedWalk
