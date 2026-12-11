import ParameterizedWalk.Brownian.Dynkin

/-!
# Dynkin's formula up to an exit time, and exit times of balls

Blueprint W5, Lemma 9.9.A and W5 notes (d), item M4, for `φ ∈ C²` on a neighbourhood of the closure of a bounded open set
`U` (no compact support needed):

* `exists_compactSupport_eq_on_closure`: the cutoff reducing to `φ ∈ C²_c`;
* `dynkin_formula_exit`: `E_x[φ(B_{τ_U∧t})] = φ(x) + E_x ∫_0^{τ_U∧t} Δφ(B_s) ds`;
* `lintegral_pathExitTime_ball`: `E_x[τ_{B_r(x₀)}] = (r² - |x - x₀|²)/(2d)` (generator `Δ`);
* `lintegral_pathExitTime_le_of_subset_ball`, `lintegral_pathExitTime_ne_top`: `E_x[τ_U] ≤ r²/(2d)` for `U ⊆ B_r(x₀)`
  (the moment bound of Lemma 9.9.A);
* `dynkin_formula_exit_top`: `E_x[φ(B_{τ_U})] = φ(x) + E_x ∫_0^{τ_U} Δφ(B_s) ds`;
* `eq_integral_timeIntegral_of_poisson`: `φ(x) = E_x ∫_0^{τ_U} h(B_s) ds` if `-Δφ = h` in `U` and `φ = 0` on `∂U`;
* `occupationIntegral_ofReal`, `brownianLIntegral_occupationIntegral_ofReal`: the bridge to the frozen
  `occupationIntegral` and `brownianLIntegral`.
-/

open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace Laplacian
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

lemma timeIntegral_congr {a b : ℝ≥0 → ℝ} {t : ℝ≥0} (h : ∀ u ≤ t, a u = b u) :
    timeIntegral a t = timeIntegral b t := by
  refine intervalIntegral.integral_congr fun s hs => h _ ?_
  rw [uIcc_of_le t.coe_nonneg] at hs
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs.1]
  exact hs.2

lemma timeIntegral_const (c : ℝ) (t : ℝ≥0) : timeIntegral (fun _ => c) t = c * t := by
  simp [timeIntegral, mul_comm]

/-- Almost surely, `B` from `x ∈ U` stays in the closure of `U` up to its exit time. -/
lemma ae_forall_le_exit_mem_closure {U : Set (Euc d)} (hU : IsOpen U) {x : Euc d} (hx : x ∈ U) :
    ∀ᵐ ω ∂euclideanWienerLaw d, ∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ pathExitTime U (startAt x ω) →
      startAt x ω s ∈ closure U := by
  filter_upwards [ae_startAt_zero x] with ω hω s hs
  exact mem_closure_of_le_pathExitTime hU (by rw [hω]; exact hx) hs

/-- **The cutoff.** A function which is `C²` on an open neighbourhood `W` of the compact set `K` agrees on `K`, with its
Laplacian and gradient, with a compactly supported `C²` function. -/
theorem exists_compactSupport_eq_on_closure {K W : Set (Euc d)} (hK : IsCompact K) (hW : IsOpen W)
    (hKW : K ⊆ W) {φ : Euc d → ℝ} (hφ : ContDiffOn ℝ 2 φ W) :
    ∃ ψ : Euc d → ℝ, ContDiff ℝ 2 ψ ∧ HasCompactSupport ψ ∧
      ∀ y ∈ K, ψ y = φ y ∧ Δ ψ y = Δ φ y ∧ gradient ψ y = gradient φ y := by
  obtain ⟨ψ, V, hψ, hc, _, hV, hKV, hEq⟩ :=
    exists_contDiff_compactSupport_eq_on_nhds (n := 2) hK hW hKW hφ
  refine ⟨ψ, hψ, hc, fun y hy => ⟨hEq (hKV hy), ?_, ?_⟩⟩
  · have hev : ψ =ᶠ[𝓝 y] φ := by
      filter_upwards [hV.mem_nhds (hKV hy)] with z hz using hEq hz
    exact (laplacian_congr_nhds hev).self_of_nhds
  · have hev : ψ =ᶠ[𝓝 y] φ := by
      filter_upwards [hV.mem_nhds (hKV hy)] with z hz using hEq hz
    rw [gradient, gradient, hev.fderiv_eq]

section Local

variable {U W : Set (Euc d)} {φ : Euc d → ℝ} {x : Euc d}

/-- **Dynkin's formula up to the exit time of a bounded open set**, for `φ ∈ C²` near its closure. -/
theorem dynkin_formula_exit (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hW : IsOpen W)
    (hUW : closure U ⊆ W) (hφ : ContDiffOn ℝ 2 φ W) (hx : x ∈ U) (t : ℝ≥0) :
    ∫ ω, φ (startAt x ω (stopTimeAt (fun ω => pathExitTime U (startAt x ω)) t ω))
        ∂euclideanWienerLaw d = φ x +
      ∫ ω, timeIntegral (fun u => Δ φ (startAt x ω u))
        (stopTimeAt (fun ω => pathExitTime U (startAt x ω)) t ω) ∂euclideanWienerLaw d := by
  obtain ⟨ψ, hψ, hc, hEq⟩ :=
    exists_compactSupport_eq_on_closure hUb.isCompact_closure hW hUW hφ
  set τ : BrownianPath d → ℝ≥0∞ := fun ω => pathExitTime U (startAt x ω) with hτdef
  have hτ : IsStoppingTime (speedTwoFiltration d) τ := isStoppingTime_pathExitTime hU x
  have hmain := dynkin_formula hψ hc x hτ t
  have hae := ae_forall_le_exit_mem_closure hU hx
  have h1 : (fun ω => ψ (startAt x ω (stopTimeAt τ t ω))) =ᵐ[euclideanWienerLaw d]
      fun ω => φ (startAt x ω (stopTimeAt τ t ω)) := by
    filter_upwards [hae] with ω hω
    refine (hEq _ (hω _ ?_)).1
    rw [coe_stopTimeAt]
    exact min_le_left _ _
  have h2 : (fun ω => timeIntegral (fun u => Δ ψ (startAt x ω u)) (stopTimeAt τ t ω))
      =ᵐ[euclideanWienerLaw d]
      fun ω => timeIntegral (fun u => Δ φ (startAt x ω u)) (stopTimeAt τ t ω) := by
    filter_upwards [hae] with ω hω
    refine timeIntegral_congr fun u hu => (hEq _ (hω _ ?_)).2.1
    refine (ENNReal.coe_le_coe.mpr hu).trans ?_
    rw [coe_stopTimeAt]
    exact min_le_left _ _
  rw [integral_congr_ae h1, integral_congr_ae h2, (hEq x (subset_closure hx)).1] at hmain
  exact hmain

end Local

/-! ### Exit times of balls -/

/-- `Δ ‖y - x₀‖² = 2d`. -/
theorem laplacian_norm_sub_sq (x₀ y : Euc d) : Δ (fun z : Euc d => ‖z - x₀‖ ^ 2) y = 2 * d := by
  have hC : ContDiff ℝ 2 fun z : Euc d => ‖z - x₀‖ ^ 2 := (contDiff_id.sub contDiff_const).norm_sq ℝ
  rw [laplacian_eq_sum_coordinate_second isOpen_univ hC.contDiffOn (mem_univ y)]
  have h : ∀ i : Fin d, fderiv ℝ (fun w : Euc d => fderiv ℝ (fun z : Euc d => ‖z - x₀‖ ^ 2) w
      (EuclideanSpace.basisFun (Fin d) ℝ i)) y (EuclideanSpace.basisFun (Fin d) ℝ i) = 2 := by
    intro i
    set e := EuclideanSpace.basisFun (Fin d) ℝ i with he
    have hf : (fun w : Euc d => fderiv ℝ (fun z : Euc d => ‖z - x₀‖ ^ 2) w e) =
        fun w => 2 * (⟪e, w⟫_ℝ - ⟪e, x₀⟫_ℝ) := by
      funext w
      have hd : HasFDerivAt (fun z : Euc d => ‖z - x₀‖ ^ 2)
          (2 • (innerSL ℝ (w - x₀)).comp (ContinuousLinearMap.id ℝ (Euc d))) w :=
        ((hasFDerivAt_id w).sub_const x₀).norm_sq
      rw [hd.fderiv]
      simp [real_inner_comm]
    rw [hf]
    have hfd : HasFDerivAt (fun w : Euc d => 2 * (⟪e, w⟫_ℝ - ⟪e, x₀⟫_ℝ)) ((2 : ℝ) • innerSL ℝ e) y :=
      (((innerSL ℝ e).hasFDerivAt).sub_const _).const_mul 2
    rw [hfd.fderiv]
    simp [e]
  simp_rw [h]
  simp
  ring

/-- **Exit times of balls**: `E_x[τ_{B_r(x₀)}] = (r² - |x - x₀|²)/(2d)` for `x ∈ B_r(x₀)`; the generator of `B` is `Δ`. -/
theorem lintegral_pathExitTime_ball (hd : 1 ≤ d) {x₀ x : Euc d} {r : ℝ} (hx : x ∈ Metric.ball x₀ r) :
    ∫⁻ ω, pathExitTime (Metric.ball x₀ r) (startAt x ω) ∂euclideanWienerLaw d =
      ENNReal.ofReal ((r ^ 2 - ‖x - x₀‖ ^ 2) / (2 * d)) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hU : IsOpen (Metric.ball x₀ r) := Metric.isOpen_ball
  have hUb : Bornology.IsBounded (Metric.ball x₀ r) := Metric.isBounded_ball
  have hr : 0 < r := (dist_nonneg).trans_lt (Metric.mem_ball.mp hx)
  set τ : BrownianPath d → ℝ≥0∞ := fun ω => pathExitTime (Metric.ball x₀ r) (startAt x ω) with hτdef
  have hτ : IsStoppingTime (speedTwoFiltration d) τ := isStoppingTime_pathExitTime hU x
  have hfin : ∀ᵐ ω ∂euclideanWienerLaw d, τ ω ≠ ⊤ := ae_pathExitTime_ne_top hd hUb x
  have hC : ContDiff ℝ 2 fun z : Euc d => ‖z - x₀‖ ^ 2 := (contDiff_id.sub contDiff_const).norm_sq ℝ
  -- the identity at the times `τ ∧ n`
  have hid (n : ℕ) : ∫ ω, ‖startAt x ω (stopTimeAt τ (n : ℝ≥0) ω) - x₀‖ ^ 2 ∂euclideanWienerLaw d =
      ‖x - x₀‖ ^ 2 + 2 * d * ∫ ω, (stopTimeAt τ (n : ℝ≥0) ω : ℝ) ∂euclideanWienerLaw d := by
    have h := dynkin_formula_exit hU hUb isOpen_univ (subset_univ _) hC.contDiffOn hx (n : ℝ≥0)
    simp only [laplacian_norm_sub_sq, timeIntegral_const] at h
    rw [integral_const_mul] at h
    exact h
  have hae := ae_forall_le_exit_mem_closure hU hx
  have hclosure : closure (Metric.ball x₀ r) ⊆ Metric.closedBall x₀ r := Metric.closure_ball_subset_closedBall
  have hbound (n : ℕ) : ∀ᵐ ω ∂euclideanWienerLaw d,
      ‖‖startAt x ω (stopTimeAt τ (n : ℝ≥0) ω) - x₀‖ ^ 2‖ ≤ r ^ 2 := by
    filter_upwards [hae] with ω hω
    have hmem := hclosure (hω (stopTimeAt τ (n : ℝ≥0) ω) (by
      rw [coe_stopTimeAt]
      exact min_le_left _ _))
    rw [Metric.mem_closedBall, dist_eq_norm] at hmem
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
  have hmB (n : ℕ) : Measurable fun ω => ‖startAt x ω (stopTimeAt τ (n : ℝ≥0) ω) - x₀‖ ^ 2 :=
    measurable_stoppedAt_of_adapted_aux hτ (stronglyAdapted_comp_startAt hC.continuous x)
      (continuous_comp_startAt hC.continuous x) _
  -- at the exit time, the path is on the sphere
  have hlim : Tendsto (fun n : ℕ => ∫ ω, ‖startAt x ω (stopTimeAt τ (n : ℝ≥0) ω) - x₀‖ ^ 2 ∂euclideanWienerLaw d)
      atTop (𝓝 (r ^ 2)) := by
    have h := tendsto_integral_of_dominated_convergence (μ := euclideanWienerLaw d)
      (F := fun (n : ℕ) ω => ‖startAt x ω (stopTimeAt τ (n : ℝ≥0) ω) - x₀‖ ^ 2) (f := fun _ => r ^ 2)
      (fun _ => r ^ 2) (fun n => (hmB n).aestronglyMeasurable) (integrable_const _) hbound ?_
    · simpa using h
    · filter_upwards [hfin, ae_startAt_zero x] with ω hω h0
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_stopTimeAt_eq hω] with n hn
      rw [hn]
      have hstart : startAt x ω 0 ∈ Metric.ball x₀ r := by rw [h0]; exact hx
      have hfr : startAt x ω (τ ω).toNNReal ∈ frontier (Metric.ball x₀ r) := by
        have := continuousExitTime_mem_frontier (ω := startAt x ω) (z := 0) hU (by simpa using hstart)
          hω
        simpa [pathExitTime, τ] using this
      rw [frontier_ball x₀ hr.ne'] at hfr
      have hsph := hfr
      rw [mem_sphere_iff_norm] at hsph
      rw [hsph]
  -- the mean of `τ ∧ n`
  have hmeanT (n : ℕ) : ∫ ω, (stopTimeAt τ (n : ℝ≥0) ω : ℝ) ∂euclideanWienerLaw d =
      (∫ ω, ‖startAt x ω (stopTimeAt τ (n : ℝ≥0) ω) - x₀‖ ^ 2 ∂euclideanWienerLaw d - ‖x - x₀‖ ^ 2) /
        (2 * d) := by
    rw [hid n]
    field_simp
    ring
  have hTlim : Tendsto (fun n : ℕ => ∫ ω, (stopTimeAt τ (n : ℝ≥0) ω : ℝ) ∂euclideanWienerLaw d) atTop
      (𝓝 ((r ^ 2 - ‖x - x₀‖ ^ 2) / (2 * d))) := by
    simp only [hmeanT]
    exact (hlim.sub tendsto_const_nhds).div_const _
  have hTm (n : ℕ) : Measurable fun ω => stopTimeAt τ (n : ℝ≥0) ω :=
    ENNReal.measurable_toNNReal.comp (hτ.measurable'.min measurable_const)
  -- monotone convergence
  have hENN (n : ℕ) : ∫⁻ ω, min (τ ω) (n : ℝ≥0) ∂euclideanWienerLaw d =
      ENNReal.ofReal (∫ ω, (stopTimeAt τ (n : ℝ≥0) ω : ℝ) ∂euclideanWienerLaw d) := by
    have hi : Integrable (fun ω => (stopTimeAt τ (n : ℝ≥0) ω : ℝ)) (euclideanWienerLaw d) :=
      Integrable.of_bound (hTm n).coe_nnreal_real.aestronglyMeasurable (n : ℝ≥0)
        (Eventually.of_forall fun ω => by
          rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
          exact_mod_cast stopTimeAt_le τ _ ω)
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun ω => NNReal.coe_nonneg _)]
    refine lintegral_congr fun ω => ?_
    rw [ENNReal.ofReal_coe_nnreal, coe_stopTimeAt]
  have hmono : Monotone fun (n : ℕ) ω => min (τ ω) ((n : ℝ≥0) : ℝ≥0∞) := fun m n hmn ω =>
    min_le_min_left _ (ENNReal.coe_le_coe.mpr (Nat.cast_le.mpr hmn))
  have hsup : ∀ᵐ ω ∂euclideanWienerLaw d, ⨆ n : ℕ, min (τ ω) ((n : ℝ≥0) : ℝ≥0∞) = τ ω := by
    filter_upwards [hfin] with ω hω
    apply le_antisymm (iSup_le fun n => min_le_left _ _)
    obtain ⟨N, hN⟩ := exists_nat_ge (τ ω).toNNReal
    refine le_iSup_of_le N ?_
    rw [min_eq_left]
    rw [← ENNReal.coe_toNNReal hω]
    exact ENNReal.coe_le_coe.mpr hN
  have hconv : Tendsto (fun n : ℕ => ∫⁻ ω, min (τ ω) ((n : ℝ≥0) : ℝ≥0∞) ∂euclideanWienerLaw d) atTop
      (𝓝 (∫⁻ ω, τ ω ∂euclideanWienerLaw d)) := by
    have hL := lintegral_iSup (μ := euclideanWienerLaw d)
      (f := fun (n : ℕ) ω => min (τ ω) ((n : ℝ≥0) : ℝ≥0∞))
      (fun n => hτ.measurable'.min measurable_const) hmono
    rw [← lintegral_congr_ae hsup, hL]
    exact tendsto_atTop_iSup fun m n hmn => lintegral_mono (hmono hmn)
  simp only [hENN] at hconv
  exact tendsto_nhds_unique hconv (ENNReal.continuous_ofReal.tendsto _ |>.comp hTlim)

lemma pathExitTime_le_of_subset {U U' : Set (Euc d)} (h : U ⊆ U') (f : BrownianPath d) :
    pathExitTime U f ≤ pathExitTime U' f := by
  refine le_iInf fun t => ?_
  refine continuousExitTime_le_of_not_mem fun hmem => t.2 (h hmem)

/-- **The moment bound of Lemma 9.9.A**: `E_x[τ_U] ≤ r²/(2d)` for `U ⊆ B_r(x₀)` and every starting point. -/
theorem lintegral_pathExitTime_le_of_subset_ball (hd : 1 ≤ d) {U : Set (Euc d)} {x₀ : Euc d} {r : ℝ}
    (hU : U ⊆ Metric.ball x₀ r) (x : Euc d) :
    ∫⁻ ω, pathExitTime U (startAt x ω) ∂euclideanWienerLaw d ≤ ENNReal.ofReal (r ^ 2 / (2 * d)) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  refine (lintegral_mono fun ω => pathExitTime_le_of_subset hU _).trans ?_
  by_cases hx : x ∈ Metric.ball x₀ r
  · rw [lintegral_pathExitTime_ball hd hx]
    refine ENNReal.ofReal_le_ofReal ?_
    gcongr
    nlinarith [sq_nonneg ‖x - x₀‖]
  · have h0 : (fun ω => pathExitTime (Metric.ball x₀ r) (startAt x ω)) =ᵐ[euclideanWienerLaw d]
        fun _ => 0 := by
      filter_upwards [ae_startAt_zero x] with ω hω
      refine continuousExitTime_eq_zero_of_not_mem ?_
      rw [zero_add, hω]
      exact hx
    rw [lintegral_congr_ae h0]
    simp

/-- The exit time of `B` from a bounded set has a finite mean. -/
theorem lintegral_pathExitTime_ne_top (hd : 1 ≤ d) {U : Set (Euc d)} (hU : Bornology.IsBounded U)
    (x : Euc d) : ∫⁻ ω, pathExitTime U (startAt x ω) ∂euclideanWienerLaw d ≠ ⊤ := by
  obtain ⟨R, hR⟩ := hU.subset_ball (0 : Euc d)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_pathExitTime_le_of_subset_ball hd hR x)

/-- The real form of `lintegral_pathExitTime_ball`. -/
theorem integral_toReal_pathExitTime_ball (hd : 1 ≤ d) {x₀ x : Euc d} {r : ℝ}
    (hx : x ∈ Metric.ball x₀ r) :
    ∫ ω, (pathExitTime (Metric.ball x₀ r) (startAt x ω)).toReal ∂euclideanWienerLaw d =
      (r ^ 2 - ‖x - x₀‖ ^ 2) / (2 * d) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hr : ‖x - x₀‖ < r := by simpa [dist_eq_norm] using hx
  have hnn : 0 ≤ (r ^ 2 - ‖x - x₀‖ ^ 2) / (2 * d) := by
    apply div_nonneg _ (by positivity)
    nlinarith [norm_nonneg (x - x₀)]
  have hτ := isStoppingTime_pathExitTime (U := Metric.ball x₀ r) Metric.isOpen_ball x
  rw [integral_toReal hτ.measurable'.aemeasurable
    (ae_lt_top hτ.measurable' (lintegral_pathExitTime_ne_top hd Metric.isBounded_ball x)),
    lintegral_pathExitTime_ball hd hx, ENNReal.toReal_ofReal hnn]

/-! ### Dynkin's formula at the exit time -/

section Exit

variable {U W : Set (Euc d)} {φ : Euc d → ℝ} {x : Euc d}

/-- **Dynkin's formula at the exit time** of a bounded open set, for `φ ∈ C²` near the closure:
`E_x[φ(B_{τ_U})] = φ(x) + E_x ∫_0^{τ_U} Δφ(B_s) ds`. -/
theorem dynkin_formula_exit_top (hd : 1 ≤ d) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hW : IsOpen W) (hUW : closure U ⊆ W) (hφ : ContDiffOn ℝ 2 φ W) (hx : x ∈ U) :
    ∫ ω, φ (startAt x ω (pathExitTime U (startAt x ω)).toNNReal) ∂euclideanWienerLaw d = φ x +
      ∫ ω, timeIntegral (fun u => Δ φ (startAt x ω u)) (pathExitTime U (startAt x ω)).toNNReal
        ∂euclideanWienerLaw d := by
  obtain ⟨ψ, hψ, hc, hEq⟩ :=
    exists_compactSupport_eq_on_closure hUb.isCompact_closure hW hUW hφ
  have hτ := isStoppingTime_pathExitTime hU x
  have hmain := dynkin_formula_of_lintegral_ne_top hψ hc x hτ (lintegral_pathExitTime_ne_top hd hUb x)
  have hae := ae_forall_le_exit_mem_closure hU hx
  have h1 : (fun ω => ψ (startAt x ω (pathExitTime U (startAt x ω)).toNNReal))
      =ᵐ[euclideanWienerLaw d]
      fun ω => φ (startAt x ω (pathExitTime U (startAt x ω)).toNNReal) := by
    filter_upwards [hae] with ω hω
    exact (hEq _ (hω _ ENNReal.coe_toNNReal_le_self)).1
  have h2 : (fun ω => timeIntegral (fun u => Δ ψ (startAt x ω u))
      (pathExitTime U (startAt x ω)).toNNReal) =ᵐ[euclideanWienerLaw d]
      fun ω => timeIntegral (fun u => Δ φ (startAt x ω u))
        (pathExitTime U (startAt x ω)).toNNReal := by
    filter_upwards [hae] with ω hω
    refine timeIntegral_congr fun u hu => (hEq _ (hω _ ?_)).2.1
    exact (ENNReal.coe_le_coe.mpr hu).trans ENNReal.coe_toNNReal_le_self
  rw [integral_congr_ae h1, integral_congr_ae h2, (hEq x (subset_closure hx)).1] at hmain
  exact hmain

/-- Almost surely, `B` from `x ∈ U` exits a bounded open set `U` at a boundary point. -/
theorem ae_startAt_exit_mem_frontier (hd : 1 ≤ d) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hx : x ∈ U) :
    ∀ᵐ ω ∂euclideanWienerLaw d,
      startAt x ω (pathExitTime U (startAt x ω)).toNNReal ∈ frontier U := by
  filter_upwards [ae_pathExitTime_ne_top hd hUb x, ae_startAt_zero x] with ω hω h0
  have hstart : startAt x ω 0 ∈ U := by rw [h0]; exact hx
  have := continuousExitTime_mem_frontier (ω := startAt x ω) (z := 0) hU (by simpa using hstart) hω
  simpa [pathExitTime] using this

/-- The Poisson representation (blueprint W5, Lemma 9.9.A, for `C²` solutions): if `-Δφ = h` on the closure of a bounded
open set `U` and `φ = 0` on `∂U`, then `φ(x) = E_x ∫_0^{τ_U} h(B_s) ds`. -/
theorem eq_integral_timeIntegral_of_poisson (hd : 1 ≤ d) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hW : IsOpen W) (hUW : closure U ⊆ W) (hφ : ContDiffOn ℝ 2 φ W)
    {h : Euc d → ℝ} (hh : ∀ y ∈ closure U, h y = -Δ φ y) (hzero : ∀ y ∈ frontier U, φ y = 0)
    (hx : x ∈ U) :
    φ x = ∫ ω, timeIntegral (fun u => h (startAt x ω u)) (pathExitTime U (startAt x ω)).toNNReal
      ∂euclideanWienerLaw d := by
  have hmain := dynkin_formula_exit_top hd hU hUb hW hUW hφ hx
  have h0 : (fun ω => φ (startAt x ω (pathExitTime U (startAt x ω)).toNNReal))
      =ᵐ[euclideanWienerLaw d] fun _ => 0 := by
    filter_upwards [ae_startAt_exit_mem_frontier hd hU hUb hx] with ω hω
    exact hzero _ hω
  rw [integral_congr_ae h0] at hmain
  simp only [integral_zero] at hmain
  have hae := ae_forall_le_exit_mem_closure hU hx
  have h1 : (fun ω => timeIntegral (fun u => h (startAt x ω u))
      (pathExitTime U (startAt x ω)).toNNReal) =ᵐ[euclideanWienerLaw d]
      fun ω => -timeIntegral (fun u => Δ φ (startAt x ω u))
        (pathExitTime U (startAt x ω)).toNNReal := by
    filter_upwards [hae] with ω hω
    have hcongr : timeIntegral (fun u => h (startAt x ω u)) (pathExitTime U (startAt x ω)).toNNReal =
        timeIntegral (fun u => -1 * Δ φ (startAt x ω u)) (pathExitTime U (startAt x ω)).toNNReal := by
      refine timeIntegral_congr fun u hu => ?_
      rw [hh _ (hω _ ((ENNReal.coe_le_coe.mpr hu).trans ENNReal.coe_toNNReal_le_self))]
      ring
    rw [hcongr, timeIntegral_const_mul (a := fun u => Δ φ (startAt x ω u))]
    ring
  rw [integral_congr_ae h1, integral_neg]
  linarith

end Exit

/-! ### The bridge to the frozen occupation integral -/

/-- The frozen `occupationIntegral` of a nonnegative continuous function is the time integral up to the exit time. -/
theorem occupationIntegral_ofReal {U : Set (Euc d)} {f : BrownianPath d} {h : Euc d → ℝ}
    (hc : Continuous h) (hnn : ∀ y, 0 ≤ h y) (hfin : pathExitTime U f ≠ ⊤) :
    occupationIntegral U (fun y => ENNReal.ofReal (h y)) f =
      ENNReal.ofReal (timeIntegral (fun u => h (f u)) (pathExitTime U f).toNNReal) := by
  set T : ℝ≥0 := (pathExitTime U f).toNNReal with hT
  have hTc : pathExitTime U f = (T : ℝ≥0∞) := (ENNReal.coe_toNNReal hfin).symm
  have hcomp : Continuous fun t : ℝ => h (f t.toNNReal) :=
    hc.comp (f.continuous.comp continuous_real_toNNReal)
  have hS : MeasurableSet {t : ℝ | (t.toNNReal : ℝ≥0∞) < pathExitTime U f} :=
    measurableSet_lt measurable_real_toNNReal.coe_nnreal_ennreal measurable_const
  have hset : {t : ℝ | (t.toNNReal : ℝ≥0∞) < pathExitTime U f} ∩ Ioi (0 : ℝ) = Ioo (0 : ℝ) T := by
    ext t
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo, hTc, ENNReal.coe_lt_coe]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h2, ?_⟩
      rwa [← NNReal.coe_lt_coe, Real.coe_toNNReal _ h2.le] at h1
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h1⟩
      rwa [← NNReal.coe_lt_coe, Real.coe_toNNReal _ h1.le]
  have hint : IntegrableOn (fun t : ℝ => h (f t.toNNReal)) (Ioo (0 : ℝ) T) :=
    (hcomp.integrableOn_Icc (a := (0 : ℝ)) (b := (T : ℝ))).mono_set Ioo_subset_Icc_self
  rw [occupationIntegral, setLIntegral_indicator hS, hset,
    ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun t => hnn _),
    timeIntegral, intervalIntegral.integral_of_le T.coe_nonneg, integral_Ioc_eq_integral_Ioo]

/-- `E_x[∫_0^{τ_U} h(B_s) ds]`, in the frozen `brownianLIntegral` and `occupationIntegral`, is the mean of the real time
integral, for `h ≥ 0` continuous and bounded, and `U` bounded and open. -/
theorem brownianLIntegral_occupationIntegral_ofReal (hd : 1 ≤ d) {U : Set (Euc d)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {h : Euc d → ℝ} (hc : Continuous h) (hnn : ∀ y, 0 ≤ h y) {C : ℝ}
    (hC : ∀ y, h y ≤ C) (x : Euc d) :
    brownianLIntegral x (occupationIntegral U fun y => ENNReal.ofReal (h y)) =
      ENNReal.ofReal (∫ ω, timeIntegral (fun u => h (startAt x ω u))
        (pathExitTime U (startAt x ω)).toNNReal ∂euclideanWienerLaw d) := by
  have hτ := isStoppingTime_pathExitTime hU x
  have h1 := lintegral_pathExitTime_ne_top hd hUb x
  have hC0 : 0 ≤ C := (hnn 0).trans (hC 0)
  have hτi := integrable_toReal_stopping hτ h1
  have hm : Measurable fun ω => timeIntegral (fun u => h (startAt x ω u))
      (pathExitTime U (startAt x ω)).toNNReal :=
    measurable_comp_toNNReal_aux
      (fun ω => continuous_timeIntegral (continuous_comp_startAt hc x ω))
      (fun t => ((stronglyAdapted_timeIntegral (stronglyAdapted_comp_startAt hc x)
        (continuous_comp_startAt hc x) t).mono ((speedTwoFiltration d).le t)).measurable)
      hτ.measurable'
  have hi : Integrable (fun ω => timeIntegral (fun u => h (startAt x ω u))
      (pathExitTime U (startAt x ω)).toNNReal) (euclideanWienerLaw d) := by
    refine (hτi.const_mul C).mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    refine abs_timeIntegral_le (C := C) fun u _ => ?_
    rw [abs_of_nonneg (hnn _)]
    exact hC _
  have hnnT : ∀ ω, 0 ≤ timeIntegral (fun u => h (startAt x ω u))
      (pathExitTime U (startAt x ω)).toNNReal := fun ω =>
    intervalIntegral.integral_nonneg (NNReal.coe_nonneg _) fun _ _ => hnn _
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hnnT), brownianLIntegral]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_pathExitTime_ne_top hd hUb x] with ω hω
  exact occupationIntegral_ofReal hc hnn hω

/-! ### Functionals of the path, and formula (D) on exit times -/

/-- The functional `f ↦ ∫_0^t g(f(s)) ds` of the absolute path is measurable, and adapted to the natural filtration. -/
theorem stronglyMeasurable_timeIntegral_path {g : Euc d → ℝ} (hg : Continuous g) (t : ℝ≥0) :
    StronglyMeasurable[brownianNaturalFiltration d t]
      fun f : BrownianPath d => timeIntegral (fun u => g (f u)) t := by
  have ha : StronglyAdapted (brownianNaturalFiltration d)
      fun (u : ℝ≥0) (f : BrownianPath d) => g (f u) := fun u =>
    (hg.measurable.comp (measurable_eval_natural le_rfl)).stronglyMeasurable
  exact stronglyAdapted_timeIntegral ha (fun f => hg.comp f.continuous) t

theorem measurable_timeIntegral_path {g : Euc d → ℝ} (hg : Continuous g) (t : ℝ≥0) :
    Measurable fun f : BrownianPath d => timeIntegral (fun u => g (f u)) t :=
  ((stronglyMeasurable_timeIntegral_path hg t).mono ((brownianNaturalFiltration d).le t)).measurable

/-- `f ↦ ∫_0^t g(f(s)) ds` only depends on the path up to time `t`. -/
lemma timeIntegral_path_congr {g : Euc d → ℝ} {f₁ f₂ : BrownianPath d} {t : ℝ≥0}
    (h : ∀ s ≤ t, f₁ s = f₂ s) :
    timeIntegral (fun u => g (f₁ u)) t = timeIntegral (fun u => g (f₂ u)) t :=
  timeIntegral_congr fun u hu => by rw [h u hu]

/-- Additivity of `A_t = ∫_0^t g(f(s)) ds` along the shift: `A_{s+t}(f) = A_s(f) + A_t(θ_s f)`. -/
lemma timeIntegral_path_add {g : Euc d → ℝ} (hg : Continuous g) (f : BrownianPath d) (s t : ℝ≥0) :
    timeIntegral (fun u => g (f u)) (s + t) = timeIntegral (fun u => g (f u)) s +
      timeIntegral (fun u => g (shiftPath s f u)) t :=
  timeIntegral_add (a := fun u => g (f u)) (hg.comp f.continuous) s t

section ExitD

variable {U : Set (Euc d)} {φ ψ : Euc d → ℝ} {x : Euc d}

/-- Two functions with the same values and Laplacians on the closure of `U` have the same Dynkin process up to the exit
time, almost surely. -/
theorem ae_dynkinProcess_eq_of_eqOn_closure (hU : IsOpen U) (hx : x ∈ U)
    (h : ∀ y ∈ closure U, ψ y = φ y ∧ Δ ψ y = Δ φ y) :
    ∀ᵐ ω ∂euclideanWienerLaw d, ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ pathExitTime U (startAt x ω) →
      dynkinProcess ψ x t ω = dynkinProcess φ x t ω := by
  filter_upwards [ae_forall_le_exit_mem_closure hU hx] with ω hω t ht
  rw [dynkinProcess, dynkinProcess, (h _ (hω t ht)).1, (h x (subset_closure hx)).1,
    timeIntegral_congr (a := fun u => Δ ψ (startAt x ω u)) (b := fun u => Δ φ (startAt x ω u))
      fun u hu => (h _ (hω u ((ENNReal.coe_le_coe.mpr hu).trans ht))).2]

/-- **Formula (D) on exit times with an explicit constant**: for `ψ ∈ C²_c` with `|∇ψ|² ≤ K` on the closure of the open
set `U ⊆ B_r(x₀)`, and `x ∈ U`: `E_x[sup_t M_{τ_U ∧ t}²] ≤ 8 K r²/(2d)`, and
`E_x[M_{τ_U}²] ≤ 2 K r²/(2d)`. This is the form used for (9.5a). -/
theorem lintegral_iSup_iSupSq_exit_le (hd : 1 ≤ d) (hU : IsOpen U) {x₀ : Euc d} {r : ℝ}
    (hsub : U ⊆ Metric.ball x₀ r) (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ y ∈ closure U, ‖gradient ψ y‖ ^ 2 ≤ K) (hx : x ∈ U) :
    ∫⁻ ω, ⨆ T : ℕ, iSupSq (stoppedAt (dynkinProcess ψ x) fun ω => pathExitTime U (startAt x ω))
        (T : ℝ≥0) ω ∂euclideanWienerLaw d ≤ 8 * ENNReal.ofReal (K * (r ^ 2 / (2 * d))) ∧
      ∫ ω, dynkinProcess ψ x (pathExitTime U (startAt x ω)).toNNReal ω ^ 2 ∂euclideanWienerLaw d ≤
        2 * (K * (r ^ 2 / (2 * d))) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hUb : Bornology.IsBounded U := Metric.isBounded_ball.subset hsub
  have hτ := isStoppingTime_pathExitTime hU x
  have h1 := lintegral_pathExitTime_ne_top hd hUb x
  have hτi := integrable_toReal_stopping hτ h1
  have hmean : ∫ ω, (pathExitTime U (startAt x ω)).toReal ∂euclideanWienerLaw d ≤ r ^ 2 / (2 * d) := by
    rw [integral_toReal hτ.measurable'.aemeasurable (ae_lt_top hτ.measurable' h1)]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity)
      (lintegral_pathExitTime_le_of_subset_ball hd hsub x)
  have hG : ∫ ω, gradSqIntegral ψ x (pathExitTime U (startAt x ω)).toNNReal ω ∂euclideanWienerLaw d ≤
      K * (r ^ 2 / (2 * d)) := by
    have hle : ∫ ω, gradSqIntegral ψ x (pathExitTime U (startAt x ω)).toNNReal ω ∂euclideanWienerLaw d ≤
        ∫ ω, K * (pathExitTime U (startAt x ω)).toReal ∂euclideanWienerLaw d := by
      refine integral_mono_ae (integrable_gradSqIntegral_stopping hψ hc x hτ h1) (hτi.const_mul K) ?_
      filter_upwards [ae_forall_le_exit_mem_closure hU hx] with ω hω
      refine (le_abs_self _).trans (abs_timeIntegral_le (C := K) fun u hu => ?_)
      rw [gradSqProcess, abs_of_nonneg (by positivity)]
      exact hK _ (hω u ((ENNReal.coe_le_coe.mpr hu).trans ENNReal.coe_toNNReal_le_self))
    rw [integral_const_mul] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left hmean hK0)
  refine ⟨(lintegral_iSup_iSupSq_le hψ hc x hτ h1).trans ?_, ?_⟩
  · gcongr
  · rw [integral_sq_dynkinProcess_stopping hψ hc x hτ h1]
    linarith

end ExitD

end ParameterizedWalk
