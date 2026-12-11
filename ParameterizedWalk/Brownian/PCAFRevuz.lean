import ParameterizedWalk.Brownian.PCAFConstruction

/-!
# The Revuz identity of the PCAF

Blueprint W5, Proposition 9.9.B, (9.5) with `f ≡ 1`; frozen field `IsRevuzPCAF.revuz`. For **every** open `W ⊆ D`
(no regularity of `∂W`; the proof takes `k → ∞` on an exhaustion `W_n ⋐ W` first), `x ∈ W`, and every Green function `G` of `W`:
`E_x[A_{τ_W}] = ∫_W G(x,y) μ(dy)`.

* `tendsto_lintegral_measureDensity_mul`: `μ^ε dy → μ` weakly;
* `exists_norm_measureGradient_le`: `‖∇w^ε‖_∞ ≤ C`, uniformly in `ε`;
* `lintegral_measureDensity_occupationMeasure_ball_le`: `E_x ∫_0^{τ} μ^ε(B_s) ds ≤ C r` on `τ = τ_{B_r(x)}`;
* `lintegral_measurePCAF_exit_ge`, `lintegral_measurePCAF_exit_le`: the two inequalities;
* `isRevuzPCAF_measurePCAF`: **`measurePCAF μ D` is a strict PCAF on `D` with Revuz measure `μ`**.
-/

open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace Laplacian Metric
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

section Weak

variable {μ : Measure (Euc d)} [IsFiniteMeasure μ]

/-- **Weak convergence of the mollified densities**: `∫ φ μ^ε dy → ∫ φ dμ` as `ε → 0⁺`, for `φ` continuous with compact
support. -/
theorem tendsto_integral_measureDensity_mul (hd : 1 ≤ d) {φ : Euc d → ℝ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) :
    Tendsto (fun ε => ∫ y, φ y * measureDensity μ ε y) (𝓝[>] 0) (𝓝 (∫ z, φ z ∂μ)) := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ y, |φ y| ≤ M := by
    obtain ⟨M, hM⟩ := hφ.bounded_above_of_compact_support hc
    exact ⟨M, fun y => by simpa using hM y⟩
  have hφi : Integrable φ := hφ.integrable_of_hasCompactSupport hc
  have h2 : Tendsto (fun ε => ∫ z, (∫ y, regularizedLaplacian d ε (y - z) * φ y) ∂μ) (𝓝[>] 0)
      (𝓝 (∫ z, φ z ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_
      (integrable_const M) (Eventually.of_forall fun u =>
        tendsto_integral_regularizedLaplacian_mul hd hφ hM u)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hcont : Continuous (Function.uncurry fun (u y : Euc d) => regularizedLaplacian d ε (y - u) * φ y) :=
        ((continuous_regularizedLaplacian (ne_of_gt hε)).comp (continuous_snd.sub continuous_fst)).mul
          (hφ.comp continuous_snd)
      exact hcont.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs]
        exact abs_integral_regularizedLaplacian_mul_le hd (ne_of_gt hε) hM u
  have h1 : ∀ ε : ℝ, ε ≠ 0 → ∫ y, φ y * measureDensity μ ε y =
      ∫ z, (∫ y, regularizedLaplacian d ε (y - z) * φ y) ∂μ := by
    intro ε hε
    have hint : Integrable (Function.uncurry fun (y z : Euc d) => φ y * regularizedLaplacian d ε (y - z))
        (volume.prod μ) := by
      have hcont : Continuous (Function.uncurry fun (y z : Euc d) => φ y * regularizedLaplacian d ε (y - z)) :=
        (hφ.comp continuous_fst).mul
          ((continuous_regularizedLaplacian hε).comp (continuous_fst.sub continuous_snd))
      refine Integrable.mono' ((hφi.norm.mul_const (regularizedLaplacian d ε 0)).comp_fst μ)
        hcont.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
      simp only [Function.uncurry, norm_mul, Real.norm_eq_abs,
        abs_of_nonneg (regularizedLaplacian_nonneg hd hε _)]
      exact mul_le_mul_of_nonneg_left (regularizedLaplacian_le hd hε _) (abs_nonneg _)
    simp only [measureDensity, ← integral_const_mul]
    rw [integral_integral_swap hint]
    simp only [mul_comm]
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [h1 ε (ne_of_gt hε)]

/-- The `ℝ≥0∞` form of `tendsto_integral_measureDensity_mul`, for `φ ≥ 0`. -/
theorem tendsto_lintegral_measureDensity_mul (hd : 1 ≤ d) {φ : Euc d → ℝ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (hnn : ∀ y, 0 ≤ φ y) :
    Tendsto (fun ε => ∫⁻ y, ENNReal.ofReal (φ y) * ENNReal.ofReal (measureDensity μ ε y)) (𝓝[>] 0)
      (𝓝 (∫⁻ z, ENNReal.ofReal (φ z) ∂μ)) := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ y, |φ y| ≤ M := by
    obtain ⟨M, hM⟩ := hφ.bounded_above_of_compact_support hc
    exact ⟨M, fun y => by simpa using hM y⟩
  have hφμ : Integrable φ μ := by
    refine Integrable.of_bound (C := M) hφ.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    simpa using hM y
  have h3 : ∀ ε : ℝ, ε ≠ 0 → ∫⁻ y, ENNReal.ofReal (φ y) * ENNReal.ofReal (measureDensity μ ε y) =
      ENNReal.ofReal (∫ y, φ y * measureDensity μ ε y) := by
    intro ε hε
    have hi : Integrable fun y => φ y * measureDensity μ ε y :=
      (hφ.mul (continuous_measureDensity hd hε)).integrable_of_hasCompactSupport hc.mul_right
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun y =>
      mul_nonneg (hnn y) (measureDensity_nonneg hd hε y))]
    exact lintegral_congr fun y => (ENNReal.ofReal_mul (hnn y)).symm
  rw [← ofReal_integral_eq_lintegral_ofReal hφμ (Eventually.of_forall hnn)]
  refine (ENNReal.tendsto_ofReal (tendsto_integral_measureDensity_mul hd hφ hc)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [h3 ε (ne_of_gt hε)]

/-- The scales `2^{-k}` tend to `0⁺`. -/
lemma tendsto_dyadicScale : Tendsto dyadicScale atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
    Eventually.of_forall fun k => dyadicScale_pos k⟩

end Weak

section Bounds

variable {μ : Measure (Euc d)} [IsFiniteMeasure μ] {ρ A δ : ℝ}

/-- `‖∇w^ε‖_∞ ≤ C`, uniformly in `ε` (Paper Proposition 9.7(a)). -/
theorem exists_norm_measureGradient_le (hd : 2 ≤ d) (hA : 0 ≤ A) (hδ1 : δ < 1)
    (h : GlobalDecay μ A ((d : ℝ) - δ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, ε ≠ 0 → ∀ x, ‖measureGradient μ ε x‖ ≤ C := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hσ := unitSphereArea_pos hd1
  set s : ℝ := (d : ℝ) - δ with hs
  have hs0 : 0 < s := by simp only [hs]; linarith
  have hexp1 : s - ((d : ℝ) - 1) = 1 - δ := by simp only [hs]; ring
  set K₁ : ℝ := 2 ^ (((d : ℝ) - 1) + s) * A / (1 - (1 / 2 : ℝ) ^ (1 - δ)) with hK₁
  have hq1 : (1 / 2 : ℝ) ^ (1 - δ) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have hK₁0 : 0 ≤ K₁ := div_nonneg (by positivity) (by linarith)
  refine ⟨(K₁ + μ.real univ) / unitSphereArea d, by positivity, fun ε hε x => ?_⟩
  set k : Euc d → ℝ≥0∞ := fun z => ENNReal.ofReal ‖regularizedGradient d ε (x - z)‖ with hk
  have hkm : Measurable k := ((continuous_regularizedGradient hε).comp
    (continuous_const.sub continuous_id)).norm.measurable.ennreal_ofReal
  have hrpow : Measurable fun z : Euc d => ENNReal.ofReal (‖x - z‖ ^ (-((d : ℝ) - 1))) :=
    ((continuous_const.sub continuous_id).norm.measurable.pow_const _).ennreal_ofReal
  have hptw : ∀ z, z ≠ x → k z ≤ ENNReal.ofReal (1 / unitSphereArea d) *
      ENNReal.ofReal (‖x - z‖ ^ (-((d : ℝ) - 1))) := by
    intro z hz
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hv : x - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
    have h1 := norm_regularizedGradient_le hd1 ε (x - z)
    rw [norm_fundamentalGradient_rpow hd1 hv] at h1
    calc _ ≤ _ := h1
      _ = _ := by ring
  have hinner : ∫⁻ z in ball x 1, k z ∂μ ≤ ENNReal.ofReal (1 / unitSphereArea d * K₁) := by
    have hne : ∀ᵐ z ∂μ.restrict (ball x 1), z ≠ x :=
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (h.measure_singleton hs0 x))
    calc ∫⁻ z in ball x 1, k z ∂μ
        ≤ ∫⁻ z in ball x 1, ENNReal.ofReal (1 / unitSphereArea d) *
            ENNReal.ofReal (‖x - z‖ ^ (-((d : ℝ) - 1))) ∂μ :=
          lintegral_mono_ae (by filter_upwards [hne] with z hz using hptw z hz)
      _ = ENNReal.ofReal (1 / unitSphereArea d) *
            ∫⁻ z in ball x 1, ENNReal.ofReal (‖x - z‖ ^ (-((d : ℝ) - 1))) ∂μ :=
          lintegral_const_mul _ hrpow
      _ ≤ ENNReal.ofReal (1 / unitSphereArea d) *
            ENNReal.ofReal (2 ^ (((d : ℝ) - 1) + s) * A * 1 ^ (s - ((d : ℝ) - 1)) /
              (1 - (1 / 2 : ℝ) ^ (s - ((d : ℝ) - 1)))) :=
          mul_le_mul_right (h.lintegral_ball_rpow_le hA hs0 (by linarith) (by rw [hs]; linarith) one_pos x) _
      _ = ENNReal.ofReal (1 / unitSphereArea d * K₁) := by
          rw [← ENNReal.ofReal_mul (by positivity), hexp1, Real.one_rpow, mul_one]
  have houter : ∫⁻ z in (ball x 1)ᶜ, k z ∂μ ≤ ENNReal.ofReal (1 / unitSphereArea d * μ.real univ) := by
    calc ∫⁻ z in (ball x 1)ᶜ, k z ∂μ
        ≤ ∫⁻ z in (ball x 1)ᶜ, ENNReal.ofReal (1 / unitSphereArea d) ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_ball.compl] with z hz
          have hz1 : 1 ≤ ‖x - z‖ := by
            have := hz
            rwa [mem_compl_iff, mem_ball, not_lt, dist_comm, dist_eq_norm] at this
          have hne : z ≠ x := by
            rintro rfl
            simp at hz1
            linarith
          refine (hptw z hne).trans ?_
          have : ‖x - z‖ ^ (-((d : ℝ) - 1)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hz1 (by linarith)
          calc _ ≤ ENNReal.ofReal (1 / unitSphereArea d) * ENNReal.ofReal 1 :=
                mul_le_mul_right (ENNReal.ofReal_le_ofReal this) _
            _ = _ := by simp
      _ = ENNReal.ofReal (1 / unitSphereArea d) * μ.restrict (ball x 1)ᶜ univ := lintegral_const _
      _ ≤ ENNReal.ofReal (1 / unitSphereArea d) * μ univ :=
          mul_le_mul_right (Measure.restrict_apply_le _ _) _
      _ = ENNReal.ofReal (1 / unitSphereArea d * μ.real univ) := by
          rw [ENNReal.ofReal_mul (by positivity), Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ univ)]
  rw [measureGradient]
  refine (norm_integral_le_lintegral_norm _).trans ?_
  have htotal : ∫⁻ z, k z ∂μ ≤ ENNReal.ofReal ((K₁ + μ.real univ) / unitSphereArea d) := by
    rw [← lintegral_add_compl k measurableSet_ball (μ := μ)]
    refine (add_le_add hinner houter).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) htotal

/-- `E_x ∫_0^{τ} μ^ε(B_s) ds ≤ C r` for `τ` the exit time of `B_r(x)`: starting at the centre, Dynkin's formula
and the uniform gradient bound. -/
theorem lintegral_measureDensity_occupationMeasure_ball_le (hd : 2 ≤ d) (hρ : μ (closedBall 0 ρ)ᶜ = 0) {ε C r : ℝ}
    (hε : ε ≠ 0) (hr : 0 < r) (hC : ∀ y, ‖measureGradient μ ε y‖ ≤ C) (x : Euc d) :
    ∫⁻ y, ENNReal.ofReal (measureDensity μ ε y) ∂occupationMeasure (ball x r) x ≤ ENNReal.ofReal (C * r) := by
  have hd1 : 1 ≤ d := by omega
  have := nontrivial_euc hd1
  have hxB : x ∈ ball x r := mem_ball_self hr
  have hc : Continuous (measureDensity μ ε) := continuous_measureDensity hd1 hε
  rw [lintegral_occupationMeasure isOpen_ball x hc.measurable.ennreal_ofReal,
    brownianLIntegral_occupationIntegral_ofReal hd1 isOpen_ball isBounded_ball hc
      (measureDensity_nonneg hd1 hε) (measureDensity_le hd1 hε) x]
  refine ENNReal.ofReal_le_ofReal ?_
  have hw := contDiff_measurePotential hd hε hρ
  have hmain := dynkin_formula_exit_top hd1 (isOpen_ball (x := x) (ε := r)) isBounded_ball isOpen_univ
    (subset_univ _) hw.contDiffOn hxB
  simp only [laplacian_measurePotential hd hε hρ] at hmain
  have hneg : ∀ ω : BrownianPath d,
      timeIntegral (fun u => -measureDensity μ ε (startAt x ω u)) (pathExitTime (ball x r) (startAt x ω)).toNNReal =
        -timeIntegral (fun u => measureDensity μ ε (startAt x ω u))
          (pathExitTime (ball x r) (startAt x ω)).toNNReal := by
    intro ω
    simp only [timeIntegral, intervalIntegral.integral_neg]
  simp only [hneg, integral_neg] at hmain
  have hgrad : ∀ y, ‖gradient (measurePotential μ ε) y‖ ≤ C := fun y => by
    rw [gradient_measurePotential hd hε hρ]
    exact hC y
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC x)
  have hbound : ∀ᵐ ω ∂euclideanWienerLaw d,
      measurePotential μ ε x - C * r ≤
        measurePotential μ ε (startAt x ω (pathExitTime (ball x r) (startAt x ω)).toNNReal) := by
    filter_upwards [ae_startAt_exit_mem_frontier hd1 (isOpen_ball (x := x) (ε := r)) isBounded_ball hxB] with ω hω
    rw [frontier_ball x hr.ne', mem_sphere, dist_eq_norm] at hω
    have := abs_sub_le_of_norm_gradient_le (hw.differentiable two_ne_zero) hgrad x
      (startAt x ω (pathExitTime (ball x r) (startAt x ω)).toNNReal)
    rw [norm_sub_rev, hω] at this
    linarith [abs_le.mp this]
  have hint : Integrable (fun ω => measurePotential μ ε
      (startAt x ω (pathExitTime (ball x r) (startAt x ω)).toNNReal)) (euclideanWienerLaw d) := by
    have hbdd : ∃ C', ∀ y ∈ closedBall x r, ‖measurePotential μ ε y‖ ≤ C' :=
      (isCompact_closedBall x r).exists_bound_of_continuousOn hw.continuous.continuousOn
    obtain ⟨C', hC'⟩ := hbdd
    refine Integrable.of_bound (C := C')
      (hw.continuous.measurable.comp (measurable_exit_position isOpen_ball x)).aestronglyMeasurable ?_
    filter_upwards [ae_startAt_exit_mem_frontier hd1 (isOpen_ball (x := x) (ε := r)) isBounded_ball hxB] with ω hω
    rw [frontier_ball x hr.ne'] at hω
    exact hC' _ (sphere_subset_closedBall hω)
  have hge : measurePotential μ ε x - C * r ≤ ∫ ω, measurePotential μ ε
      (startAt x ω (pathExitTime (ball x r) (startAt x ω)).toNNReal) ∂euclideanWienerLaw d := by
    have := integral_mono_ae (integrable_const (measurePotential μ ε x - C * r)) hint hbound
    simpa using this
  linarith

end Bounds

/-! ### Cutoffs for the Green function -/

section GreenCutoff

variable {W : Set (Euc d)} {x : Euc d}

/-- The product of `G_W(x, ·)` with a cutoff supported away from the pole and from `∂W`. -/
lemma domainGreen_mul_cutoff (hd : 2 ≤ d) (hW : IsOpen W) (hb : Bornology.IsBounded W) (hx : x ∈ W)
    {χ : Euc d → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ) (hsub : tsupport χ ⊆ W \ {x})
    (hχ0 : ∀ y, 0 ≤ χ y) (hχ1 : ∀ y, χ y ≤ 1) :
    Continuous (fun y => domainGreen W x y * χ y) ∧ HasCompactSupport (fun y => domainGreen W x y * χ y) ∧
      (∀ y, 0 ≤ domainGreen W x y * χ y) ∧
      ∀ y, ENNReal.ofReal (domainGreen W x y * χ y) ≤ W.indicator (fun y => ENNReal.ofReal (domainGreen W x y)) y := by
  have hO : IsOpen (W \ {x}) := hW.sdiff isClosed_singleton
  have hzero : ∀ y, y ∉ W \ {x} → χ y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h => hy (hsub h)
  have hnn : ∀ y ∈ W \ {x}, 0 ≤ domainGreen W x y := fun y hy =>
    domainGreen_nonneg hd hW hb hx hy.1 hy.2
  refine ⟨?_, hχc.mul_left, ?_, ?_⟩
  · refine ContinuousOn.continuous_of_tsupport_subset (s := W \ {x}) ?_ hO ?_
    · exact (continuousOn_domainGreen hd hW hb hx).mul hχ.continuousOn
    · exact (tsupport_mul_subset_right (f := domainGreen (d := d) W x)).trans hsub
  · intro y
    by_cases hy : y ∈ W \ {x}
    · exact mul_nonneg (hnn y hy) (hχ0 y)
    · simp [hzero y hy]
  · intro y
    by_cases hy : y ∈ W \ {x}
    · rw [indicator_of_mem hy.1]
      refine ENNReal.ofReal_le_ofReal ?_
      exact mul_le_of_le_one_right (hnn y hy) (hχ1 y)
    · simp [hzero y hy]

/-- The bump `η = 1` on `B_r(x)`, `η = 0` off `B_{2r}(x)`. -/
noncomputable def ballBump (x : Euc d) (r : ℝ) (y : Euc d) : ℝ := max 0 (min 1 (2 - ‖y - x‖ / r))

lemma continuous_ballBump (x : Euc d) (r : ℝ) : Continuous (ballBump x r) := by
  unfold ballBump
  fun_prop

lemma ballBump_nonneg (x : Euc d) (r : ℝ) (y : Euc d) : 0 ≤ ballBump x r y := le_max_left _ _

lemma ballBump_eq_one {r : ℝ} (hr : 0 < r) {y : Euc d} (hy : y ∈ ball x r) : ballBump x r y = 1 := by
  rw [mem_ball, dist_eq_norm] at hy
  have : ‖y - x‖ / r < 1 := (div_lt_one hr).2 hy
  unfold ballBump
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

lemma ballBump_eq_zero {r : ℝ} (hr : 0 < r) {y : Euc d} (hy : y ∉ ball x (2 * r)) : ballBump x r y = 0 := by
  rw [mem_ball, dist_eq_norm, not_lt] at hy
  have : 2 ≤ ‖y - x‖ / r := (le_div_iff₀ hr).2 hy
  unfold ballBump
  rw [max_eq_left]
  exact (min_le_right _ _).trans (by linarith)

lemma ballBump_le_one (r : ℝ) (y : Euc d) : ballBump x r y ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

lemma hasCompactSupport_ballBump {r : ℝ} (hr : 0 < r) : HasCompactSupport (ballBump x r) :=
  HasCompactSupport.intro (isCompact_closedBall x (2 * r)) fun _ hy =>
    ballBump_eq_zero hr fun h => hy (ball_subset_closedBall h)

/-- The cutoff `ζ = 0` on `B_{r/2}(x)`, `ζ = 1` off `B_r(x)`. -/
noncomputable def poleCutoff (x : Euc d) (r : ℝ) (y : Euc d) : ℝ := min 1 (max 0 (2 * ‖y - x‖ / r - 1))

lemma continuous_poleCutoff (x : Euc d) (r : ℝ) : Continuous (poleCutoff x r) := by
  unfold poleCutoff
  fun_prop

lemma poleCutoff_nonneg (x : Euc d) (r : ℝ) (y : Euc d) : 0 ≤ poleCutoff x r y :=
  le_min zero_le_one (le_max_left _ _)

lemma poleCutoff_le_one (x : Euc d) (r : ℝ) (y : Euc d) : poleCutoff x r y ≤ 1 := min_le_left _ _

lemma poleCutoff_eq_one {r : ℝ} (hr : 0 < r) {y : Euc d} (hy : y ∉ ball x r) : poleCutoff x r y = 1 := by
  rw [mem_ball, dist_eq_norm, not_lt] at hy
  have : 1 ≤ ‖y - x‖ / r := (one_le_div hr).2 hy
  have h2 : 2 * ‖y - x‖ / r = 2 * (‖y - x‖ / r) := by ring
  unfold poleCutoff
  rw [h2, max_eq_right (by linarith), min_eq_left (by linarith)]

lemma tsupport_poleCutoff_subset {r : ℝ} (hr : 0 < r) :
    tsupport (poleCutoff x r) ⊆ {y : Euc d | r / 2 ≤ ‖y - x‖} := by
  refine closure_minimal ?_ (isClosed_le continuous_const (by fun_prop))
  intro y hy
  by_contra hlt
  simp only [mem_ofPred_eq, not_le] at hlt
  refine hy ?_
  have : 2 * ‖y - x‖ / r ≤ 1 := by
    rw [div_le_one hr]
    linarith
  unfold poleCutoff
  rw [max_eq_left (by linarith), min_eq_right zero_le_one]

end GreenCutoff

/-! ### The exhaustion of an open set -/

section Exhaustion

variable {W : Set (Euc d)}

/-- The open sets `W_n = {y : dist(y, Wᶜ) > 2/(n+1)}`, increasing to `W`. -/
def innerExhaustion (W : Set (Euc d)) (n : ℕ) : Set (Euc d) :=
  {y | 2 / ((n : ℝ) + 1) < infDist y Wᶜ}

lemma isOpen_innerExhaustion (W : Set (Euc d)) (n : ℕ) : IsOpen (innerExhaustion W n) :=
  isOpen_lt continuous_const (continuous_infDist_pt _)

lemma innerExhaustion_subset (W : Set (Euc d)) (n : ℕ) : innerExhaustion W n ⊆ W := by
  intro y hy
  by_contra hyW
  have h0 : infDist y Wᶜ = 0 := infDist_zero_of_mem (mem_compl hyW)
  simp only [innerExhaustion, mem_ofPred_eq, h0] at hy
  have : (0 : ℝ) < 2 / ((n : ℝ) + 1) := by positivity
  linarith

lemma monotone_innerExhaustion (W : Set (Euc d)) : Monotone (innerExhaustion W) := by
  intro m n hmn y hy
  simp only [innerExhaustion, mem_ofPred_eq] at hy ⊢
  refine lt_of_le_of_lt ?_ hy
  have h1 : (m : ℝ) ≤ n := by exact_mod_cast hmn
  gcongr

lemma exists_mem_innerExhaustion (hW : IsOpen W) (hne : (Wᶜ).Nonempty) {y : Euc d} (hy : y ∈ W) :
    ∃ n, y ∈ innerExhaustion W n := by
  have hpos := infDist_compl_pos hW hne hy
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / infDist y Wᶜ)
  refine ⟨n, ?_⟩
  simp only [innerExhaustion, mem_ofPred_eq]
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ hpos] at hn
  nlinarith

lemma exhaustionCutoff_eq_one_of_mem_innerExhaustion {n : ℕ} {y : Euc d} (hy : y ∈ innerExhaustion W n) :
    exhaustionCutoff W (n + 1) y = 1 := by
  refine exhaustionCutoff_eq_one_of_le ?_
  simp only [innerExhaustion, mem_ofPred_eq] at hy
  rw [div_lt_iff₀ (by positivity)] at hy
  push_cast
  linarith

/-- The exit times of the exhaustion increase to the exit time, for every path. -/
theorem exists_le_pathExitTime_innerExhaustion (hW : IsOpen W) (hne : (Wᶜ).Nonempty) (f : BrownianPath d)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < pathExitTime W f) :
    ∃ m, ∀ n ≥ m, (t : ℝ≥0∞) ≤ pathExitTime (innerExhaustion W n) f := by
  have hK : IsCompact (f '' Icc 0 t) := isCompact_Icc.image f.continuous
  have hsub : f '' Icc 0 t ⊆ ⋃ n, innerExhaustion W n := by
    rintro _ ⟨s, hs, rfl⟩
    have hs' : (s : ℝ≥0∞) < pathExitTime W f := (ENNReal.coe_le_coe.mpr hs.2).trans_lt ht
    obtain ⟨n, hn⟩ := exists_mem_innerExhaustion hW hne (mem_of_lt_pathExitTime hs')
    exact mem_iUnion.2 ⟨n, hn⟩
  obtain ⟨m, hm⟩ := hK.elim_directed_cover _ (isOpen_innerExhaustion W) hsub
    (monotone_innerExhaustion W).directed_le
  refine ⟨m, fun n hn => ?_⟩
  rw [le_pathExitTime_iff]
  intro r hr
  exact monotone_innerExhaustion W hn (hm ⟨r, ⟨zero_le, hr.le⟩, rfl⟩)

theorem tendsto_toNNReal_pathExitTime_innerExhaustion (hW : IsOpen W) (hne : (Wᶜ).Nonempty) {f : BrownianPath d}
    (hf : pathExitTime W f ≠ ⊤) :
    Tendsto (fun n => (pathExitTime (innerExhaustion W n) f).toNNReal) atTop (𝓝 (pathExitTime W f).toNNReal) := by
  have hle : ∀ n, pathExitTime (innerExhaustion W n) f ≤ pathExitTime W f := fun n =>
    pathExitTime_le_of_subset (innerExhaustion_subset W n) f
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have hcoe : (a : ℝ≥0∞) < pathExitTime W f := by
      rwa [← ENNReal.coe_toNNReal hf, ENNReal.coe_lt_coe]
    obtain ⟨b, hab, hb⟩ := exists_between hcoe
    have hb' : b ≠ ⊤ := hb.ne_top
    lift b to ℝ≥0 using hb'
    obtain ⟨m, hm⟩ := exists_le_pathExitTime_innerExhaustion hW hne f hb
    filter_upwards [eventually_ge_atTop m] with n hn
    have h1 : (a : ℝ≥0∞) < pathExitTime (innerExhaustion W n) f := hab.trans_le (hm n hn)
    have h2 := ne_top_of_le_ne_top hf (hle n)
    rwa [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal h2]
  · refine Eventually.of_forall fun n => lt_of_le_of_lt ?_ ha
    exact ENNReal.toNNReal_mono hf (hle n)

end Exhaustion

/-! ### The Revuz identity -/

section Revuz

variable {μ : Measure (Euc d)} [IsFiniteMeasure μ] {ρ R A δ : ℝ} {D W : Set (Euc d)} {x : Euc d}

/-- `E_x[A^ε_{τ_{W'}}] = ∫ μ^ε dm`, for `W' ⊆ D` open and bounded: `A^ε` has not stopped before `τ_{W'}`. -/
theorem lintegral_pcafApprox_exit (hd : 1 ≤ d) {ε : ℝ} (hε : ε ≠ 0) {W' : Set (Euc d)} (hW' : IsOpen W')
    (hb : Bornology.IsBounded W') (hsub : W' ⊆ D) (x : Euc d) :
    ∫⁻ ω, ENNReal.ofReal (pcafApprox μ ε D (startAt x ω) (pathExitTime W' (startAt x ω)).toNNReal)
        ∂euclideanWienerLaw d =
      ∫⁻ y, ENNReal.ofReal (measureDensity μ ε y) ∂occupationMeasure W' x := by
  have hc : Continuous (measureDensity μ ε) := continuous_measureDensity hd hε
  rw [lintegral_occupationMeasure hW' x hc.measurable.ennreal_ofReal, brownianLIntegral]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_pathExitTime_ne_top hd hb x] with ω hω
  rw [occupationIntegral_ofReal hc (measureDensity_nonneg hd hε) hω, pcafApprox]
  congr 2
  rw [← ENNReal.coe_inj, coe_stopTimeAt, ENNReal.coe_toNNReal hω]
  exact min_eq_right (pathExitTime_le_of_subset hsub _)

/-- `∫ h dm_W = ∫_W G_W(x,y) h(y) dy`. -/
lemma lintegral_occupationMeasure_eq (hd : 2 ≤ d) (hW : IsOpen W) (hb : Bornology.IsBounded W) (hx : x ∈ W)
    {h : Euc d → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ y, h y ∂occupationMeasure W x = ∫⁻ y in W, ENNReal.ofReal (domainGreen W x y) * h y := by
  rw [occupationMeasure_eq_withDensity hd hW hb hx,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_domainGreen hW x).ennreal_ofReal hh]
  rfl

/-- **The Revuz identity, lower bound**: `∫_W G_W(x,y) μ(dy) ≤ E_x[A_{τ_W}]`. -/
theorem lintegral_measurePCAF_exit_ge (hd : 2 ≤ d) (hρ : μ (closedBall 0 ρ)ᶜ = 0) (hA : 0 ≤ A) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (h : GlobalDecay μ A ((d : ℝ) - δ)) (hD : IsOpen D) (hsub : D ⊆ ball 0 R) (hW : IsOpen W)
    (hWD : W ⊆ D) (hx : x ∈ W) :
    ∫⁻ y in W, ENNReal.ofReal (domainGreen W x y) ∂μ ≤
      ∫⁻ ω, (measurePCAF μ D (startAt x ω) (pathExitTime W (startAt x ω)).toNNReal : ℝ≥0∞) ∂euclideanWienerLaw d := by
  have hd1 : 1 ≤ d := by omega
  have := nontrivial_euc hd1
  have hb : Bornology.IsBounded W := isBounded_ball.subset (hWD.trans hsub)
  have hs0 : 0 < (d : ℝ) - δ := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    linarith
  obtain ⟨b, hb0, hclose⟩ := exists_lintegral_measurePCAF_close hd hρ hA hδ0 hδ1 h hD hsub
  set E := ∫⁻ ω, (measurePCAF μ D (startAt x ω) (pathExitTime W (startAt x ω)).toNNReal : ℝ≥0∞)
    ∂euclideanWienerLaw d with hE
  set O : Set (Euc d) := W \ {x} with hO
  have hOo : IsOpen O := hW.sdiff isClosed_singleton
  have hOb : Bornology.IsBounded O := hb.subset sdiff_subset
  have hne : (Oᶜ).Nonempty := ⟨x, fun h => h.2 rfl⟩
  have hkey : ∀ n : ℕ, 0 < n → ∫⁻ y, ENNReal.ofReal (exhaustionCutoff O n y) *
      ENNReal.ofReal (domainGreen W x y) ∂μ ≤ E := by
    intro n hn
    obtain ⟨hc, hcs, hnn, hle⟩ := domainGreen_mul_cutoff hd hW hb hx (continuous_exhaustionCutoff O n)
      (hasCompactSupport_exhaustionCutoff hOb hn) (tsupport_exhaustionCutoff_subset_self hn)
      (exhaustionCutoff_nonneg O n) (exhaustionCutoff_le_one O n)
    have hprod : ∀ y, ENNReal.ofReal (exhaustionCutoff O n y) * ENNReal.ofReal (domainGreen W x y) =
        ENNReal.ofReal (domainGreen W x y * exhaustionCutoff O n y) := by
      intro y
      by_cases hy : y ∈ O
      · rw [mul_comm, ENNReal.ofReal_mul (domainGreen_nonneg hd hW hb hx hy.1 hy.2)]
      · simp [exhaustionCutoff_eq_zero_of_notMem n hy]
    simp only [hprod]
    have hlim := (tendsto_lintegral_measureDensity_mul (μ := μ) hd1 hc hcs hnn).comp tendsto_dyadicScale
    refine le_of_tendsto_of_tendsto' hlim (?_ : Tendsto (fun k => E + b k) atTop (𝓝 E)) fun k => ?_
    · simpa using tendsto_const_nhds.add hb0
    · simp only [Function.comp]
      have hcd := continuous_measureDensity (μ := μ) hd1 (dyadicScale_ne_zero k)
      calc ∫⁻ y, ENNReal.ofReal (domainGreen W x y * exhaustionCutoff O n y) *
            ENNReal.ofReal (measureDensity μ (dyadicScale k) y)
          ≤ ∫⁻ y, W.indicator (fun y => ENNReal.ofReal (domainGreen W x y)) y *
            ENNReal.ofReal (measureDensity μ (dyadicScale k) y) :=
            lintegral_mono fun y => mul_le_mul_left (hle y) _
        _ = ∫⁻ y in W, ENNReal.ofReal (domainGreen W x y) *
            ENNReal.ofReal (measureDensity μ (dyadicScale k) y) := by
            rw [← lintegral_indicator hW.measurableSet]
            refine lintegral_congr fun y => ?_
            by_cases hy : y ∈ W <;> simp [hy]
        _ = ∫⁻ y, ENNReal.ofReal (measureDensity μ (dyadicScale k) y) ∂occupationMeasure W x :=
            (lintegral_occupationMeasure_eq hd hW hb hx hcd.measurable.ennreal_ofReal).symm
        _ = ∫⁻ ω, ENNReal.ofReal (pcafApprox μ (dyadicScale k) D (startAt x ω)
              (pathExitTime W (startAt x ω)).toNNReal) ∂euclideanWienerLaw d :=
            (lintegral_pcafApprox_exit hd1 (dyadicScale_ne_zero k) hW hb hWD x).symm
        _ ≤ E + b k := (hclose x (hWD hx) (fun ω => (pathExitTime W (startAt x ω)).toNNReal) k).1
  have hlimO := tendsto_lintegral_exhaustionCutoff hOo hne μ (h := fun y => ENNReal.ofReal (domainGreen W x y))
    (measurable_domainGreen hW x).ennreal_ofReal
  have hOW : ∫⁻ y in W, ENNReal.ofReal (domainGreen W x y) ∂μ =
      ∫⁻ y in O, ENNReal.ofReal (domainGreen W x y) ∂μ :=
    setLIntegral_congr (sdiff_null_ae_eq_self (h.measure_singleton hs0 x)).symm
  rw [hOW]
  refine le_of_tendsto hlimO ?_
  filter_upwards [eventually_gt_atTop 0] with n hn using hkey n hn

/-- The Green function at the centre of a ball: `G_{B_R(x)}(x,y) = Γ(x - y) - F(R²)`. -/
lemma ballGreen_center (hR : R ≠ 0) (x y : Euc d) :
    ballGreen d x R x y = fundamentalSolution d (x - y) - newtonProfile d (R ^ 2) := by
  rw [ballGreen, ballGreenCorrector, ballReflectionSq_symm, ballReflectionSq_center x hR]

/-- The density-level bound behind the upper bound of the Revuz identity: the mass of `μ^ε` for the occupation measure of
`W_n` is controlled by a continuous function with compact support in `W ∖ {x}`, plus the mass near the pole. -/
theorem lintegral_density_exhaustion_le (hd : 2 ≤ d) (hρ : μ (closedBall 0 ρ)ᶜ = 0) {C : ℝ} {ε : ℝ} (hε : ε ≠ 0)
    (hC : ∀ y, ‖measureGradient μ ε y‖ ≤ C) (hW : IsOpen W) (hb : Bornology.IsBounded W) (hx : x ∈ W)
    {n : ℕ} {r₁ r₂ R₀ : ℝ} (hr₂ : 0 < r₂) (hr₂₁ : r₂ ≤ r₁) (hr₁₀ : r₁ ≤ R₀) (hWB : W ⊆ ball x R₀) :
    ∫⁻ y, ENNReal.ofReal (measureDensity μ ε y) ∂occupationMeasure (innerExhaustion W n) x ≤
      (∫⁻ y, ENNReal.ofReal (domainGreen W x y * (exhaustionCutoff W (n + 1) y * poleCutoff x r₂ y)) *
          ENNReal.ofReal (measureDensity μ ε y)) +
        ENNReal.ofReal (C * r₁) +
        ENNReal.ofReal (newtonProfile d (r₁ ^ 2) - newtonProfile d (R₀ ^ 2)) *
          ∫⁻ y, ENNReal.ofReal (ballBump x r₂ y) * ENNReal.ofReal (measureDensity μ ε y) := by
  have hd1 : 1 ≤ d := by omega
  have := nontrivial_euc hd1
  have hr₁ : 0 < r₁ := hr₂.trans_le hr₂₁
  have hR₀ : 0 < R₀ := hr₁.trans_le hr₁₀
  have hc : Continuous (measureDensity μ ε) := continuous_measureDensity hd1 hε
  set h : Euc d → ℝ≥0∞ := fun y => ENNReal.ofReal (measureDensity μ ε y) with hh
  have hhm : Measurable h := hc.measurable.ennreal_ofReal
  set Wn := innerExhaustion W n with hWn
  have hWno : IsOpen Wn := isOpen_innerExhaustion W n
  have hWns : Wn ⊆ W := innerExhaustion_subset W n
  set u₁ : Euc d → ℝ≥0∞ := (Wn \ ball x r₂).indicator h with hu₁
  set u₂ : Euc d → ℝ≥0∞ := (ball x r₂).indicator h with hu₂
  have hu₁m : Measurable u₁ := hhm.indicator (hWno.measurableSet.diff measurableSet_ball)
  have hu₂m : Measurable u₂ := hhm.indicator measurableSet_ball
  -- from `W_n` to `W`, and the splitting at the pole
  have hS1 : ∫⁻ y, h y ∂occupationMeasure Wn x ≤
      ∫⁻ y, u₁ y ∂occupationMeasure W x + ∫⁻ y, u₂ y ∂occupationMeasure W x := by
    refine (lintegral_occupationMeasure_le_of_subset hWno hW hWns x hhm).trans ?_
    rw [← lintegral_add_left hu₁m]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ Wn
    · by_cases hyB : y ∈ ball x r₂
      · simp [hu₁, hu₂, hy, hyB]
      · simp [hu₁, hu₂, hy, hyB]
    · simp [hy]
  -- away from the pole
  have hS3 : ∫⁻ y, u₁ y ∂occupationMeasure W x ≤
      ∫⁻ y, ENNReal.ofReal (domainGreen W x y * (exhaustionCutoff W (n + 1) y * poleCutoff x r₂ y)) * h y := by
    rw [lintegral_occupationMeasure_eq hd hW hb hx hu₁m]
    refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun y => ?_)
    by_cases hy : y ∈ Wn \ ball x r₂
    · have h1 : exhaustionCutoff W (n + 1) y = 1 := exhaustionCutoff_eq_one_of_mem_innerExhaustion hy.1
      have h2 : poleCutoff x r₂ y = 1 := poleCutoff_eq_one hr₂ hy.2
      simp only [hu₁, indicator_of_mem hy, h1, h2, mul_one]
      exact le_rfl
    · simp [hu₁, indicator_of_notMem hy]
  -- near the pole: compare with the balls centred at `x`
  have hB₀ : ∫⁻ y, u₂ y ∂occupationMeasure W x ≤ ∫⁻ y, u₂ y ∂occupationMeasure (ball x R₀) x := by
    refine (lintegral_occupationMeasure_le_of_subset hW isOpen_ball hWB x hu₂m).trans (lintegral_mono fun y => ?_)
    by_cases hy : y ∈ W <;> simp [hy]
  set N : ℝ := newtonProfile d (r₁ ^ 2) - newtonProfile d (R₀ ^ 2) with hN
  have hN0 : 0 ≤ N := sub_nonneg.2 ((strictAntiOn_newtonProfile hd).antitoneOn
    (show r₁ ^ 2 ∈ Ioi (0 : ℝ) from pow_pos hr₁ 2) (show R₀ ^ 2 ∈ Ioi (0 : ℝ) from pow_pos hR₀ 2)
    (pow_le_pow_left₀ hr₁.le hr₁₀ 2))
  have hxB₀ : x ∈ ball x R₀ := mem_ball_self hR₀
  have hxB₁ : x ∈ ball x r₁ := mem_ball_self hr₁
  have hS5 : ∫⁻ y, u₂ y ∂occupationMeasure (ball x R₀) x ≤
      ∫⁻ y, h y ∂occupationMeasure (ball x r₁) x + ENNReal.ofReal N * ∫⁻ y, u₂ y := by
    rw [occupationMeasure_ball hd hR₀ hxB₀, occupationMeasure_ball hd hr₁ hxB₁,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_ballGreen_right x R₀ x).ennreal_ofReal hu₂m,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_ballGreen_right x r₁ x).ennreal_ofReal hhm]
    set v : Euc d → ℝ≥0∞ := (fun y => ENNReal.ofReal (ballGreen d x r₁ x y)) * h with hv
    have hvm : Measurable v := (measurable_ballGreen_right x r₁ x).ennreal_ofReal.mul hhm
    calc ∫⁻ y in ball x R₀, ((fun y => ENNReal.ofReal (ballGreen d x R₀ x y)) * u₂) y
        ≤ ∫⁻ y, ((ball x r₁).indicator v y + ENNReal.ofReal N * u₂ y) := by
          refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono_ae ?_)
          have hne : ∀ᵐ y : Euc d, y ≠ x := measure_eq_zero_iff_ae_notMem.mp (measure_singleton x)
          filter_upwards [hne] with y hyx
          by_cases hy : y ∈ ball x r₂
          · have hy₁ : y ∈ ball x r₁ := ball_subset_ball hr₂₁ hy
            have hG1 : 0 ≤ ballGreen d x r₁ x y :=
              ballGreen_nonneg hd hr₁ (ball_subset_closedBall hxB₁) (ball_subset_closedBall hy₁) (Ne.symm hyx)
            have hsum : ballGreen d x R₀ x y = ballGreen d x r₁ x y + N := by
              rw [ballGreen_center hR₀.ne', ballGreen_center hr₁.ne', hN]
              ring
            simp only [Pi.mul_apply, hu₂, indicator_of_mem hy, indicator_of_mem hy₁, hv]
            rw [hsum, ENNReal.ofReal_add hG1 hN0, add_mul]
          · simp [hu₂, indicator_of_notMem hy]
      _ = (∫⁻ y in ball x r₁, v y) + ENNReal.ofReal N * ∫⁻ y, u₂ y := by
          rw [lintegral_add_left (hvm.indicator measurableSet_ball), lintegral_indicator measurableSet_ball,
            lintegral_const_mul _ hu₂m]
  have hball : ∫⁻ y, h y ∂occupationMeasure (ball x r₁) x ≤ ENNReal.ofReal (C * r₁) :=
    lintegral_measureDensity_occupationMeasure_ball_le hd hρ hε hr₁ hC x
  have hbump : ∫⁻ y, u₂ y ≤ ∫⁻ y, ENNReal.ofReal (ballBump x r₂ y) * h y := by
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ ball x r₂
    · simp [hu₂, indicator_of_mem hy, ballBump_eq_one hr₂ hy]
    · simp [hu₂, indicator_of_notMem hy]
  calc ∫⁻ y, h y ∂occupationMeasure Wn x
      ≤ ∫⁻ y, u₁ y ∂occupationMeasure W x + ∫⁻ y, u₂ y ∂occupationMeasure W x := hS1
    _ ≤ (∫⁻ y, ENNReal.ofReal (domainGreen W x y * (exhaustionCutoff W (n + 1) y * poleCutoff x r₂ y)) * h y) +
          (ENNReal.ofReal (C * r₁) + ENNReal.ofReal N * ∫⁻ y, ENNReal.ofReal (ballBump x r₂ y) * h y) := by
        refine add_le_add hS3 (hB₀.trans (hS5.trans (add_le_add hball ?_)))
        exact mul_le_mul_right hbump _
    _ = _ := by rw [add_assoc]

/-- **The Revuz identity on the exhaustion**: `E_x[A_{τ_{W_n}}] ≤ ∫_W G_W(x,y) μ(dy)`. -/
theorem lintegral_measurePCAF_exhaustion_le (hd : 2 ≤ d) (hρ : μ (closedBall 0 ρ)ᶜ = 0) (hA : 0 ≤ A) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (h : GlobalDecay μ A ((d : ℝ) - δ)) (hD : IsOpen D) (hsub : D ⊆ ball 0 R) (hW : IsOpen W)
    (hWD : W ⊆ D) (hx : x ∈ W) {n : ℕ} (hxn : x ∈ innerExhaustion W n) :
    ∫⁻ ω, (measurePCAF μ D (startAt x ω) (pathExitTime (innerExhaustion W n) (startAt x ω)).toNNReal : ℝ≥0∞)
        ∂euclideanWienerLaw d ≤ ∫⁻ y in W, ENNReal.ofReal (domainGreen W x y) ∂μ := by
  have hd1 : 1 ≤ d := by omega
  have := nontrivial_euc hd1
  have hb : Bornology.IsBounded W := isBounded_ball.subset (hWD.trans hsub)
  have hs0 : 0 < (d : ℝ) - δ := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    linarith
  have hWno := isOpen_innerExhaustion W n
  have hWns := innerExhaustion_subset W n
  have hWnb : Bornology.IsBounded (innerExhaustion W n) := hb.subset hWns
  obtain ⟨b, hb0, hclose⟩ := exists_lintegral_measurePCAF_close hd hρ hA hδ0 hδ1 h hD hsub
  obtain ⟨C, hC0, hC⟩ := exists_norm_measureGradient_le (μ := μ) hd hA hδ1 h
  obtain ⟨R₀, hR₀⟩ := hb.subset_ball x
  have hR₀0 : 0 < R₀ := dist_nonneg.trans_lt (mem_ball.1 (hR₀ hx))
  set E := ∫⁻ ω, (measurePCAF μ D (startAt x ω) (pathExitTime (innerExhaustion W n) (startAt x ω)).toNNReal : ℝ≥0∞)
    ∂euclideanWienerLaw d with hE
  set I := ∫⁻ y in W, ENNReal.ofReal (domainGreen W x y) ∂μ with hI
  -- the bound for two radii
  have htwo : ∀ r₁ r₂ : ℝ, 0 < r₂ → r₂ ≤ r₁ → r₁ ≤ R₀ → E ≤ I + ENNReal.ofReal (C * r₁) +
      ENNReal.ofReal (newtonProfile d (r₁ ^ 2) - newtonProfile d (R₀ ^ 2)) * ENNReal.ofReal (A * (2 * r₂) ^ ((d : ℝ) - δ)) := by
    intro r₁ r₂ hr₂ hr₂₁ hr₁₀
    set χ : Euc d → ℝ := fun y => exhaustionCutoff W (n + 1) y * poleCutoff x r₂ y with hχ
    have hχc : Continuous χ := (continuous_exhaustionCutoff W _).mul (continuous_poleCutoff x r₂)
    have hχcs : HasCompactSupport χ :=
      (hasCompactSupport_exhaustionCutoff hb (Nat.succ_pos n)).mul_right
    have hχsub : tsupport χ ⊆ W \ {x} := by
      intro y hy
      have h1 := tsupport_mul_subset_left (f := exhaustionCutoff W (n + 1)) (g := poleCutoff x r₂) hy
      have h2 := tsupport_mul_subset_right (f := exhaustionCutoff W (n + 1)) (g := poleCutoff x r₂) hy
      refine ⟨tsupport_exhaustionCutoff_subset_self (Nat.succ_pos n) h1, ?_⟩
      have h3 := tsupport_poleCutoff_subset hr₂ h2
      simp only [mem_ofPred_eq] at h3
      rintro rfl
      simp only [sub_self, norm_zero] at h3
      linarith
    obtain ⟨hgc, hgcs, hgnn, hgle⟩ := domainGreen_mul_cutoff hd hW hb hx hχc hχcs hχsub
      (fun y => mul_nonneg (exhaustionCutoff_nonneg W _ y) (poleCutoff_nonneg x r₂ y))
      (fun y => (mul_le_mul (exhaustionCutoff_le_one W _ y) (poleCutoff_le_one x r₂ y) (poleCutoff_nonneg x r₂ y)
        zero_le_one).trans_eq (one_mul 1))
    have hL1 := (tendsto_lintegral_measureDensity_mul (μ := μ) hd1 hgc hgcs hgnn).comp tendsto_dyadicScale
    have hL2 := (tendsto_lintegral_measureDensity_mul (μ := μ) hd1 (continuous_ballBump x r₂)
      (hasCompactSupport_ballBump hr₂) (ballBump_nonneg x r₂)).comp tendsto_dyadicScale
    set N := ENNReal.ofReal (newtonProfile d (r₁ ^ 2) - newtonProfile d (R₀ ^ 2)) with hN
    have hbound : ∀ k, E ≤ (∫⁻ y, ENNReal.ofReal (domainGreen W x y * χ y) *
          ENNReal.ofReal (measureDensity μ (dyadicScale k) y)) + ENNReal.ofReal (C * r₁) +
        N * (∫⁻ y, ENNReal.ofReal (ballBump x r₂ y) * ENNReal.ofReal (measureDensity μ (dyadicScale k) y)) + b k := by
      intro k
      refine ((hclose x (hWD (hWns hxn)) (fun ω => (pathExitTime (innerExhaustion W n) (startAt x ω)).toNNReal) k).2.trans
        (add_le_add ?_ le_rfl))
      rw [lintegral_pcafApprox_exit hd1 (dyadicScale_ne_zero k) hWno hWnb (hWns.trans hWD) x]
      exact lintegral_density_exhaustion_le hd hρ (dyadicScale_ne_zero k) (hC _ (dyadicScale_ne_zero k)) hW hb hx
        hr₂ hr₂₁ hr₁₀ hR₀
    have hL : Tendsto (fun k => (∫⁻ y, ENNReal.ofReal (domainGreen W x y * χ y) *
          ENNReal.ofReal (measureDensity μ (dyadicScale k) y)) + ENNReal.ofReal (C * r₁) +
        N * (∫⁻ y, ENNReal.ofReal (ballBump x r₂ y) * ENNReal.ofReal (measureDensity μ (dyadicScale k) y)) + b k) atTop
        (𝓝 ((∫⁻ y, ENNReal.ofReal (domainGreen W x y * χ y) ∂μ) + ENNReal.ofReal (C * r₁) +
          N * (∫⁻ y, ENNReal.ofReal (ballBump x r₂ y) ∂μ) + 0)) :=
      ((hL1.add tendsto_const_nhds).add (ENNReal.Tendsto.const_mul hL2 (Or.inr ENNReal.ofReal_ne_top))).add hb0
    have hE1 := ge_of_tendsto' hL hbound
    rw [add_zero] at hE1
    refine hE1.trans ?_
    have hle1 : ∫⁻ y, ENNReal.ofReal (domainGreen W x y * χ y) ∂μ ≤ I := by
      rw [hI, ← lintegral_indicator hW.measurableSet]
      exact lintegral_mono hgle
    have hle2 : ∫⁻ y, ENNReal.ofReal (ballBump x r₂ y) ∂μ ≤ ENNReal.ofReal (A * (2 * r₂) ^ ((d : ℝ) - δ)) := by
      refine le_trans ?_ (h x (2 * r₂) (by positivity))
      calc ∫⁻ y, ENNReal.ofReal (ballBump x r₂ y) ∂μ ≤ ∫⁻ y, (ball x (2 * r₂)).indicator 1 y ∂μ := by
            refine lintegral_mono fun y => ?_
            by_cases hy : y ∈ ball x (2 * r₂)
            · simpa [hy] using ballBump_le_one (x := x) r₂ y
            · simp [hy, ballBump_eq_zero hr₂ hy]
        _ = μ (ball x (2 * r₂)) := lintegral_indicator_one measurableSet_ball
    gcongr
  -- first `r₂ → 0`
  have hone : ∀ r₁ : ℝ, 0 < r₁ → r₁ ≤ R₀ → E ≤ I + ENNReal.ofReal (C * r₁) := by
    intro r₁ hr₁ hr₁₀
    have hlim : Tendsto (fun r₂ : ℝ => I + ENNReal.ofReal (C * r₁) +
        ENNReal.ofReal (newtonProfile d (r₁ ^ 2) - newtonProfile d (R₀ ^ 2)) *
          ENNReal.ofReal (A * (2 * r₂) ^ ((d : ℝ) - δ))) (𝓝[>] 0) (𝓝 (I + ENNReal.ofReal (C * r₁) + 0)) := by
      refine tendsto_const_nhds.add ?_
      have hc : ContinuousAt (fun r : ℝ => A * (2 * r) ^ ((d : ℝ) - δ)) 0 :=
        continuousAt_const.mul (ContinuousAt.rpow_const (by fun_prop) (Or.inr hs0.le))
      have h0 : Tendsto (fun r : ℝ => A * (2 * r) ^ ((d : ℝ) - δ)) (𝓝[>] 0) (𝓝 0) := by
        have := hc.tendsto
        simp only [mul_zero, Real.zero_rpow hs0.ne'] at this
        exact this.mono_left nhdsWithin_le_nhds
      have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (newtonProfile d (r₁ ^ 2) - newtonProfile d (R₀ ^ 2)))
        (ENNReal.tendsto_ofReal h0) (Or.inr ENNReal.ofReal_ne_top)
      simpa using h1
    have := ge_of_tendsto hlim (by
      filter_upwards [Ioo_mem_nhdsGT hr₁] with r₂ hr₂
      exact htwo r₁ r₂ hr₂.1 hr₂.2.le hr₁₀)
    simpa using this
  -- then `r₁ → 0`
  have hlim : Tendsto (fun r₁ : ℝ => I + ENNReal.ofReal (C * r₁)) (𝓝[>] 0) (𝓝 (I + 0)) := by
    refine tendsto_const_nhds.add ?_
    have h0 : Tendsto (fun r : ℝ => C * r) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun r : ℝ => C * r) (𝓝 0) (𝓝 (C * 0)) := tendsto_id.const_mul C
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    simpa using ENNReal.tendsto_ofReal h0
  have := ge_of_tendsto hlim (by
    filter_upwards [Ioo_mem_nhdsGT hR₀0] with r₁ hr₁
    exact hone r₁ hr₁.1 hr₁.2.le)
  simpa using this

/-- **The Revuz identity, upper bound**: `E_x[A_{τ_W}] ≤ ∫_W G_W(x,y) μ(dy)`, for every open `W ⊆ D`. -/
theorem lintegral_measurePCAF_exit_le (hd : 2 ≤ d) (hρ : μ (closedBall 0 ρ)ᶜ = 0) (hA : 0 ≤ A) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (h : GlobalDecay μ A ((d : ℝ) - δ)) (hD : IsOpen D) (hsub : D ⊆ ball 0 R) (hW : IsOpen W)
    (hWD : W ⊆ D) (hx : x ∈ W) :
    ∫⁻ ω, (measurePCAF μ D (startAt x ω) (pathExitTime W (startAt x ω)).toNNReal : ℝ≥0∞) ∂euclideanWienerLaw d ≤
      ∫⁻ y in W, ENNReal.ofReal (domainGreen W x y) ∂μ := by
  have hd1 : 1 ≤ d := by omega
  have := nontrivial_euc hd1
  have hb : Bornology.IsBounded W := isBounded_ball.subset (hWD.trans hsub)
  have hne : (Wᶜ).Nonempty := compl_nonempty_of_isBounded hb
  obtain ⟨b, hb0, hclose⟩ := exists_lintegral_measurePCAF_close hd hρ hA hδ0 hδ1 h hD hsub
  set I := ∫⁻ y in W, ENNReal.ofReal (domainGreen W x y) ∂μ with hI
  obtain ⟨n₀, hn₀⟩ := exists_mem_innerExhaustion hW hne hx
  -- `E[A^k_{τ_W}] ≤ I + b_k`, by Fatou along the exhaustion
  have hstep : ∀ k, ∫⁻ ω, ENNReal.ofReal (pcafApprox μ (dyadicScale k) D (startAt x ω)
      (pathExitTime W (startAt x ω)).toNNReal) ∂euclideanWienerLaw d ≤ I + b k := by
    intro k
    set F : ℕ → BrownianPath d → ℝ≥0∞ := fun n ω => ENNReal.ofReal (pcafApprox μ (dyadicScale k) D (startAt x ω)
      (pathExitTime (innerExhaustion W n) (startAt x ω)).toNNReal) with hF
    have hFm : ∀ n, Measurable (F n) := by
      intro n
      refine (measurable_comp_toNNReal_aux
        (X := fun t ω => pcafApprox μ (dyadicScale k) D (startAt x ω) t)
        (fun ω => continuous_pcafApprox hd1 (dyadicScale_ne_zero k) _)
        (fun t => (measurable_pcafApprox hd1 (dyadicScale_ne_zero k) hD t).comp (measurable_startAt x))
        (isStoppingTime_pathExitTime (isOpen_innerExhaustion W n) x).measurable').ennreal_ofReal
    have hae : ∀ᵐ ω ∂euclideanWienerLaw d, ENNReal.ofReal (pcafApprox μ (dyadicScale k) D (startAt x ω)
        (pathExitTime W (startAt x ω)).toNNReal) = liminf (fun n => F n ω) atTop := by
      filter_upwards [ae_pathExitTime_ne_top hd1 hb x] with ω hω
      have hT := tendsto_toNNReal_pathExitTime_innerExhaustion hW hne hω
      have hlim := ENNReal.tendsto_ofReal
        ((continuous_pcafApprox (D := D) (μ := μ) hd1 (dyadicScale_ne_zero k) (startAt x ω)).tendsto _ |>.comp hT)
      exact hlim.liminf_eq.symm
    calc _ = ∫⁻ ω, liminf (fun n => F n ω) atTop ∂euclideanWienerLaw d := lintegral_congr_ae hae
      _ ≤ liminf (fun n => ∫⁻ ω, F n ω ∂euclideanWienerLaw d) atTop := lintegral_liminf_le hFm
      _ ≤ I + b k := by
          refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
          filter_upwards [eventually_ge_atTop n₀] with n hn
          have hxn : x ∈ innerExhaustion W n := monotone_innerExhaustion W hn hn₀
          have h1 := (hclose x (hWD (innerExhaustion_subset W n hxn))
            (fun ω => (pathExitTime (innerExhaustion W n) (startAt x ω)).toNNReal) k).1
          exact h1.trans (add_le_add
            (lintegral_measurePCAF_exhaustion_le hd hρ hA hδ0 hδ1 h hD hsub hW hWD hx hxn) le_rfl)
  have hbound : ∀ k, ∫⁻ ω, (measurePCAF μ D (startAt x ω) (pathExitTime W (startAt x ω)).toNNReal : ℝ≥0∞)
      ∂euclideanWienerLaw d ≤ I + b k + b k := fun k =>
    ((hclose x (hWD hx) (fun ω => (pathExitTime W (startAt x ω)).toNNReal) k).2).trans (add_le_add (hstep k) le_rfl)
  have hlim : Tendsto (fun k => I + b k + b k) atTop (𝓝 (I + 0 + 0)) :=
    (tendsto_const_nhds.add hb0).add hb0
  simpa using ge_of_tendsto' hlim hbound

/-- **Proposition 9.9.B, Lemma 9.3 (existence)**: `measurePCAF μ D` is a strict PCAF on `D` with Revuz measure `μ`, in the sense
of the frozen `IsRevuzPCAF`, for `μ` finite, carried by a bounded set, with (9.1). -/
theorem isRevuzPCAF_measurePCAF (hd : 2 ≤ d) (hρ : μ (closedBall 0 ρ)ᶜ = 0) (hA : 0 ≤ A) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (h : GlobalDecay μ A ((d : ℝ) - δ)) (hD : IsOpen D) (hsub : D ⊆ ball 0 R) :
    IsRevuzPCAF D μ (measurePCAF μ D) := by
  have hd1 : 1 ≤ d := by omega
  have := nontrivial_euc hd1
  have hs0 : 0 < (d : ℝ) - δ := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    linarith
  refine ⟨measurable_measurePCAF hd1 hD, measurePCAF_adapted μ D,
    measurePCAF_pathwise hd hρ hA hδ0 hδ1 h hD hsub, ?_⟩
  intro W hW hWD G hG x hx
  have hb : Bornology.IsBounded W := isBounded_ball.subset (hWD.trans hsub)
  have hrhs : ∫⁻ y in W, G x y ∂μ = ∫⁻ y in W, ENNReal.ofReal (domainGreen W x y) ∂μ := by
    refine lintegral_congr_ae ?_
    have hne : ∀ᵐ y ∂μ.restrict W, y ≠ x :=
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (h.measure_singleton hs0 x))
    have hmem : ∀ᵐ y ∂μ.restrict W, y ∈ W := ae_restrict_mem hW.measurableSet
    filter_upwards [hne, hmem] with y hy hyW
    exact hG.eq_ofReal_domainGreen hd hW hb hx hyW hy
  have hlhs : brownianLIntegral x (fun f => valueUpTo (measurePCAF μ D f) (pathExitTime W f)) =
      ∫⁻ ω, (measurePCAF μ D (startAt x ω) (pathExitTime W (startAt x ω)).toNNReal : ℝ≥0∞) ∂euclideanWienerLaw d := by
    rw [brownianLIntegral]
    refine lintegral_congr_ae ?_
    filter_upwards [measurePCAF_pathwise hd hρ hA hδ0 hδ1 h hD hsub x (hWD hx),
      ae_pathExitTime_ne_top hd1 hb x] with ω hω hfin
    exact valueUpTo_of_monotone hω.2.1 hfin
  rw [hrhs, hlhs]
  exact le_antisymm (lintegral_measurePCAF_exit_le hd hρ hA hδ0 hδ1 h hD hsub hW hWD hx)
    (lintegral_measurePCAF_exit_ge hd hρ hA hδ0 hδ1 h hD hsub hW hWD hx)

end Revuz

/-- **Existence of the PCAF from the decay condition** (Paper Lemma 9.3, Proposition 9.9.B; ruling W17, request Q59): for `D`
open and bounded and `μ` carried by `D` with the frozen decay condition, the functional `measurePCAF μ D` satisfies the
frozen `IsRevuzPCAF`. -/
theorem isRevuzPCAF_measurePCAF_of_decayCondition (hd : 2 ≤ d) {D : Set (Euc d)} {μ : Measure (Euc d)} {δ C : ℝ}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hμ : μ Dᶜ = 0) (h : DecayCondition D μ δ C) :
    IsRevuzPCAF D μ (measurePCAF μ D) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨A, hA, hglobal⟩ := h.globalDecay hd1 hDb hμ
  obtain ⟨R, hR⟩ := hDb.subset_ball (0 : Euc d)
  have hfin : IsFiniteMeasure μ := ⟨by
    calc μ univ ≤ μ (D ∪ Dᶜ) := measure_mono (by simp)
      _ ≤ μ D + μ Dᶜ := measure_union_le _ _
      _ < ⊤ := by
        rw [hμ, add_zero]
        exact measure_lt_top_of_isBounded h hDb⟩
  have hρ : μ (closedBall 0 R)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 (hR.trans ball_subset_closedBall)) hμ
  exact isRevuzPCAF_measurePCAF hd hρ hA.le h.1 h.2.1 hglobal hD hR

end ParameterizedWalk
