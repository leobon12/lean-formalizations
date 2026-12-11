import LBMHigherDim.PCAF.Locality
import LBMHigherDim.Prototype.GMC

/-!
# Stability of potentials under vague convergence with uniform Kato control (blueprint L2, Lemma L2.7(iii))

`G_R = G_R θ_δ + k_δ` with the cutoff `θ_δ` (`= 1` on `B(0,δ)`, `0` off `B(0,2δ)`) and the continuous, compactly supported far
kernel `k_δ(x,y) = G_R(x,y)(1 − θ_δ(x−y))`. The near part is bounded by `C κ_R(·, 2δ)`; the far part converges uniformly in `x`
(pointwise by vague convergence, uniformly by equicontinuity on a finite net).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim.PCAF

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ}

/-- The cutoff `θ_δ(v) = max 0 (min 1 (2 − |v|/δ))`. -/
noncomputable def cutoff (δ : ℝ) (v : Euc d) : ℝ := max 0 (min 1 (2 - ‖v‖ / δ))

theorem continuous_cutoff (δ : ℝ) : Continuous (cutoff (d := d) δ) := by
  unfold cutoff; fun_prop

theorem cutoff_nonneg (δ : ℝ) (v : Euc d) : 0 ≤ cutoff δ v := le_max_left _ _

theorem cutoff_le_one (δ : ℝ) (v : Euc d) : cutoff δ v ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem cutoff_eq_one {δ : ℝ} (hδ : 0 < δ) {v : Euc d} (hv : ‖v‖ ≤ δ) : cutoff δ v = 1 := by
  unfold cutoff
  have : 1 ≤ 2 - ‖v‖ / δ := by have := (div_le_one hδ).mpr hv; linarith
  rw [min_eq_left this, max_eq_right zero_le_one]

theorem cutoff_eq_zero {δ : ℝ} (hδ : 0 < δ) {v : Euc d} (hv : 2 * δ ≤ ‖v‖) : cutoff δ v = 0 := by
  unfold cutoff
  have : 2 - ‖v‖ / δ ≤ 0 := by rw [sub_nonpos, le_div_iff₀ hδ]; linarith
  rw [min_eq_right (this.trans zero_le_one), max_eq_left this]

/-- The far kernel `k_δ(x,y) = G_R(x,y) (1 − θ_δ(x − y))` (real valued). -/
noncomputable def farKernel (R δ : ℝ) (x y : Euc d) : ℝ := (greenBall d R x y).toReal * (1 - cutoff δ (x - y))

theorem farKernel_nonneg (R δ : ℝ) (x y : Euc d) : 0 ≤ farKernel R δ x y :=
  mul_nonneg ENNReal.toReal_nonneg (by linarith [cutoff_le_one δ (x - y)])

theorem continuous_farKernel (hG : GreenBallFacts d) {R : ℝ} (hR : 0 < R) {δ : ℝ} (hδ : 0 < δ) :
    Continuous fun p : Euc d × Euc d => farKernel R δ p.1 p.2 := by
  obtain ⟨⟨hfin, hcont⟩, -⟩ := hG R hR
  refine continuous_iff_continuousAt.mpr fun p => ?_
  by_cases hp : p.1 = p.2
  · -- near the diagonal the kernel vanishes identically
    have hev : ∀ᶠ q in 𝓝 p, farKernel R δ q.1 q.2 = 0 := by
      have hc : Continuous fun q : Euc d × Euc d => ‖q.1 - q.2‖ := by fun_prop
      have : ‖p.1 - p.2‖ < δ := by rw [hp, sub_self, norm_zero]; exact hδ
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds this)] with q hq
      unfold farKernel
      rw [cutoff_eq_one hδ hq.le, sub_self, mul_zero]
    have hp0 : farKernel R δ p.1 p.2 = 0 := hev.self_of_nhds
    exact tendsto_nhds_of_eventually_eq (by simpa [hp0] using hev)
  · have hc' : ContinuousAt (fun q : Euc d × Euc d => greenBall d R q.1 q.2) p :=
      hcont.continuousAt ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hp)
    have h1 : ContinuousAt (fun q : Euc d × Euc d => (greenBall d R q.1 q.2).toReal) p :=
      ContinuousAt.comp (f := fun q : Euc d × Euc d => greenBall d R q.1 q.2) (g := ENNReal.toReal)
        (ENNReal.continuousAt_toReal (hfin _ _ hp)) hc'
    exact h1.mul (continuous_const.sub ((continuous_cutoff δ).comp (continuous_fst.sub continuous_snd))).continuousAt

theorem farKernel_eq_zero {R δ : ℝ} {x y : Euc d} (h : ¬ (x ∈ ball (0 : Euc d) R ∧ y ∈ ball (0 : Euc d) R)) :
    farKernel R δ x y = 0 := by
  unfold farKernel
  have : greenBall d R x y = 0 := by unfold greenBall; rw [if_neg h]
  rw [this, ENNReal.toReal_zero, zero_mul]

/-- `G_R = G_R θ_δ + k_δ`. -/
theorem greenBall_split {R δ : ℝ} (hδ : 0 < δ) (hfin : ∀ x y : Euc d, x ≠ y → greenBall d R x y ≠ ⊤) (x y : Euc d) :
    greenBall d R x y = greenBall d R x y * ENNReal.ofReal (cutoff δ (x - y)) + ENNReal.ofReal (farKernel R δ x y) := by
  by_cases hxy : x = y
  · subst hxy
    rw [sub_self, cutoff_eq_one hδ (by simp [hδ.le]), ENNReal.ofReal_one, mul_one]
    unfold farKernel
    rw [sub_self, cutoff_eq_one hδ (by simp [hδ.le]), sub_self, mul_zero, ENNReal.ofReal_zero, add_zero]
  · have hf := hfin x y hxy
    unfold farKernel
    rw [← ENNReal.ofReal_toReal hf, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg (cutoff_nonneg _ _))
        (mul_nonneg ENNReal.toReal_nonneg (by linarith [cutoff_le_one δ (x - y)])),
      ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    congr 1; ring

attribute [local irreducible] farKernel greenBall

theorem hasCompactSupport_farKernel (R δ : ℝ) : HasCompactSupport fun p : Euc d × Euc d => farKernel R δ p.1 p.2 :=
  HasCompactSupport.intro ((isCompact_closedBall (0 : Euc d) R).prod (isCompact_closedBall (0 : Euc d) R))
    fun _ hp => farKernel_eq_zero fun h => hp ⟨ball_subset_closedBall h.1, ball_subset_closedBall h.2⟩

theorem exists_farKernel_le (hG : GreenBallFacts d) {R : ℝ} (hR : 0 < R) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : Euc d, farKernel R δ x y ≤ K := by
  obtain ⟨C, hC⟩ := (hasCompactSupport_farKernel R δ).exists_bound_of_continuous (continuous_farKernel hG hR hδ)
  refine ⟨max C 0, le_max_right _ _, fun x y => ?_⟩
  have h := hC (x, y)
  rw [Real.norm_eq_abs] at h
  exact (le_abs_self _).trans (h.trans (le_max_left _ _))

theorem integrable_farKernel (hG : GreenBallFacts d) {R : ℝ} (hR : 0 < R) {δ : ℝ} (hδ : 0 < δ)
    (μ : Measure (Euc d)) [IsLocallyFiniteMeasure μ] (x : Euc d) : Integrable (fun y => farKernel R δ x y) μ := by
  have hc : Continuous fun y => farKernel R δ x y :=
    (continuous_farKernel hG hR hδ).comp (continuous_const.prodMk continuous_id)
  have hcs : HasCompactSupport fun y => farKernel R δ x y :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Euc d) R) fun y hy =>
      farKernel_eq_zero fun h => hy (ball_subset_closedBall h.2)
  exact hc.integrable_of_hasCompactSupport hcs

/-- The far part of the potential as a real integral. -/
theorem lintegral_farKernel (hG : GreenBallFacts d) {R : ℝ} (hR : 0 < R) {δ : ℝ} (hδ : 0 < δ)
    (μ : Measure (Euc d)) [IsLocallyFiniteMeasure μ] (x : Euc d) :
    ∫⁻ y, ENNReal.ofReal (farKernel R δ x y) ∂μ = ENNReal.ofReal (∫ y, farKernel R δ x y ∂μ) :=
  (ofReal_integral_eq_lintegral_ofReal (integrable_farKernel hG hR hδ μ x)
    (Eventually.of_forall fun y => farKernel_nonneg R δ x y)).symm

/-- `g_R[μ](x) = N_δ(x) + D_δ(x)` with `N_δ(x) = ∫ G θ_δ dμ` and `D_δ(x) = ∫ k_δ(x,·) dμ`. -/
theorem greenPot_split (hG : GreenBallFacts d) {R : ℝ} (hR : 0 < R) {δ : ℝ} (hδ : 0 < δ)
    (μ : Measure (Euc d)) [IsLocallyFiniteMeasure μ] (x : Euc d) :
    greenPot R μ x = ∫⁻ y, greenBall d R x y * ENNReal.ofReal (cutoff δ (x - y)) ∂μ +
      ENNReal.ofReal (∫ y, farKernel R δ x y ∂μ) := by
  unfold greenPot
  conv_lhs => rw [show (fun y => greenBall d R x y) = fun y => greenBall d R x y * ENNReal.ofReal (cutoff δ (x - y)) +
    ENNReal.ofReal (farKernel R δ x y) from funext fun y => greenBall_split hδ (hG R hR).1.1 x y]
  have hm : Measurable fun y => ENNReal.ofReal (farKernel R δ x y) :=
    ((continuous_farKernel hG hR hδ).comp (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal
  rw [lintegral_add_right _ hm, lintegral_farKernel hG hR hδ]

/-- The near part is controlled by the Kato modulus: `∫ G_R θ_δ dμ ≤ C κ_R(μ, 2δ)`. -/
theorem lintegral_near_le {R CG δ : ℝ} (hδ : 0 < δ)
    (hCG : ∀ x y : Euc d, x ≠ y → greenBall d R x y ≤ ENNReal.ofReal (CG * greenProfile d ‖x - y‖))
    {μ : Measure (Euc d)} (hatom : ∀ x, μ {x} = 0) (x : Euc d) :
    ∫⁻ y, greenBall d R x y * ENNReal.ofReal (cutoff δ (x - y)) ∂μ ≤ ENNReal.ofReal (max CG 0) * katoMod R μ (2 * δ) := by
  by_cases hx : x ∈ ball (0 : Euc d) R
  swap
  · have : ∀ y, greenBall d R x y = 0 := fun y => greenBall_eq_zero_of_not_mem_left hx y
    simp [this]
  have hxR : x ∈ closedBall (0 : Euc d) R := ball_subset_closedBall hx
  calc ∫⁻ y, greenBall d R x y * ENNReal.ofReal (cutoff δ (x - y)) ∂μ
      ≤ ∫⁻ y, (ball x (2 * δ)).indicator (fun y => ENNReal.ofReal (max CG 0) *
          ENNReal.ofReal (greenProfile d ‖x - y‖)) y ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hatom x)] with y hy
        have hxy : x ≠ y := fun h => hy (h ▸ rfl)
        by_cases hyb : y ∈ ball x (2 * δ)
        · rw [Set.indicator_of_mem hyb, ← ENNReal.ofReal_mul (le_max_right _ _)]
          calc greenBall d R x y * ENNReal.ofReal (cutoff δ (x - y)) ≤ greenBall d R x y * 1 := by
                gcongr; exact ENNReal.ofReal_le_one.mpr (cutoff_le_one _ _)
            _ ≤ _ := by
                rw [mul_one]; refine (hCG x y hxy).trans (ENNReal.ofReal_le_ofReal ?_)
                exact mul_le_mul_of_nonneg_right (le_max_left _ _) (greenProfile_nonneg (norm_nonneg _))
        · rw [Set.indicator_of_notMem hyb, cutoff_eq_zero hδ, ENNReal.ofReal_zero, mul_zero]
          rw [mem_ball, dist_eq_norm, not_lt, ← norm_neg, neg_sub] at hyb; exact hyb
    _ = ENNReal.ofReal (max CG 0) * ∫⁻ y in ball x (2 * δ), ENNReal.ofReal (greenProfile d ‖x - y‖) ∂μ := by
        have hm : Measurable fun y : Euc d => ENNReal.ofReal (greenProfile d ‖x - y‖) :=
          (measurable_greenProfile.comp (measurable_const.sub measurable_id).norm).ennreal_ofReal
        rw [lintegral_indicator measurableSet_ball, lintegral_const_mul _ hm]
    _ ≤ _ := by
        gcongr
        exact le_iSup₂ (f := fun x _ => ∫⁻ y in ball x (2 * δ), ENNReal.ofReal (greenProfile d ‖x - y‖) ∂μ) x hxR

/-- The bump `ψ_R = 1` on `B̄(0,R)`, `0` off `B(0,R+1)`. -/
noncomputable def ballBumpR (R : ℝ) (y : Euc d) : ℝ := max 0 (min 1 (R + 1 - ‖y‖))

theorem continuous_ballBumpR (R : ℝ) : Continuous (ballBumpR (d := d) R) := by unfold ballBumpR; fun_prop

theorem hasCompactSupport_ballBumpR (R : ℝ) : HasCompactSupport (ballBumpR (d := d) R) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Euc d) (R + 1)) fun y hy => by
    rw [mem_closedBall, dist_zero_right, not_le] at hy
    unfold ballBumpR; rw [max_eq_left (min_le_of_right_le (by linarith))]

theorem indicator_le_ballBumpR (R : ℝ) (y : Euc d) : (closedBall (0 : Euc d) R).indicator 1 y ≤ ballBumpR R y := by
  by_cases hy : y ∈ closedBall (0 : Euc d) R
  · rw [Set.indicator_of_mem hy, Pi.one_apply]
    rw [mem_closedBall, dist_zero_right] at hy
    unfold ballBumpR; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  · rw [Set.indicator_of_notMem hy]; exact le_max_left _ _

theorem measureReal_closedBall_le_integral (μ : Measure (Euc d)) [IsLocallyFiniteMeasure μ] (R : ℝ) :
    μ.real (closedBall (0 : Euc d) R) ≤ ∫ y, ballBumpR R y ∂μ := by
  rw [← integral_indicator_one measurableSet_closedBall]
  refine integral_mono ?_ ((continuous_ballBumpR R).integrable_of_hasCompactSupport (hasCompactSupport_ballBumpR R))
    (indicator_le_ballBumpR R)
  exact (integrableOn_const (C := (1 : ℝ)) (measure_closedBall_lt_top (μ := μ) (x := (0 : Euc d)) (r := R)).ne).integrable_indicator
    measurableSet_closedBall

/-- **The far part converges uniformly in `x`** under vague convergence. -/
theorem eventually_farKernel_close (hG : GreenBallFacts d) {R : ℝ} (hR : 0 < R) {δ : ℝ} (hδ : 0 < δ)
    {μs : ℕ → Measure (Euc d)} {μ : Measure (Euc d)} [∀ k, IsLocallyFiniteMeasure (μs k)] [IsLocallyFiniteMeasure μ]
    (hv : ∀ f : Euc d → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun k => ∫ y, f y ∂(μs k)) atTop (𝓝 (∫ y, f y ∂μ))) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop, ∀ x : Euc d, |∫ y, farKernel R δ x y ∂(μs k) - ∫ y, farKernel R δ x y ∂μ| ≤ η := by
  have hkc := continuous_farKernel hG hR hδ
  set V : ℝ := ∫ y, ballBumpR R y ∂μ + 1 with hV
  have hV0 : 0 ≤ ∫ y, ballBumpR R y ∂μ := integral_nonneg fun y => le_max_left _ _
  have hVμ : μ.real (closedBall (0 : Euc d) R) ≤ V := by linarith [measureReal_closedBall_le_integral μ R]
  have hVev : ∀ᶠ k in atTop, (μs k).real (closedBall (0 : Euc d) R) ≤ V := by
    have := (hv _ (continuous_ballBumpR R) (hasCompactSupport_ballBumpR R)).eventually
      (gt_mem_nhds (show ∫ y, ballBumpR R y ∂μ < V by linarith))
    filter_upwards [this] with k hk using (measureReal_closedBall_le_integral (μs k) R).trans hk.le
  set η' : ℝ := η / (2 * V + 1) with hη'
  have hη'0 : 0 < η' := div_pos hη (by linarith)
  obtain ⟨ρ, hρ, hρk⟩ := Metric.uniformContinuous_iff.mp
    ((hasCompactSupport_farKernel R δ).uniformContinuous_of_continuous hkc) η' hη'0
  obtain ⟨T, hTsub, hTfin, hTcov⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : Euc d) R) hρ
  have hpt : ∀ᶠ k in atTop, ∀ x' ∈ T, |∫ y, farKernel R δ x' y ∂(μs k) - ∫ y, farKernel R δ x' y ∂μ| < η' := by
    refine (hTfin.eventually_all).mpr fun x' _ => ?_
    have hc : Continuous fun y => farKernel R δ x' y := hkc.comp (continuous_const.prodMk continuous_id)
    have hcs : HasCompactSupport fun y => farKernel R δ x' y :=
      HasCompactSupport.intro (isCompact_closedBall (0 : Euc d) R) fun y hy =>
        farKernel_eq_zero fun h => hy (ball_subset_closedBall h.2)
    have := (hv _ hc hcs).eventually (Metric.ball_mem_nhds _ hη'0)
    filter_upwards [this] with k hk
    have hk' : dist (∫ y, farKernel R δ x' y ∂(μs k)) (∫ y, farKernel R δ x' y ∂μ) < η' := hk
    rw [Real.dist_eq] at hk'; exact hk'
  -- the equicontinuity estimate
  have hequi : ∀ (ν' : Measure (Euc d)) [IsLocallyFiniteMeasure ν'] (x x' : Euc d), dist x x' < ρ →
      |∫ y, farKernel R δ x y ∂ν' - ∫ y, farKernel R δ x' y ∂ν'| ≤ η' * ν'.real (closedBall (0 : Euc d) R) := by
    intro ν' _ x x' hxx'
    rw [← integral_sub (integrable_farKernel hG hR hδ ν' x) (integrable_farKernel hG hR hδ ν' x')]
    have hb : Integrable ((closedBall (0 : Euc d) R).indicator fun _ => η') ν' :=
      (integrableOn_const (C := η') (measure_closedBall_lt_top (μ := ν') (x := (0 : Euc d)) (r := R)).ne).integrable_indicator
        measurableSet_closedBall
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (f := fun y => farKernel R δ x y - farKernel R δ x' y) hb
      (Eventually.of_forall fun y => ?_)).trans_eq ?_
    · by_cases hy : y ∈ closedBall (0 : Euc d) R
      · rw [Set.indicator_of_mem hy, Real.norm_eq_abs]
        have := hρk (a := (x, y)) (b := (x', y)) (by rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hxx')
        rw [Real.dist_eq] at this; exact this.le
      · rw [Set.indicator_of_notMem hy, farKernel_eq_zero (fun h => hy (ball_subset_closedBall h.2)),
          farKernel_eq_zero (fun h => hy (ball_subset_closedBall h.2)), sub_zero, norm_zero]
    · rw [integral_indicator_const (η' : ℝ) measurableSet_closedBall, smul_eq_mul, mul_comm]
  filter_upwards [hVev, hpt] with k hk1 hk2 x
  by_cases hx : x ∈ closedBall (0 : Euc d) R
  · obtain ⟨x', hx'T, hxx'⟩ : ∃ x' ∈ T, x ∈ ball x' ρ := by simpa using hTcov hx
    rw [mem_ball] at hxx'
    have e1 := hequi (μs k) x x' hxx'
    have e2 := hequi μ x x' hxx'
    have e3 := hk2 x' hx'T
    have hVk : η' * (μs k).real (closedBall (0 : Euc d) R) ≤ η' * V := mul_le_mul_of_nonneg_left hk1 hη'0.le
    have hVm : η' * μ.real (closedBall (0 : Euc d) R) ≤ η' * V := mul_le_mul_of_nonneg_left hVμ hη'0.le
    have hfin : η' * V + η' + η' * V ≤ η := by
      have hV1 : 0 < 2 * V + 1 := by linarith
      have : η' * (2 * V + 1) = η := by rw [hη']; field_simp
      linarith
    calc |∫ y, farKernel R δ x y ∂(μs k) - ∫ y, farKernel R δ x y ∂μ|
        ≤ |∫ y, farKernel R δ x y ∂(μs k) - ∫ y, farKernel R δ x' y ∂(μs k)| +
          |∫ y, farKernel R δ x' y ∂(μs k) - ∫ y, farKernel R δ x' y ∂μ| +
          |∫ y, farKernel R δ x' y ∂μ - ∫ y, farKernel R δ x y ∂μ| := by
          calc _ ≤ |∫ y, farKernel R δ x y ∂(μs k) - ∫ y, farKernel R δ x' y ∂μ| +
                |∫ y, farKernel R δ x' y ∂μ - ∫ y, farKernel R δ x y ∂μ| := abs_sub_le _ _ _
            _ ≤ _ := by gcongr; exact abs_sub_le _ _ _
      _ ≤ η' * V + η' + η' * V := by
          rw [abs_sub_comm (∫ y, farKernel R δ x' y ∂μ)]
          linarith
      _ ≤ η := hfin
  · have h0 : ∀ ν' : Measure (Euc d), ∫ y, farKernel R δ x y ∂ν' = 0 := fun ν' =>
      integral_eq_zero_of_ae (Eventually.of_forall fun y => farKernel_eq_zero fun h => hx (ball_subset_closedBall h.1))
    rw [h0, h0, sub_zero, abs_zero]; exact hη.le

end LBMHigherDim.PCAF
