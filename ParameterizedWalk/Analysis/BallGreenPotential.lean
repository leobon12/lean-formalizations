import ParameterizedWalk.Analysis.BallCorrector
import ParameterizedWalk.Analysis.NewtonianWeak
import ParameterizedWalk.Analysis.RadialIntegral

/-!
# Green potentials of bounded densities on balls (Paper Prop 9.7(b), bounded densities)

For the ball `B = B_R(q)` and a bounded measurable `f`, the Green potential
`u(x) = ∫_B G_B(x,y) f(y) dy` (`ballGreenPotential`) splits on `B` as `u = w - p` with
`w = Γ * (1_B f)` (`newtonPotential`) and the harmonic part `p(x) = ∫ H(x,y) (1_B f)(y) dy`
(`ballCorrectorPotential`). We prove:
* `p ∈ C¹(B)` with `∇p` Lipschitz on every `B̄_r(q)`, `r < R` (`hasFDerivAt_ballCorrectorPotential`,
  `norm_ballCorrectorPotentialGrad_sub_le`), and `∫ p Δφ = 0` for `φ ∈ C²_c(B)`
  (`integral_ballCorrectorPotential_mul_laplacian`);
* `u ∈ C^{1,α}_loc(B)` for every `α < 1` (`isC1HolderOn_ballGreenPotential`) and `-Δu = f` weakly in `B`
  (`integral_ballGreenPotential_mul_neg_laplacian`, `isWeakSolution_ballGreenPotential`);
* the representation `v(x) = ∫_B G_B(x,y)(-Δv)(y) dy` for `v ∈ C²_c(B)` (`integral_ballGreen_mul_neg_laplacian`).
This is Paper Prop 9.7(b) for signed bounded densities on balls (request Q9 of W3), with the blueprint's route
`u = Γ * (σ|_B) - p`, `p` harmonic; harmonicity of `p` is used in the weak form (Fubini + Green's identity).
-/

open MeasureTheory Metric Filter Set Function
open scoped InnerProductSpace Topology ContDiff NNReal
open InnerProductSpace Laplacian

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- A bounded measurable density vanishing outside the ball `B_R(q)`. -/
structure IsBallDensity (q : Euc d) (R : ℝ) (g : Euc d → ℝ) (M : ℝ) : Prop where
  measurable : Measurable g
  bound : ∀ y, |g y| ≤ M
  support : ∀ y, y ∉ ball q R → g y = 0

namespace IsBallDensity

variable {q : Euc d} {R M : ℝ} {g : Euc d → ℝ}

theorem bound_nonneg (hg : IsBallDensity q R g M) : 0 ≤ M := (abs_nonneg _).trans (hg.bound 0)

theorem isBoundedDensity (hg : IsBallDensity q R g M) : IsBoundedDensity g M (‖q‖ + R) := by
  refine ⟨hg.measurable, hg.bound, fun y hy => ?_⟩
  have hyB : y ∈ ball q R := by by_contra h; exact hy (hg.support y h)
  rw [mem_ball, dist_eq_norm] at hyB
  rw [mem_ball, dist_zero_right]
  calc ‖y‖ = ‖(y - q) + q‖ := by rw [sub_add_cancel]
    _ ≤ ‖y - q‖ + ‖q‖ := norm_add_le _ _
    _ < ‖q‖ + R := by linarith

/-- A function bounded on the ball times the density is integrable. -/
theorem integrable_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hg : IsBallDensity q R g M) {k : Euc d → E} (hk : AEStronglyMeasurable k) {C : ℝ}
    (hC : ∀ y ∈ ball q R, ‖k y‖ ≤ C) : Integrable fun y => g y • k y := by
  refine Integrable.mono' (g := (ball q R).indicator fun _ => M * C)
    ((integrable_indicator_iff measurableSet_ball).2 (integrableOn_const measure_ball_lt_top.ne))
    (hg.measurable.aestronglyMeasurable.smul hk) (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ ball q R
  · rw [indicator_of_mem hy, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hg.bound y) (hC y hy) (norm_nonneg _) hg.bound_nonneg
  · rw [indicator_of_notMem hy, hg.support y hy, zero_smul, norm_zero]

theorem integrable_mul (hg : IsBallDensity q R g M) {k : Euc d → ℝ} (hk : AEStronglyMeasurable k)
    {C : ℝ} (hC : ∀ y ∈ ball q R, |k y| ≤ C) : Integrable fun y => k y * g y := by
  have := hg.integrable_smul hk (C := C) (fun y hy => by rw [Real.norm_eq_abs]; exact hC y hy)
  simpa [smul_eq_mul, mul_comm] using this

end IsBallDensity

theorem isBallDensity_indicator {q : Euc d} {R M : ℝ} {f : Euc d → ℝ} (hf : Measurable f)
    (hM : ∀ y, |f y| ≤ M) : IsBallDensity q R ((ball q R).indicator f) M := by
  refine ⟨hf.indicator measurableSet_ball, fun y => ?_, fun y hy => indicator_of_notMem hy f⟩
  by_cases hy : y ∈ ball q R
  · rw [indicator_of_mem hy]; exact hM y
  · rw [indicator_of_notMem hy, abs_zero]; exact (abs_nonneg _).trans (hM y)

/-! ### The harmonic part `p` -/

/-- The harmonic part `p(x) = ∫ H_B(x,y) g(y) dy` of a ball Green potential. -/
noncomputable def ballCorrectorPotential (d : ℕ) (q : Euc d) (R : ℝ) (g : Euc d → ℝ) (x : Euc d) : ℝ :=
  ∫ y, ballGreenCorrector d q R x y * g y

/-- Its gradient `∫ g(y) ∇_x H_B(x,y) dy`. -/
noncomputable def ballCorrectorPotentialGrad (d : ℕ) (q : Euc d) (R : ℝ) (g : Euc d → ℝ)
    (x : Euc d) : Euc d :=
  ∫ y, g y • ballCorrectorGrad d q R x y

theorem measurable_newtonProfileDeriv : Measurable (newtonProfileDeriv d) := by
  unfold newtonProfileDeriv
  exact ((measurable_id.pow_const _).neg).div_const _

theorem continuous_ballReflectionSq_left (q : Euc d) (R : ℝ) (y : Euc d) :
    Continuous fun x => ballReflectionSq q R x y := by
  unfold ballReflectionSq; fun_prop

theorem continuous_ballReflectionSq_right (q : Euc d) (R : ℝ) (x : Euc d) :
    Continuous fun y => ballReflectionSq q R x y := by
  unfold ballReflectionSq; fun_prop

theorem measurable_ballGreenCorrector_right (q : Euc d) (R : ℝ) (x : Euc d) :
    Measurable fun y => ballGreenCorrector d q R x y :=
  measurable_newtonProfile.comp (continuous_ballReflectionSq_right q R x).measurable

theorem measurable_ballCorrectorGrad_right (q : Euc d) (R : ℝ) (x : Euc d) :
    Measurable fun y => ballCorrectorGrad d q R x y := by
  unfold ballCorrectorGrad
  refine ((measurable_newtonProfileDeriv.comp
    (continuous_ballReflectionSq_right q R x).measurable).const_mul 2).smul ?_
  fun_prop

theorem measurable_ballGreenCorrector (q : Euc d) (R : ℝ) :
    Measurable fun p : Euc d × Euc d => ballGreenCorrector d q R p.1 p.2 := by
  refine measurable_newtonProfile.comp ?_
  have : Continuous fun p : Euc d × Euc d => ballReflectionSq q R p.1 p.2 := by
    unfold ballReflectionSq; fun_prop
  exact this.measurable

theorem integrable_ballGreenCorrector_mul (hd : 2 ≤ d) {q x : Euc d} {R M : ℝ} {g : Euc d → ℝ}
    (hR : 0 < R) (hg : IsBallDensity q R g M) {r : ℝ} (hrR : r < R) (hx : x ∈ closedBall q r) :
    Integrable fun y => ballGreenCorrector d q R x y * g y :=
  hg.integrable_mul (measurable_ballGreenCorrector_right q R x).aestronglyMeasurable
    (fun _ hy => abs_ballGreenCorrector_le hd hR hrR hx (ball_subset_closedBall hy))

theorem integrable_smul_ballCorrectorGrad (hd : 2 ≤ d) {q x : Euc d} {R M : ℝ} {g : Euc d → ℝ}
    (hR : 0 < R) (hg : IsBallDensity q R g M) {r : ℝ} (hrR : r < R) (hx : x ∈ closedBall q r) :
    Integrable fun y => g y • ballCorrectorGrad d q R x y :=
  hg.integrable_smul (measurable_ballCorrectorGrad_right q R x).aestronglyMeasurable
    (fun y hy => norm_ballCorrectorGrad_le (by omega) hR hrR hx (ball_subset_closedBall hy))

theorem mem_closedBall_self_norm {q x : Euc d} : x ∈ closedBall q ‖x - q‖ := by
  rw [mem_closedBall, dist_eq_norm]

/-- `p` is differentiable on `B` with gradient `∫ g(y) ∇_x H(x,y) dy`. -/
theorem hasFDerivAt_ballCorrectorPotential (hd : 2 ≤ d) {q : Euc d} {R M : ℝ} {g : Euc d → ℝ}
    (hR : 0 < R) (hg : IsBallDensity q R g M) {x₀ : Euc d} (hx₀ : x₀ ∈ ball q R) :
    HasFDerivAt (ballCorrectorPotential d q R g)
      (innerSL ℝ (ballCorrectorPotentialGrad d q R g x₀)) x₀ := by
  have hx₀' : ‖x₀ - q‖ < R := by rwa [mem_ball, dist_eq_norm] at hx₀
  set r := (‖x₀ - q‖ + R) / 2 with hr
  have hrR : r < R := by rw [hr]; linarith
  set δ := (R - ‖x₀ - q‖) / 2
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hsub : ball x₀ δ ⊆ closedBall q r := by
    intro x hx
    rw [mem_ball, dist_eq_norm] at hx
    rw [mem_closedBall, dist_eq_norm]
    calc ‖x - q‖ = ‖(x - x₀) + (x₀ - q)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖x - x₀‖ + ‖x₀ - q‖ := norm_add_le _ _
      _ ≤ r := by simp only [r, δ] at hx ⊢; linarith
  have hx₀r : x₀ ∈ closedBall q r := hsub (mem_ball_self hδ)
  set C := 2 * |newtonProfileDeriv d ((R - r) ^ 2)| * (3 * R)
  have hint := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume)
    (F := fun x y => ballGreenCorrector d q R x y * g y)
    (F' := fun x y => g y • innerSL ℝ (ballCorrectorGrad d q R x y))
    (bound := (ball q R).indicator fun _ => M * C) (x₀ := x₀) (s := ball x₀ δ)
    (ball_mem_nhds x₀ hδ)
    (Eventually.of_forall fun x =>
      ((measurable_ballGreenCorrector_right q R x).mul hg.measurable).aestronglyMeasurable)
    (integrable_ballGreenCorrector_mul hd hR hg hrR hx₀r)
    (hg.measurable.aestronglyMeasurable.smul
      ((innerSL ℝ).continuous.comp_aestronglyMeasurable
        (measurable_ballCorrectorGrad_right q R x₀).aestronglyMeasurable))
    (Eventually.of_forall fun y x hx => ?_)
    ((integrable_indicator_iff measurableSet_ball).2 (integrableOn_const measure_ball_lt_top.ne))
    (Eventually.of_forall fun y x hx => ?_)
  · have h1 := ContinuousLinearMap.integral_comp_comm (innerSL ℝ)
      (integrable_smul_ballCorrectorGrad hd hR hg hrR hx₀r)
    have h2 : (fun y => g y • innerSL ℝ (ballCorrectorGrad d q R x₀ y)) =
        fun y => innerSL ℝ (g y • ballCorrectorGrad d q R x₀ y) := by
      funext y; rw [map_smul]
    rw [h2, h1] at hint
    exact hint
  · -- the bound
    by_cases hy : y ∈ ball q R
    · rw [indicator_of_mem hy, norm_smul, innerSL_apply_norm, Real.norm_eq_abs]
      exact mul_le_mul (hg.bound y)
        (norm_ballCorrectorGrad_le (by omega) hR hrR (hsub hx) (ball_subset_closedBall hy))
        (norm_nonneg _) hg.bound_nonneg
    · rw [indicator_of_notMem hy, hg.support y hy, zero_smul, norm_zero]
  · -- differentiability in `x`
    by_cases hy : y ∈ ball q R
    · have hxB : x ∈ ball q R := by
        have := hsub hx
        rw [mem_closedBall, dist_eq_norm] at this
        rw [mem_ball, dist_eq_norm]; linarith
      exact (hasFDerivAt_ballGreenCorrector hd q R (ballReflectionSq_pos hR hxB hy)).mul_const (g y)
    · simp only [hg.support y hy, mul_zero, zero_smul]
      exact hasFDerivAt_const 0 x

/-- `∇p` is Lipschitz on `B̄_r(q)`, `r < R`. -/
theorem norm_ballCorrectorPotentialGrad_sub_le (hd : 2 ≤ d) {q : Euc d} {R M : ℝ}
    {g : Euc d → ℝ} (hR : 0 < R) (hg : IsBallDensity q R g M) {r : ℝ} (hrR : r < R) {x x' : Euc d}
    (hx : x ∈ closedBall q r) (hx' : x' ∈ closedBall q r) :
    ‖ballCorrectorPotentialGrad d q R g x - ballCorrectorPotentialGrad d q R g x'‖ ≤
      M * volume.real (ball q R) * ((2 * |newtonProfileDeriv d ((R - r) ^ 2)| +
        36 * R ^ 2 * newtonProfileDeriv2 d ((R - r) ^ 2)) * ‖x - x'‖) := by
  set L := (2 * |newtonProfileDeriv d ((R - r) ^ 2)| +
    36 * R ^ 2 * newtonProfileDeriv2 d ((R - r) ^ 2)) * ‖x - x'‖
  unfold ballCorrectorPotentialGrad
  rw [← integral_sub (integrable_smul_ballCorrectorGrad hd hR hg hrR hx)
    (integrable_smul_ballCorrectorGrad hd hR hg hrR hx')]
  have hB : Integrable ((ball q R).indicator fun _ => M * L) :=
    (integrable_indicator_iff measurableSet_ball).2 (integrableOn_const measure_ball_lt_top.ne)
  refine (norm_integral_le_of_norm_le hB (Eventually.of_forall fun y => ?_)).trans (le_of_eq ?_)
  · rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    by_cases hy : y ∈ ball q R
    · rw [indicator_of_mem hy]
      exact mul_le_mul (hg.bound y) (ballCorrectorGrad_lipschitz hd hR hrR hy hx hx')
        (norm_nonneg _) hg.bound_nonneg
    · rw [indicator_of_notMem hy, hg.support y hy, abs_zero, zero_mul]
  · rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul]
    ring

/-- `∇p` is continuous on `B`. -/
theorem continuousOn_ballCorrectorPotentialGrad (hd : 2 ≤ d) {q : Euc d} {R M : ℝ}
    {g : Euc d → ℝ} (hR : 0 < R) (hg : IsBallDensity q R g M) :
    ContinuousOn (ballCorrectorPotentialGrad d q R g) (ball q R) := by
  intro x₀ hx₀
  have hx₀' : ‖x₀ - q‖ < R := by rwa [mem_ball, dist_eq_norm] at hx₀
  set r := (‖x₀ - q‖ + R) / 2 with hr
  have hrR : r < R := by rw [hr]; linarith
  have hball : ball q r ∈ 𝓝 x₀ := isOpen_ball.mem_nhds (by
    rw [mem_ball, dist_eq_norm, hr]; linarith)
  set L := M * volume.real (ball q R) * (2 * |newtonProfileDeriv d ((R - r) ^ 2)| +
    36 * R ^ 2 * newtonProfileDeriv2 d ((R - r) ^ 2))
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ᶠ x in 𝓝 x₀, ‖ballCorrectorPotentialGrad d q R g x -
      ballCorrectorPotentialGrad d q R g x₀‖ ≤ L * ‖x - x₀‖ := by
    filter_upwards [hball] with x hx
    have := norm_ballCorrectorPotentialGrad_sub_le hd hR hg hrR (ball_subset_closedBall hx)
      (ball_subset_closedBall (mem_of_mem_nhds hball))
    simpa [L, mul_assoc] using this
  have hlim : Tendsto (fun x => L * ‖x - x₀‖) (𝓝 x₀) (𝓝 0) := by
    have : Tendsto (fun x => ‖x - x₀‖) (𝓝 x₀) (𝓝 0) := by
      have := ((continuous_id.sub continuous_const).norm.tendsto x₀ (f := fun x : Euc d => ‖x - x₀‖))
      simpa using this
    simpa using this.const_mul L
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound hlim

/-- `p ∈ C¹(B)`. -/
theorem contDiffOn_ballCorrectorPotential (hd : 2 ≤ d) {q : Euc d} {R M : ℝ} {g : Euc d → ℝ}
    (hR : 0 < R) (hg : IsBallDensity q R g M) :
    ContDiffOn ℝ 1 (ballCorrectorPotential d q R g) (ball q R) := by
  intro x hx
  refine (contDiffAt_one_iff.2 ⟨fun x => innerSL ℝ (ballCorrectorPotentialGrad d q R g x), ball q R,
    isOpen_ball.mem_nhds hx, ?_, fun y hy => hasFDerivAt_ballCorrectorPotential hd hR hg hy⟩
    ).contDiffWithinAt
  exact (innerSL ℝ).continuous.comp_continuousOn (continuousOn_ballCorrectorPotentialGrad hd hR hg)

/-- **`p` is weakly harmonic in `B`**: `∫ p Δφ = 0` for `φ ∈ C²_c(B)`. -/
theorem integral_ballCorrectorPotential_mul_laplacian (hd : 2 ≤ d) {q : Euc d} {R M : ℝ}
    {g : Euc d → ℝ} (hR : 0 < R) (hg : IsBallDensity q R g M) {φ : Euc d → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) (hφB : tsupport φ ⊆ ball q R) :
    ∫ x, ballCorrectorPotential d q R g x * Δ φ x = 0 := by
  obtain ⟨r, hrR, hφr⟩ := exists_lt_subset_ball (isClosed_tsupport φ) hφB
  have hΔc : Continuous (Δ φ) := continuous_laplacian hφ
  set C := |newtonProfile d ((R - r) ^ 2)| + |newtonProfile d (5 * R ^ 2)|
  set F : Euc d × Euc d → ℝ := fun p => ballGreenCorrector d q R p.1 p.2 * g p.2 * Δ φ p.1
  have hFm : Measurable F :=
    ((measurable_ballGreenCorrector q R).mul (hg.measurable.comp measurable_snd)).mul
      (hΔc.measurable.comp measurable_fst)
  have hbd : Integrable (fun p : Euc d × Euc d => (C * ‖Δ φ p.1‖) *
      (ball q R).indicator (fun _ => M) p.2) (volume.prod volume) :=
    Integrable.mul_prod ((hΔc.norm.integrable_of_hasCompactSupport
      (hasCompactSupport_laplacian hφc).norm).const_mul C)
      ((integrable_indicator_iff measurableSet_ball).2 (integrableOn_const measure_ball_lt_top.ne))
  have hFint : Integrable F (volume.prod volume) := by
    refine Integrable.mono' hbd hFm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    simp only [F, norm_mul]
    by_cases hx : p.1 ∈ tsupport (Δ φ)
    · have hxr : p.1 ∈ closedBall q r :=
        ball_subset_closedBall (hφr (tsupport_laplacian_subset φ hx))
      by_cases hy : p.2 ∈ ball q R
      · rw [indicator_of_mem hy, Real.norm_eq_abs, Real.norm_eq_abs]
        have h1 := abs_ballGreenCorrector_le hd hR hrR hxr (ball_subset_closedBall hy)
        have h2 := hg.bound p.2
        have : 0 ≤ ‖Δ φ p.1‖ := norm_nonneg _
        calc |ballGreenCorrector d q R p.1 p.2| * |g p.2| * ‖Δ φ p.1‖
            ≤ C * M * ‖Δ φ p.1‖ := by gcongr
          _ = C * ‖Δ φ p.1‖ * M := by ring
      · rw [hg.support p.2 hy, indicator_of_notMem hy]; simp
    · rw [image_eq_zero_of_notMem_tsupport hx]; simp
  have hinner : ∀ y, g y * ∫ x, ballGreenCorrector d q R x y * Δ φ x = 0 := by
    intro y
    by_cases hy : y ∈ ball q R
    · have hH := isHarmonicOn_ballGreenCorrector hd hR hy
      have hG := integral_mul_laplacian_eq_integral_laplacian_mul isOpen_ball hH.1 hφ hφc hφB
      rw [hG]
      have : ∀ x, Δ (fun x => ballGreenCorrector d q R x y) x * φ x = 0 := by
        intro x
        by_cases hx : x ∈ ball q R
        · rw [hH.2 x hx, zero_mul]
        · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφB h)), mul_zero]
      simp [this]
    · rw [hg.support y hy, zero_mul]
  calc ∫ x, ballCorrectorPotential d q R g x * Δ φ x
      = ∫ x, ∫ y, ballGreenCorrector d q R x y * g y * Δ φ x := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [ballCorrectorPotential]
        rw [integral_mul_const]
    _ = ∫ y, ∫ x, ballGreenCorrector d q R x y * g y * Δ φ x :=
        integral_integral_swap (f := fun x y => ballGreenCorrector d q R x y * g y * Δ φ x) hFint
    _ = ∫ y, g y * ∫ x, ballGreenCorrector d q R x y * Δ φ x := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only
        rw [← integral_const_mul]
        congr 1; funext x; ring
    _ = 0 := by simp [hinner]

/-! ### The Green potential `u = ∫_B G_B(·,y) f(y) dy` -/

/-- The Green potential of `f` on the ball `B_R(q)`: `u(x) = ∫_{B_R(q)} G_B(x,y) f(y) dy` (Paper Prop 9.7(b)). -/
noncomputable def ballGreenPotential (d : ℕ) (q : Euc d) (R : ℝ) (f : Euc d → ℝ) (x : Euc d) : ℝ :=
  ∫ y in ball q R, ballGreen d q R x y * f y

/-- On the ball, `u = Γ * (1_B f) - p`. -/
theorem ballGreenPotential_eq (hd : 2 ≤ d) {q : Euc d} {R M : ℝ} {f : Euc d → ℝ} (hR : 0 < R)
    (hf : Measurable f) (hM : ∀ y, |f y| ≤ M) {x : Euc d} (hx : x ∈ ball q R) :
    ballGreenPotential d q R f x = newtonPotential d ((ball q R).indicator f) x -
      ballCorrectorPotential d q R ((ball q R).indicator f) x := by
  have hg := isBallDensity_indicator (q := q) (R := R) hf hM
  have hx' : x ∈ closedBall q ‖x - q‖ := mem_closedBall_self_norm
  have hxR : ‖x - q‖ < R := by rwa [mem_ball, dist_eq_norm] at hx
  unfold ballGreenPotential newtonPotential ballCorrectorPotential
  rw [← integral_sub (integrable_fundamentalSolution_mul hd hg.isBoundedDensity x)
    (integrable_ballGreenCorrector_mul hd hR hg hxR hx'), ← integral_indicator measurableSet_ball]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ ball q R
  · simp only [indicator_of_mem hy, ballGreen]; ring
  · simp [indicator_of_notMem hy]

theorem eventuallyEq_ballGreenPotential (hd : 2 ≤ d) {q : Euc d} {R M : ℝ} {f : Euc d → ℝ}
    (hR : 0 < R) (hf : Measurable f) (hM : ∀ y, |f y| ≤ M) {x : Euc d} (hx : x ∈ ball q R) :
    ballGreenPotential d q R f =ᶠ[𝓝 x] fun z => newtonPotential d ((ball q R).indicator f) z -
      ballCorrectorPotential d q R ((ball q R).indicator f) z := by
  filter_upwards [isOpen_ball.mem_nhds hx] with z hz using ballGreenPotential_eq hd hR hf hM hz

/-- `u ∈ C¹(B)`. -/
theorem contDiffOn_ballGreenPotential (hd : 2 ≤ d) {q : Euc d} {R M : ℝ} {f : Euc d → ℝ}
    (hR : 0 < R) (hf : Measurable f) (hM : ∀ y, |f y| ≤ M) :
    ContDiffOn ℝ 1 (ballGreenPotential d q R f) (ball q R) := by
  have hg := isBallDensity_indicator (q := q) (R := R) hf hM
  refine ContDiffOn.congr ((contDiff_newtonPotential hd hg.isBoundedDensity).contDiffOn.sub
    (contDiffOn_ballCorrectorPotential hd hR hg)) fun x hx => ballGreenPotential_eq hd hR hf hM hx

theorem fderiv_ballGreenPotential (hd : 2 ≤ d) {q : Euc d} {R M : ℝ} {f : Euc d → ℝ}
    (hR : 0 < R) (hf : Measurable f) (hM : ∀ y, |f y| ≤ M) {x : Euc d} (hx : x ∈ ball q R) :
    fderiv ℝ (ballGreenPotential d q R f) x =
      innerSL ℝ (newtonGradient d ((ball q R).indicator f) x -
        ballCorrectorPotentialGrad d q R ((ball q R).indicator f) x) := by
  have hg := isBallDensity_indicator (q := q) (R := R) hf hM
  rw [(eventuallyEq_ballGreenPotential hd hR hf hM hx).fderiv_eq, map_sub]
  exact ((hasFDerivAt_newtonPotential hd hg.isBoundedDensity x).sub
    (hasFDerivAt_ballCorrectorPotential hd hR hg hx)).fderiv

/-- **Paper Prop 9.7(b) for bounded densities (regularity)**: the Green potential of a bounded measurable
`f` on `B_R(q)` is `C^{1,α}_loc(B)` for every `α < 1`. -/
theorem isC1HolderOn_ballGreenPotential (hd : 2 ≤ d) {q : Euc d} {R M : ℝ} {f : Euc d → ℝ}
    (hR : 0 < R) (hf : Measurable f) (hM : ∀ y, |f y| ≤ M) {α : ℝ≥0} (hα : α < 1) :
    IsC1HolderOn (ballGreenPotential d q R f) (ball q R) α := by
  have hg := isBallDensity_indicator (q := q) (R := R) hf hM
  refine ⟨contDiffOn_ballGreenPotential hd hR hf hM, fun K hKB hK => ?_⟩
  obtain ⟨r, hrR, hKr⟩ := exists_lt_subset_ball hK.isClosed hKB
  have hα1 : (α : ℝ) < 1 := by exact_mod_cast hα
  have hM0 : 0 ≤ M := hg.bound_nonneg
  set D := 2 * |r|
  set ρ := 2 * ‖q‖ + |r| + |R|
  set C₁ := M * (5 * D ^ (1 - (α : ℝ)) + ((d : ℝ) + 1) * 2 ^ d *
    ((ρ / 2) ^ (1 - (α : ℝ)) / (1 - (α : ℝ))))
  set C₂ := M * volume.real (ball q R) * (2 * |newtonProfileDeriv d ((R - r) ^ 2)| +
    36 * R ^ 2 * newtonProfileDeriv2 d ((R - r) ^ 2)) * D ^ (1 - (α : ℝ))
  refine ⟨(C₁ + C₂).toNNReal, holderOnWith_of_dist_le fun x hx x' hx' => ?_⟩
  have hxr : x ∈ closedBall q r := ball_subset_closedBall (hKr hx)
  have hx'r : x' ∈ closedBall q r := ball_subset_closedBall (hKr hx')
  have hxB := hKB hx
  have hx'B := hKB hx'
  rw [mem_closedBall, dist_eq_norm] at hxr hx'r
  have hdist : ‖x - x'‖ ≤ D := by
    calc ‖x - x'‖ = ‖(x - q) - (x' - q)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ ‖x - q‖ + ‖x' - q‖ := norm_sub_le _ _
      _ ≤ D := by simp only [D]; linarith [le_abs_self r]
  rw [fderiv_ballGreenPotential hd hR hf hM hxB, fderiv_ballGreenPotential hd hR hf hM hx'B,
    dist_eq_norm, ← map_sub, innerSL_apply_norm, Real.coe_toNNReal', dist_eq_norm]
  have hw := norm_newtonGradient_sub_le_rpow hd hg.isBoundedDensity hα1 (ρ := ρ) (D := D) x x'
    (by
      have : ‖x‖ ≤ ‖q‖ + r := by
        calc ‖x‖ = ‖(x - q) + q‖ := by rw [sub_add_cancel]
          _ ≤ ‖x - q‖ + ‖q‖ := norm_add_le _ _
          _ ≤ ‖q‖ + r := by linarith
      simp only [ρ]; linarith [le_abs_self r, le_abs_self R, norm_nonneg q])
    (by positivity) hdist
  have hp := norm_ballCorrectorPotentialGrad_sub_le hd hR hg hrR
    (by rw [mem_closedBall, dist_eq_norm]; exact hxr) (by rw [mem_closedBall, dist_eq_norm]; exact hx'r)
  have hpα : ‖x - x'‖ ≤ D ^ (1 - (α : ℝ)) * ‖x - x'‖ ^ (α : ℝ) := by
    rcases eq_or_lt_of_le (norm_nonneg (x - x')) with h0 | h0
    · rw [← h0]; positivity
    have e2 : ‖x - x'‖ = ‖x - x'‖ ^ (α : ℝ) * ‖x - x'‖ ^ (1 - (α : ℝ)) := by
      rw [← Real.rpow_add h0, show (α : ℝ) + (1 - α) = 1 by ring, Real.rpow_one]
    have : ‖x - x'‖ ^ (1 - (α : ℝ)) ≤ D ^ (1 - (α : ℝ)) :=
      Real.rpow_le_rpow (norm_nonneg _) hdist (by linarith)
    have hpos : 0 ≤ ‖x - x'‖ ^ (α : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
    nlinarith
  have hL : 0 ≤ M * volume.real (ball q R) * (2 * |newtonProfileDeriv d ((R - r) ^ 2)| +
      36 * R ^ 2 * newtonProfileDeriv2 d ((R - r) ^ 2)) := by
    have : 0 < (R - r) ^ 2 := by have : 0 < R - r := by linarith
                                 positivity
    have := newtonProfileDeriv2_pos (d := d) (by omega) this
    have : 0 ≤ volume.real (ball q R) := measureReal_nonneg
    positivity
  calc ‖(newtonGradient d ((ball q R).indicator f) x -
        ballCorrectorPotentialGrad d q R ((ball q R).indicator f) x) -
      (newtonGradient d ((ball q R).indicator f) x' -
        ballCorrectorPotentialGrad d q R ((ball q R).indicator f) x')‖
      ≤ ‖newtonGradient d ((ball q R).indicator f) x - newtonGradient d ((ball q R).indicator f) x'‖ +
        ‖ballCorrectorPotentialGrad d q R ((ball q R).indicator f) x -
          ballCorrectorPotentialGrad d q R ((ball q R).indicator f) x'‖ := by
        rw [sub_sub_sub_comm]; exact norm_sub_le _ _
    _ ≤ C₁ * ‖x - x'‖ ^ (α : ℝ) + C₂ * ‖x - x'‖ ^ (α : ℝ) := by
        refine add_le_add hw (hp.trans ?_)
        simp only [C₂]
        calc M * volume.real (ball q R) * ((2 * |newtonProfileDeriv d ((R - r) ^ 2)| +
              36 * R ^ 2 * newtonProfileDeriv2 d ((R - r) ^ 2)) * ‖x - x'‖)
            = (M * volume.real (ball q R) * (2 * |newtonProfileDeriv d ((R - r) ^ 2)| +
              36 * R ^ 2 * newtonProfileDeriv2 d ((R - r) ^ 2))) * ‖x - x'‖ := by ring
          _ ≤ (M * volume.real (ball q R) * (2 * |newtonProfileDeriv d ((R - r) ^ 2)| +
              36 * R ^ 2 * newtonProfileDeriv2 d ((R - r) ^ 2))) *
              (D ^ (1 - (α : ℝ)) * ‖x - x'‖ ^ (α : ℝ)) := mul_le_mul_of_nonneg_left hpα hL
          _ = _ := by ring
    _ = (C₁ + C₂) * ‖x - x'‖ ^ (α : ℝ) := by ring
    _ ≤ max (C₁ + C₂) 0 * ‖x - x'‖ ^ (α : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _)

/-- **Paper Prop 9.7(b) for bounded densities (equation)**: `-Δu = f` in `𝒟'(B)`, i.e.
`∫ u (-Δφ) = ∫ f φ` for `φ ∈ C²_c(B)`. -/
theorem integral_ballGreenPotential_mul_neg_laplacian (hd : 2 ≤ d) {q : Euc d} {R M : ℝ}
    {f : Euc d → ℝ} (hR : 0 < R) (hf : Measurable f) (hM : ∀ y, |f y| ≤ M) {φ : Euc d → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) (hφB : tsupport φ ⊆ ball q R) :
    ∫ x, ballGreenPotential d q R f x * -Δ φ x = ∫ x, f x * φ x := by
  have hg := isBallDensity_indicator (q := q) (R := R) hf hM
  set g := (ball q R).indicator f
  have hΔc : Continuous (Δ φ) := continuous_laplacian hφ
  have hΔs : HasCompactSupport (Δ φ) := hasCompactSupport_laplacian hφc
  have hsub : tsupport (Δ φ) ⊆ ball q R := (tsupport_laplacian_subset φ).trans hφB
  -- integrability of the two pieces
  have hw : Integrable fun x => newtonPotential d g x * -Δ φ x :=
    ((contDiff_newtonPotential hd hg.isBoundedDensity).continuous.mul hΔc.neg
      ).integrable_of_hasCompactSupport hΔs.neg.mul_left
  have hp : Integrable fun x => ballCorrectorPotential d q R g x * -Δ φ x := by
    have hcont : ContinuousOn (fun x => ballCorrectorPotential d q R g x * -Δ φ x) (tsupport (Δ φ)) :=
      ((contDiffOn_ballCorrectorPotential hd hR hg).continuousOn.mono hsub).mul hΔc.neg.continuousOn
    refine (hcont.integrableOn_compact hΔs.isCompact).integrable_of_forall_notMem_eq_zero
      fun x hx => ?_
    rw [image_eq_zero_of_notMem_tsupport hx, neg_zero, mul_zero]
  have hpz : ∫ x, ballCorrectorPotential d q R g x * -Δ φ x = 0 := by
    simp_rw [mul_neg, integral_neg, integral_ballCorrectorPotential_mul_laplacian hd hR hg hφ hφc hφB,
      neg_zero]
  calc ∫ x, ballGreenPotential d q R f x * -Δ φ x
      = ∫ x, (newtonPotential d g x * -Δ φ x - ballCorrectorPotential d q R g x * -Δ φ x) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ ball q R
        · simp only; rw [ballGreenPotential_eq hd hR hf hM hx]; ring
        · have : x ∉ tsupport (Δ φ) := fun h => hx (hsub h)
          simp [image_eq_zero_of_notMem_tsupport this]
    _ = ∫ x, g x * φ x := by
        rw [integral_sub hw hp, hpz, sub_zero,
          integral_newtonPotential_mul_neg_laplacian hd hg.isBoundedDensity hφ hφc]
    _ = ∫ x, f x * φ x := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ ball q R
        · simp [g, indicator_of_mem hx]
        · have : x ∉ tsupport φ := fun h => hx (hφB h)
          simp [image_eq_zero_of_notMem_tsupport this]

/-- **Paper Prop 9.7(b) for bounded densities, in the anchor form**: the Green potential is a weak
solution of `-Δu = f` in `B_R(q)` (`μ = 0`, `ν₁ = f⁺ dx`, `ν₂ = f⁻ dx`). -/
theorem isWeakSolution_ballGreenPotential (hd : 2 ≤ d) {q : Euc d} {R M : ℝ} {f : Euc d → ℝ}
    (hR : 0 < R) (hf : Measurable f) (hM : ∀ y, |f y| ≤ M) :
    IsWeakSolution (ball q R) 0 (posPartDensity f) (negPartDensity f) (ballGreenPotential d q R f) :=
  isWeakSolution_of_integral_eq isOpen_ball (contDiffOn_ballGreenPotential hd hR hf hM) hf hM
    fun φ hφ hφc hφB => integral_ballGreenPotential_mul_neg_laplacian hd hR hf hM
      (hφ.of_le (by simp)) hφc hφB

/-! ### Green's representation for `C²_c(B)` -/

/-- **Green's representation on the ball** (M6): for `v ∈ C²_c(ℝ^d)` supported in `B = B_R(q)` and
`x ∈ B`, `v(x) = ∫_B G_B(x,y) (-Δv)(y) dy`. (The general `C²(B̄)` representation with a boundary term
needs surface measures; it is not used by §§1–7.) -/
theorem integral_ballGreen_mul_neg_laplacian (hd : 2 ≤ d) {q : Euc d} {R : ℝ} (hR : 0 < R)
    {v : Euc d → ℝ} (hv : ContDiff ℝ 2 v) (hvc : HasCompactSupport v) (hvB : tsupport v ⊆ ball q R)
    {x : Euc d} (hx : x ∈ ball q R) :
    ∫ y in ball q R, ballGreen d q R x y * -Δ v y = v x := by
  have hΔc : Continuous (Δ v) := continuous_laplacian hv
  have hΔs : HasCompactSupport (Δ v) := hasCompactSupport_laplacian hvc
  have hsub : tsupport (Δ v) ⊆ ball q R := (tsupport_laplacian_subset v).trans hvB
  obtain ⟨M, hM⟩ := hΔc.bounded_above_of_compact_support hΔs
  obtain ⟨R₀, hR₀⟩ := hΔs.isCompact.isBounded.subset_ball 0
  have hdens : IsBoundedDensity (fun y => -Δ v y) M R₀ := by
    refine ⟨hΔc.measurable.neg, fun y => by rw [abs_neg]; exact (Real.norm_eq_abs _ ▸ hM y), ?_⟩
    intro y hy
    exact hR₀ (subset_tsupport _ (by simpa using hy))
  have hball : IsBallDensity q R (fun y => -Δ v y) M := by
    refine ⟨hΔc.measurable.neg, hdens.bound, fun y hy => ?_⟩
    have : y ∉ tsupport (Δ v) := fun h => hy (hsub h)
    simp [image_eq_zero_of_notMem_tsupport this]
  have hxR : ‖x - q‖ < R := by rwa [mem_ball, dist_eq_norm] at hx
  have h1 : Integrable fun y => fundamentalSolution d (x - y) * -Δ v y :=
    integrable_fundamentalSolution_mul hd hdens x
  have h2 : Integrable fun y => ballGreenCorrector d q R x y * -Δ v y :=
    integrable_ballGreenCorrector_mul hd hR hball hxR mem_closedBall_self_norm
  -- the corrector term vanishes: `y ↦ H(x,y)` is harmonic in `B`
  have hH : IsHarmonicOn (fun y => ballGreenCorrector d q R x y) (ball q R) := by
    have := isHarmonicOn_ballGreenCorrector hd hR hx (d := d) (q := q)
    have heq : (fun y => ballGreenCorrector d q R x y) = fun y => ballGreenCorrector d q R y x := by
      funext y; simp [ballGreenCorrector, ballReflectionSq_symm]
    rw [heq]; exact this
  have hzero : ∫ y, ballGreenCorrector d q R x y * -Δ v y = 0 := by
    have hG := integral_mul_laplacian_eq_integral_laplacian_mul isOpen_ball hH.1 hv hvc hvB
    simp_rw [mul_neg, integral_neg, hG]
    have : ∀ y, Δ (fun y => ballGreenCorrector d q R x y) y * v y = 0 := by
      intro y
      by_cases hy : y ∈ ball q R
      · rw [hH.2 y hy, zero_mul]
      · rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hvB h)), mul_zero]
    simp [this]
  rw [← integral_indicator measurableSet_ball]
  calc ∫ y, (ball q R).indicator (fun y => ballGreen d q R x y * -Δ v y) y
      = ∫ y, (fundamentalSolution d (x - y) * -Δ v y - ballGreenCorrector d q R x y * -Δ v y) := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        by_cases hy : y ∈ ball q R
        · simp only [indicator_of_mem hy, ballGreen]; ring
        · have : y ∉ tsupport (Δ v) := fun h => hy (hsub h)
          simp [indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport this]
    _ = v x := by
        rw [integral_sub h1 h2, hzero, sub_zero,
          integral_fundamentalSolution_sub_mul_neg_laplacian hd hv hvc x]

end ParameterizedWalk
