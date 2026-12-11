import ParameterizedWalk.Analysis.MeasureBallPotential
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# The Green operator `f ↦ G_B[fμ]` of a ball is compact on `C(B̄)` (Paper Lemma 9.10, Step 2)

Blueprint W5, Lemma 9.10, Step 2 (existence by the Fredholm alternative). For a ball `B = B_R(q)` and a measure `μ ≥ 0`
whose restriction to `B` satisfies (9.1), the operator

`(𝒦f)(x) = G_B[fμ](x) = ∫_B G_B(x,y) f(y) dμ(y)`, `x ∈ B̄`,

maps `C(B̄)` (here: bounded continuous functions on the compact `B̄`) to itself and is compact. The blueprint proves
equicontinuity from gradient bounds of the harmonic part; here it follows from the continuity of `x ↦ G_B(x,·)` from `B̄`
into `L¹(μ|_B)` (`tendsto_integral_abs_ballGreen_sub`), a Scheffé-type argument: `G_B ≥ 0`, `G_B(x,y) → G_B(x₀,y)` for
`y ≠ x₀`, and `∫ G_B(x,·) dμ → ∫ G_B(x₀,·) dμ` (Lemma 9.9, `continuousOn_measureBallGreenPotential`).

* `continuousAt_ballGreen_left`: `x ↦ G_B(x,y)` is continuous at `x₀ ∈ B̄`, for `y ∈ B`, `y ≠ x₀`;
* `tendsto_integral_abs_ballGreen_sub`: `∫_B |G_B(x,·) - G_B(x₀,·)| dμ → 0` as `x → x₀` in `B̄`;
* `ballGreenMul`: `G_B[fμ]` for a function `f` on `ℝ^d`;
* `extendBall`, `ballGreenOperator`: the operator `𝒦` on `B̄ →ᵇ ℝ`, as a continuous linear map;
* `isCompactOperator_ballGreenOperator`: `𝒦` is compact (Arzelà–Ascoli).
-/

open MeasureTheory Filter Set Metric Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian BoundedContinuousFunction

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-! ### Continuity of the kernel in the first variable -/

/-- `x ↦ G_B(x,y)` is continuous at `x₀ ∈ B̄`, for `y ∈ B` with `y ≠ x₀`. -/
theorem continuousAt_ballGreen_left (hd : 2 ≤ d) {q x₀ y : Euc d} {R : ℝ} (hR : 0 < R)
    (hx₀ : x₀ ∈ closedBall q R) (hy : y ∈ ball q R) (hne : x₀ ≠ y) :
    ContinuousAt (fun x => ballGreen d q R x y) x₀ := by
  have h1 : ContinuousAt (fun x => fundamentalSolution d (x - y)) x₀ :=
    (contDiffAt_fundamentalSolution_sub hd (n := 0) y hne).continuousAt
  have hb : 0 < ballReflectionSq q R x₀ y := by
    have h₁ : 0 < ‖x₀ - y‖ ^ 2 := by
      have : 0 < ‖x₀ - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      positivity
    have h₂ : 0 ≤ (R ^ 2 - ‖x₀ - q‖ ^ 2) * (R ^ 2 - ‖y - q‖ ^ 2) / R ^ 2 :=
      div_nonneg (mul_nonneg (sq_sub_norm_sq_nonneg hR.le hx₀) (sq_sub_norm_sq_pos hy).le) (sq_nonneg R)
    unfold ballReflectionSq
    linarith
  have hcont : Continuous fun x => ballReflectionSq q R x y := by
    unfold ballReflectionSq
    fun_prop
  have h2 : ContinuousAt (fun x => ballGreenCorrector d q R x y) x₀ :=
    ContinuousAt.comp (g := newtonProfile d) (f := fun x => ballReflectionSq q R x y)
      (continuousAt_newtonProfile hd hb) hcont.continuousAt
  exact h1.sub h2

lemma measurable_ballGreen_left_right (q : Euc d) (R : ℝ) (x : Euc d) :
    Measurable fun y => ballGreen d q R x y :=
  (measurable_fundamentalSolution.comp (measurable_const.sub measurable_id)).sub
    (measurable_ballGreenCorrector_right q R x)

section Kernel

variable {μ : Measure (Euc d)} {q : Euc d} {R δ A : ℝ}

/-- **Continuity of `x ↦ G_B(x,·)` in `L¹(μ|_B)` on `B̄`.** -/
theorem tendsto_integral_abs_ballGreen_sub (hd : 2 ≤ d) (hR : 0 < R) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hA : 0 ≤ A)
    (hμ : HasDecayBound (μ.restrict (ball q R)) δ A) {x₀ : Euc d} (hx₀ : x₀ ∈ closedBall q R) :
    Tendsto (fun x => ∫ y in ball q R, |ballGreen d q R x y - ballGreen d q R x₀ y| ∂μ)
      (𝓝[closedBall q R] x₀) (𝓝 0) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set l := 𝓝[closedBall q R] x₀ with hl
  have hmem : ∀ᶠ x in l, x ∈ closedBall q R := self_mem_nhdsWithin
  have hint : ∀ x ∈ closedBall q R, IntegrableOn (fun y => ballGreen d q R x y) (ball q R) μ := fun x hx =>
    integrableOn_ballGreen hd hR hδ1 hA hμ hx
  have hnn : ∀ x ∈ closedBall q R, ∀ᵐ y ∂(μ.restrict (ball q R)), 0 ≤ ballGreen d q R x y := fun x hx =>
    (ae_ballGreen_bound hd hR hδ1 hμ hx).mono fun _ h => h.1
  -- the integrals converge (Lemma 9.9)
  have hpot : Tendsto (fun x => measureBallGreenPotential d q R μ x) l
      (𝓝 (measureBallGreenPotential d q R μ x₀)) :=
    continuousOn_measureBallGreenPotential hd hR hδ0 hδ1 hA hμ x₀ hx₀
  -- the negative parts converge to `0`, by dominated convergence
  have hatom : μ.restrict (ball q R) {x₀} = 0 := hμ.measure_singleton (by linarith) x₀
  have hne : ∀ᵐ y ∂(μ.restrict (ball q R)), y ≠ x₀ := by
    rw [ae_iff]
    simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]
    exact hatom
  have hneg : Tendsto (fun x => ∫ y in ball q R, max (ballGreen d q R x₀ y - ballGreen d q R x y) 0 ∂μ) l
      (𝓝 (∫ y in ball q R, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => ballGreen d q R x₀ y) ?_ ?_ (hint x₀ hx₀) ?_
    · exact Eventually.of_forall fun x =>
        (((measurable_ballGreen_left_right q R x₀).sub (measurable_ballGreen_left_right q R x)).max
          measurable_const).aestronglyMeasurable
    · filter_upwards [hmem] with x hx
      filter_upwards [hnn x hx, hnn x₀ hx₀] with y hy hy₀
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith) hy₀
    · filter_upwards [ae_restrict_mem measurableSet_ball, hne] with y hy hyx
      have hc := continuousAt_ballGreen_left hd hR hx₀ hy (Ne.symm hyx)
      have : Tendsto (fun x => max (ballGreen d q R x₀ y - ballGreen d q R x y) 0) l
          (𝓝 (max (ballGreen d q R x₀ y - ballGreen d q R x₀ y) 0)) :=
        ((tendsto_const_nhds.sub (hc.tendsto.mono_left nhdsWithin_le_nhds)).max tendsto_const_nhds)
      simpa using this
  rw [integral_zero] at hneg
  -- `|a - b| = (a - b) + 2 max(b - a, 0)`
  have hsplit : ∀ᶠ x in l, ∫ y in ball q R, |ballGreen d q R x y - ballGreen d q R x₀ y| ∂μ =
      (measureBallGreenPotential d q R μ x - measureBallGreenPotential d q R μ x₀) +
        2 * ∫ y in ball q R, max (ballGreen d q R x₀ y - ballGreen d q R x y) 0 ∂μ := by
    filter_upwards [hmem] with x hx
    have hi := hint x hx
    have hi₀ := hint x₀ hx₀
    have hmax : IntegrableOn (fun y => max (ballGreen d q R x₀ y - ballGreen d q R x y) 0) (ball q R) μ :=
      (hi₀.sub hi).pos_part
    have heq : (fun y => |ballGreen d q R x y - ballGreen d q R x₀ y|) =
        fun y => (ballGreen d q R x y - ballGreen d q R x₀ y) +
          2 * max (ballGreen d q R x₀ y - ballGreen d q R x y) 0 := by
      funext y
      rcases le_total (ballGreen d q R x₀ y) (ballGreen d q R x y) with h | h
      · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
        ring
      · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]
        ring
    have h1 : IntegrableOn (fun y => ballGreen d q R x y - ballGreen d q R x₀ y) (ball q R) μ := hi.sub hi₀
    have h2 : IntegrableOn (fun y => 2 * max (ballGreen d q R x₀ y - ballGreen d q R x y) 0) (ball q R) μ :=
      hmax.const_mul 2
    rw [heq, integral_add h1 h2, integral_sub hi hi₀, integral_const_mul,
      measureBallGreenPotential, measureBallGreenPotential]
  have hlim : Tendsto (fun x => (measureBallGreenPotential d q R μ x - measureBallGreenPotential d q R μ x₀) +
      2 * ∫ y in ball q R, max (ballGreen d q R x₀ y - ballGreen d q R x y) 0 ∂μ) l (𝓝 ((0 : ℝ) + 2 * 0)) := by
    refine Tendsto.add ?_ (hneg.const_mul 2)
    simpa using hpot.sub_const (measureBallGreenPotential d q R μ x₀)
  rw [show (0 : ℝ) + 2 * 0 = 0 by ring] at hlim
  exact hlim.congr' (hsplit.mono fun x hx => hx.symm)

end Kernel

/-! ### The Green operator on functions -/

/-- `G_B[fμ](x) = ∫_B G_B(x,y) f(y) dμ(y)`: the operator `𝒦` of Paper Lemma 9.10, Step 2, on functions. -/
noncomputable def ballGreenMul (d : ℕ) (q : Euc d) (R : ℝ) (μ : Measure (Euc d)) (f : Euc d → ℝ) (x : Euc d) : ℝ :=
  ∫ y in ball q R, ballGreen d q R x y * f y ∂μ

section GreenMul

variable {μ : Measure (Euc d)} {q : Euc d} {R δ A : ℝ} {f g : Euc d → ℝ} {M : ℝ}

lemma integrableOn_ballGreen_mul (hd : 2 ≤ d) (hR : 0 < R) (hδ1 : δ < 1) (hA : 0 ≤ A)
    (hμ : HasDecayBound (μ.restrict (ball q R)) δ A) (hf : AEStronglyMeasurable f (μ.restrict (ball q R)))
    (hM : ∀ y, |f y| ≤ M) {x : Euc d} (hx : x ∈ closedBall q R) :
    IntegrableOn (fun y => ballGreen d q R x y * f y) (ball q R) μ :=
  (integrableOn_ballGreen hd hR hδ1 hA hμ hx).mul_bdd hf
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hM y)

/-- `|G_B[fμ](x) - G_B[fμ](x₀)| ≤ M ∫_B |G_B(x,·) - G_B(x₀,·)| dμ` for `|f| ≤ M`. -/
lemma abs_ballGreenMul_sub_le (hd : 2 ≤ d) (hR : 0 < R) (hδ1 : δ < 1) (hA : 0 ≤ A)
    (hμ : HasDecayBound (μ.restrict (ball q R)) δ A) (hf : AEStronglyMeasurable f (μ.restrict (ball q R)))
    (hM : ∀ y, |f y| ≤ M) {x x₀ : Euc d} (hx : x ∈ closedBall q R) (hx₀ : x₀ ∈ closedBall q R) :
    |ballGreenMul d q R μ f x - ballGreenMul d q R μ f x₀| ≤
      M * ∫ y in ball q R, |ballGreen d q R x y - ballGreen d q R x₀ y| ∂μ := by
  have hi := integrableOn_ballGreen_mul hd hR hδ1 hA hμ hf hM hx
  have hi₀ := integrableOn_ballGreen_mul hd hR hδ1 hA hμ hf hM hx₀
  have hG : IntegrableOn (fun y => |ballGreen d q R x y - ballGreen d q R x₀ y|) (ball q R) μ :=
    ((integrableOn_ballGreen hd hR hδ1 hA hμ hx).sub (integrableOn_ballGreen hd hR hδ1 hA hμ hx₀)).abs
  rw [ballGreenMul, ballGreenMul, ← integral_sub hi hi₀, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hG.const_mul M) (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, ← sub_mul, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM y) (abs_nonneg _)

/-- `G_B[fμ]` is continuous on `B̄`, for bounded measurable `f`. -/
theorem continuousOn_ballGreenMul (hd : 2 ≤ d) (hR : 0 < R) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hA : 0 ≤ A)
    (hμ : HasDecayBound (μ.restrict (ball q R)) δ A) (hf : AEStronglyMeasurable f (μ.restrict (ball q R)))
    (hM : ∀ y, |f y| ≤ M) : ContinuousOn (ballGreenMul d q R μ f) (closedBall q R) := by
  intro x₀ hx₀
  have hL := (tendsto_integral_abs_ballGreen_sub hd hR hδ0 hδ1 hA hμ hx₀).const_mul M
  rw [mul_zero] at hL
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun x => dist_nonneg) ?_ hL
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Real.dist_eq]
  exact abs_ballGreenMul_sub_le hd hR hδ1 hA hμ hf hM hx hx₀

/-- `|G_B[fμ](x)| ≤ M G_B[μ](x)` for `|f| ≤ M`. -/
theorem abs_ballGreenMul_le (hd : 2 ≤ d) (hR : 0 < R) (hδ1 : δ < 1) (hA : 0 ≤ A)
    (hμ : HasDecayBound (μ.restrict (ball q R)) δ A) (hM : ∀ y, |f y| ≤ M) {x : Euc d} (hx : x ∈ closedBall q R) :
    |ballGreenMul d q R μ f x| ≤ M * measureBallGreenPotential d q R μ x := by
  rw [ballGreenMul, measureBallGreenPotential, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((integrableOn_ballGreen hd hR hδ1 hA hμ hx).const_mul M) ?_
  filter_upwards [ae_ballGreen_bound hd hR hδ1 hμ hx] with y hy
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hy.1, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM y) hy.1

/-- `G_B[fμ] = 0` on the sphere. -/
theorem ballGreenMul_eq_zero_of_mem_sphere {x : Euc d} (hx : x ∈ sphere q R) : ballGreenMul d q R μ f x = 0 := by
  simp [ballGreenMul, ballGreen_eq_zero_of_mem_sphere hx]

theorem ballGreenMul_add (hd : 2 ≤ d) (hR : 0 < R) (hδ1 : δ < 1) (hA : 0 ≤ A)
    (hμ : HasDecayBound (μ.restrict (ball q R)) δ A) (hf : AEStronglyMeasurable f (μ.restrict (ball q R)))
    (hfM : ∀ y, |f y| ≤ M) {N : ℝ} (hg : AEStronglyMeasurable g (μ.restrict (ball q R))) (hgN : ∀ y, |g y| ≤ N)
    {x : Euc d} (hx : x ∈ closedBall q R) :
    ballGreenMul d q R μ (fun y => f y + g y) x = ballGreenMul d q R μ f x + ballGreenMul d q R μ g x := by
  rw [ballGreenMul, ballGreenMul, ballGreenMul, ← integral_add (integrableOn_ballGreen_mul hd hR hδ1 hA hμ hf hfM hx)
    (integrableOn_ballGreen_mul hd hR hδ1 hA hμ hg hgN hx)]
  simp only [mul_add]

theorem ballGreenMul_const_mul (c : ℝ) (x : Euc d) :
    ballGreenMul d q R μ (fun y => c * f y) x = c * ballGreenMul d q R μ f x := by
  rw [ballGreenMul, ballGreenMul, ← integral_const_mul]
  simp only [mul_left_comm]

/-- For a bounded nonnegative density, `G_B[fμ]` is the Green potential of the measure `(μ|_B).withDensity f`. -/
lemma ballGreenMul_eq_measureBallGreenPotential {f : Euc d → ℝ} (hf : Measurable f) (hf0 : ∀ y, 0 ≤ f y)
    (x : Euc d) :
    ballGreenMul d q R μ f x =
      measureBallGreenPotential d q R ((μ.restrict (ball q R)).withDensity fun y => ENNReal.ofReal (f y)) x := by
  rw [ballGreenMul, measureBallGreenPotential, restrict_withDensity measurableSet_ball, Measure.restrict_restrict
    measurableSet_ball, inter_self, integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (hf0 y)]
  ring

/-- `∫ φ d((μ|_B).withDensity f) = ∫_B φ f dμ` for a nonnegative density. -/
lemma integral_withDensity_restrict_ball {f : Euc d → ℝ} (hf : Measurable f) (hf0 : ∀ y, 0 ≤ f y) (φ : Euc d → ℝ) :
    ∫ y, φ y ∂((μ.restrict (ball q R)).withDensity fun y => ENNReal.ofReal (f y)) = ∫ y in ball q R, φ y * f y ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (hf0 y)]
  ring

/-- **Paper Prop 9.7(b) for `fμ`**: `-Δ G_B[fμ] = fμ` in `𝒟'(B)`, for bounded measurable (signed) `f`. -/
theorem integral_ballGreenMul_mul_neg_laplacian (hd : 2 ≤ d) (hR : 0 < R) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hA : 0 ≤ A)
    (hμ : HasDecayBound (μ.restrict (ball q R)) δ A) (hf : Measurable f) (hM : ∀ y, |f y| ≤ M)
    {φ : Euc d → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) (hφB : tsupport φ ⊆ ball q R) :
    ∫ x, ballGreenMul d q R μ f x * -Δ φ x = ∫ y in ball q R, φ y * f y ∂μ := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hfin : IsFiniteMeasure (μ.restrict (ball q R)) := (isDecayMeasure_restrict_ball hμ hA).isFiniteMeasure
  set fp : Euc d → ℝ := fun y => max (f y) 0 with hfp
  set fn : Euc d → ℝ := fun y => max (-f y) 0 with hfn
  have hfpm : Measurable fp := hf.max measurable_const
  have hfnm : Measurable fn := hf.neg.max measurable_const
  have hfp0 : ∀ y, 0 ≤ fp y := fun y => le_max_right _ _
  have hfn0 : ∀ y, 0 ≤ fn y := fun y => le_max_right _ _
  have hfpM : ∀ y, |fp y| ≤ M := fun y => by
    rw [abs_of_nonneg (hfp0 y)]
    exact max_le ((le_abs_self _).trans (hM y)) hM0
  have hfnM : ∀ y, |fn y| ≤ M := fun y => by
    rw [abs_of_nonneg (hfn0 y)]
    exact max_le ((neg_le_abs _).trans (hM y)) hM0
  have hsplit : ∀ y, f y = fp y - fn y := fun y => by
    simp only [hfp, hfn]
    rcases le_total 0 (f y) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]
      ring
    · rw [max_eq_right h, max_eq_left (by linarith)]
      ring
  set σp := (μ.restrict (ball q R)).withDensity fun y => ENNReal.ofReal (fp y) with hσp
  set σn := (μ.restrict (ball q R)).withDensity fun y => ENNReal.ofReal (fn y) with hσn
  have hdecay : ∀ {h : Euc d → ℝ}, (∀ y, 0 ≤ h y) → (∀ y, |h y| ≤ M) →
      HasDecayBound (((μ.restrict (ball q R)).withDensity fun y => ENNReal.ofReal (h y)).restrict (ball q R)) δ
        (M * A) := fun h0 hM' =>
    (hμ.withDensity hM0 fun y => ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hM' y))).restrict _
  have hMA : 0 ≤ M * A := mul_nonneg hM0 hA
  have hΔc : Continuous fun x => -Δ φ x := (continuous_laplacian hφ).neg
  have hΔcs : HasCompactSupport fun x => -Δ φ x := (hasCompactSupport_laplacian hφc).neg
  have hΔB : tsupport (fun x => -Δ φ x) ⊆ ball q R :=
    (tsupport_neg (Δ φ)).subset.trans ((tsupport_laplacian_subset φ).trans hφB)
  have hcontp : ContinuousOn (measureBallGreenPotential d q R σp) (ball q R) :=
    (continuousOn_measureBallGreenPotential hd hR hδ0 hδ1 hMA (hdecay hfp0 hfpM)).mono ball_subset_closedBall
  have hcontn : ContinuousOn (measureBallGreenPotential d q R σn) (ball q R) :=
    (continuousOn_measureBallGreenPotential hd hR hδ0 hδ1 hMA (hdecay hfn0 hfnM)).mono ball_subset_closedBall
  have hip := integrable_mul_of_continuousOn isOpen_ball hcontp hΔc hΔcs hΔB
  have hin := integrable_mul_of_continuousOn isOpen_ball hcontn hΔc hΔcs hΔB
  have hpt : (fun x => ballGreenMul d q R μ f x * -Δ φ x) =
      fun x => measureBallGreenPotential d q R σp x * -Δ φ x - measureBallGreenPotential d q R σn x * -Δ φ x := by
    funext x
    by_cases hx : x ∈ ball q R
    · have hxc : x ∈ closedBall q R := ball_subset_closedBall hx
      have hfeq : ballGreenMul d q R μ f x = ballGreenMul d q R μ fp x - ballGreenMul d q R μ fn x := by
        rw [ballGreenMul, ballGreenMul, ballGreenMul,
          ← integral_sub (integrableOn_ballGreen_mul hd hR hδ1 hA hμ hfpm.aestronglyMeasurable hfpM hxc)
            (integrableOn_ballGreen_mul hd hR hδ1 hA hμ hfnm.aestronglyMeasurable hfnM hxc)]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only
        rw [hsplit y]
        ring
      rw [hfeq, ballGreenMul_eq_measureBallGreenPotential hfpm hfp0, ballGreenMul_eq_measureBallGreenPotential hfnm hfn0]
      ring
    · have h0 : Δ φ x = 0 := laplacian_eq_zero_of_notMem_tsupport (fun h => hx (hφB h))
      simp [h0]
  rw [hpt, integral_sub hip hin,
    integral_measureBallGreenPotential_mul_neg_laplacian hd hR hδ0 hδ1 hMA (hdecay hfp0 hfpM) hφ hφc hφB,
    integral_measureBallGreenPotential_mul_neg_laplacian hd hR hδ0 hδ1 hMA (hdecay hfn0 hfnM) hφ hφc hφB,
    integral_withDensity_restrict_ball hfpm hfp0, integral_withDensity_restrict_ball hfnm hfn0]
  have hφb : ∃ C, ∀ y, ‖φ y‖ ≤ C := hφ.continuous.bounded_above_of_compact_support hφc
  obtain ⟨Cφ, hCφ⟩ := hφb
  have hjp : IntegrableOn (fun y => φ y * fp y) (ball q R) μ :=
    Integrable.of_bound (C := Cφ * M) (hφ.continuous.measurable.mul hfpm).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [norm_mul]
        exact mul_le_mul (hCφ y) (by rw [Real.norm_eq_abs]; exact hfpM y) (norm_nonneg _)
          ((norm_nonneg _).trans (hCφ y)))
  have hjn : IntegrableOn (fun y => φ y * fn y) (ball q R) μ :=
    Integrable.of_bound (C := Cφ * M) (hφ.continuous.measurable.mul hfnm).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [norm_mul]
        exact mul_le_mul (hCφ y) (by rw [Real.norm_eq_abs]; exact hfnM y) (norm_nonneg _)
          ((norm_nonneg _).trans (hCφ y)))
  rw [← integral_sub hjp hjn]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [hsplit y]
  ring

end GreenMul

/-! ### The operator on `C(B̄)` -/

section Operator

variable {q : Euc d} {R : ℝ}

open Classical in
/-- The extension by `0` of a function on `B̄`. -/
noncomputable def extendBall (q : Euc d) (R : ℝ) (f : closedBall q R → ℝ) (y : Euc d) : ℝ :=
  if h : y ∈ closedBall q R then f ⟨y, h⟩ else 0

lemma extendBall_of_mem {f : closedBall q R → ℝ} {y : Euc d} (h : y ∈ closedBall q R) :
    extendBall q R f y = f ⟨y, h⟩ := by
  classical
  simp [extendBall, h]

lemma extendBall_of_notMem {f : closedBall q R → ℝ} {y : Euc d} (h : y ∉ closedBall q R) :
    extendBall q R f y = 0 := by
  classical
  simp [extendBall, h]

@[simp] lemma extendBall_coe (f : closedBall q R → ℝ) (x : closedBall q R) : extendBall q R f x = f x :=
  extendBall_of_mem x.2

lemma measurable_extendBall {f : closedBall q R → ℝ} (hf : Continuous f) : Measurable (extendBall q R f) := by
  classical
  exact Measurable.dite hf.measurable measurable_const isClosed_closedBall.measurableSet

lemma continuousOn_extendBall {f : closedBall q R → ℝ} (hf : Continuous f) :
    ContinuousOn (extendBall q R f) (closedBall q R) := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert hf using 1
  funext x
  exact extendBall_coe f x

lemma abs_extendBall_le (f : closedBall q R →ᵇ ℝ) (y : Euc d) : |extendBall q R f y| ≤ ‖f‖ := by
  by_cases h : y ∈ closedBall q R
  · rw [extendBall_of_mem h, ← Real.norm_eq_abs]
    exact f.norm_coe_le_norm _
  · rw [extendBall_of_notMem h, abs_zero]
    exact norm_nonneg _

lemma extendBall_add (f g : closedBall q R → ℝ) :
    extendBall q R (f + g) = fun y => extendBall q R f y + extendBall q R g y := by
  funext y
  by_cases h : y ∈ closedBall q R
  · simp [extendBall_of_mem h]
  · simp [extendBall_of_notMem h]

lemma extendBall_const_mul (c : ℝ) (f : closedBall q R → ℝ) :
    extendBall q R (fun x => c * f x) = fun y => c * extendBall q R f y := by
  funext y
  by_cases h : y ∈ closedBall q R
  · simp [extendBall_of_mem h]
  · simp [extendBall_of_notMem h]

variable {μ : Measure (Euc d)} {δ A : ℝ}

/-- The constant `C` of Lemma 9.9 on `B̄`: `G_B[μ] ≤ C` there. -/
noncomputable def ballGreenBound (d : ℕ) (δ A R : ℝ) : ℝ := max (measureBallGreenConst d δ A R * R) 0

lemma ballGreenBound_nonneg (d : ℕ) (δ A R : ℝ) : 0 ≤ ballGreenBound d δ A R := le_max_right _ _

lemma measureBallGreenPotential_le_ballGreenBound (hd : 2 ≤ d) (hR : 0 < R) (hδ1 : δ < 1) (hA : 0 ≤ A)
    (hμ : HasDecayBound (μ.restrict (ball q R)) δ A) {x : Euc d} (hx : x ∈ closedBall q R) :
    measureBallGreenPotential d q R μ x ≤ ballGreenBound d δ A R := by
  have h := abs_measureBallGreenPotential_le hd hR hδ1 hA hμ hx
  have hxR : ‖x - q‖ ≤ R := by rwa [mem_closedBall, dist_eq_norm] at hx
  have hn : 0 ≤ ‖x - q‖ := norm_nonneg _
  refine (le_abs_self _).trans (h.trans ?_)
  rcases le_total 0 (measureBallGreenConst d δ A R) with hK | hK
  · exact (mul_le_mul_of_nonneg_left (by linarith) hK).trans (le_max_left _ _)
  · exact (mul_nonpos_of_nonpos_of_nonneg hK (by linarith)).trans (le_max_right _ _)

variable (hd : 2 ≤ d) (hR : 0 < R) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hA : 0 ≤ A)
  (hμ : HasDecayBound (μ.restrict (ball q R)) δ A)

/-- `x ↦ G_B[fμ](x)`, as a bounded continuous function on `B̄`. -/
noncomputable def ballGreenOperatorFun (f : closedBall q R →ᵇ ℝ) : closedBall q R →ᵇ ℝ :=
  haveI : CompactSpace (closedBall q R) := isCompact_iff_compactSpace.1 (isCompact_closedBall q R)
  BoundedContinuousFunction.mkOfCompact ⟨fun x => ballGreenMul d q R μ (extendBall q R f) x,
    (continuousOn_ballGreenMul hd hR hδ0 hδ1 hA hμ (measurable_extendBall f.continuous).aestronglyMeasurable
      (abs_extendBall_le f)).domRestrict⟩

lemma ballGreenOperatorFun_apply (f : closedBall q R →ᵇ ℝ) (x : closedBall q R) :
    ballGreenOperatorFun hd hR hδ0 hδ1 hA hμ f x = ballGreenMul d q R μ (extendBall q R f) x := rfl

lemma ballGreenOperatorFun_add (f g : closedBall q R →ᵇ ℝ) :
    ballGreenOperatorFun hd hR hδ0 hδ1 hA hμ (f + g) =
      ballGreenOperatorFun hd hR hδ0 hδ1 hA hμ f + ballGreenOperatorFun hd hR hδ0 hδ1 hA hμ g := by
  refine BoundedContinuousFunction.ext fun x => ?_
  change ballGreenMul d q R μ (extendBall q R ⇑(f + g)) x =
    ballGreenMul d q R μ (extendBall q R ⇑f) x + ballGreenMul d q R μ (extendBall q R ⇑g) x
  have h : extendBall q R ⇑(f + g) = fun y => extendBall q R ⇑f y + extendBall q R ⇑g y := by
    rw [← extendBall_add]
    rfl
  rw [h]
  have hf := (measurable_extendBall (q := q) (R := R) f.continuous).aestronglyMeasurable (μ := μ.restrict (ball q R))
  have hg := (measurable_extendBall (q := q) (R := R) g.continuous).aestronglyMeasurable (μ := μ.restrict (ball q R))
  exact ballGreenMul_add (f := extendBall q R ⇑f) (g := extendBall q R ⇑g) hd hR hδ1 hA hμ hf (abs_extendBall_le f) hg
    (abs_extendBall_le g) x.2

lemma ballGreenOperatorFun_smul (c : ℝ) (f : closedBall q R →ᵇ ℝ) :
    ballGreenOperatorFun hd hR hδ0 hδ1 hA hμ (c • f) = c • ballGreenOperatorFun hd hR hδ0 hδ1 hA hμ f := by
  have h : extendBall q R ⇑(c • f) = fun y => c * extendBall q R ⇑f y := by
    rw [BoundedContinuousFunction.coe_smul]
    exact extendBall_const_mul c ⇑f
  refine BoundedContinuousFunction.ext fun x => ?_
  rw [BoundedContinuousFunction.smul_apply, smul_eq_mul]
  change ballGreenMul d q R μ (extendBall q R ⇑(c • f)) x = c * ballGreenMul d q R μ (extendBall q R ⇑f) x
  rw [h]
  exact ballGreenMul_const_mul (μ := μ) (q := q) (R := R) (f := extendBall q R ⇑f) c (x : Euc d)

lemma norm_ballGreenOperatorFun_le (f : closedBall q R →ᵇ ℝ) :
    ‖ballGreenOperatorFun hd hR hδ0 hδ1 hA hμ f‖ ≤ ballGreenBound d δ A R * ‖f‖ := by
  refine (BoundedContinuousFunction.norm_le (mul_nonneg (ballGreenBound_nonneg d δ A R) (norm_nonneg f))).2
    fun x => ?_
  rw [ballGreenOperatorFun_apply, Real.norm_eq_abs]
  refine (abs_ballGreenMul_le hd hR hδ1 hA hμ (abs_extendBall_le f) x.2).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (measureBallGreenPotential_le_ballGreenBound hd hR hδ1 hA hμ x.2)
    (norm_nonneg f)

/-- **The Green operator** `𝒦f = G_B[fμ]` on `C(B̄)` (Paper Lemma 9.10, Step 2), a continuous linear map. -/
noncomputable def ballGreenOperator : (closedBall q R →ᵇ ℝ) →L[ℝ] (closedBall q R →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := ballGreenOperatorFun hd hR hδ0 hδ1 hA hμ
      map_add' := ballGreenOperatorFun_add hd hR hδ0 hδ1 hA hμ
      map_smul' := ballGreenOperatorFun_smul hd hR hδ0 hδ1 hA hμ }
    (ballGreenBound d δ A R) (norm_ballGreenOperatorFun_le hd hR hδ0 hδ1 hA hμ)

lemma ballGreenOperator_apply (f : closedBall q R →ᵇ ℝ) (x : closedBall q R) :
    ballGreenOperator hd hR hδ0 hδ1 hA hμ f x = ballGreenMul d q R μ (extendBall q R f) x := rfl

lemma abs_ballGreenOperator_apply_le (f : closedBall q R →ᵇ ℝ) (x : closedBall q R) :
    |ballGreenOperator hd hR hδ0 hδ1 hA hμ f x| ≤ ballGreenBound d δ A R * ‖f‖ := by
  rw [ballGreenOperator_apply]
  refine (abs_ballGreenMul_le hd hR hδ1 hA hμ (abs_extendBall_le f) x.2).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (measureBallGreenPotential_le_ballGreenBound hd hR hδ1 hA hμ x.2) (norm_nonneg f)

lemma abs_ballGreenOperator_apply_sub_le (f : closedBall q R →ᵇ ℝ) (x x₀ : closedBall q R) :
    |ballGreenOperator hd hR hδ0 hδ1 hA hμ f x - ballGreenOperator hd hR hδ0 hδ1 hA hμ f x₀| ≤
      ‖f‖ * ∫ y in ball q R, |ballGreen d q R x y - ballGreen d q R x₀ y| ∂μ := by
  rw [ballGreenOperator_apply, ballGreenOperator_apply]
  exact abs_ballGreenMul_sub_le hd hR hδ1 hA hμ (measurable_extendBall f.continuous).aestronglyMeasurable
    (abs_extendBall_le f) x.2 x₀.2

/-- **`𝒦` is a compact operator** (Paper Lemma 9.10, Step 2), by Arzelà–Ascoli: the image of the unit ball is bounded
and equicontinuous, by the `L¹` continuity of `x ↦ G_B(x,·)`. -/
theorem isCompactOperator_ballGreenOperator : IsCompactOperator (ballGreenOperator hd hR hδ0 hδ1 hA hμ) := by
  have : CompactSpace (closedBall q R) := isCompact_iff_compactSpace.1 (isCompact_closedBall q R)
  set K := ballGreenOperator hd hR hδ0 hδ1 hA hμ with hK
  set C := ballGreenBound d δ A R with hC
  have hC0 : 0 ≤ C := ballGreenBound_nonneg d δ A R
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall
    (K : (closedBall q R →ᵇ ℝ) →ₗ[ℝ] (closedBall q R →ᵇ ℝ)) zero_lt_one).2 ?_
  refine BoundedContinuousFunction.arzela_ascoli (Icc (-C) C) isCompact_Icc _ ?_ ?_
  · rintro _ x ⟨f, hf, rfl⟩
    have hf1 : ‖f‖ ≤ 1 := by simpa using hf
    have h := abs_ballGreenOperator_apply_le hd hR hδ0 hδ1 hA hμ f x
    have h' : ballGreenBound d δ A R * ‖f‖ ≤ C := by
      rw [hC]
      exact mul_le_of_le_one_right hC0 hf1
    exact abs_le.1 (h.trans h')
  · intro x₀
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    have hL := tendsto_integral_abs_ballGreen_sub hd hR hδ0 hδ1 hA hμ x₀.2
    have hval : Tendsto (fun x : closedBall q R => (x : Euc d)) (𝓝 x₀) (𝓝[closedBall q R] (x₀ : Euc d)) :=
      tendsto_nhdsWithin_iff.2 ⟨continuous_subtype_val.continuousAt, Eventually.of_forall fun x => x.2⟩
    filter_upwards [(hL.comp hval).eventually (gt_mem_nhds hε)] with x hx
    rintro ⟨_, f, hf, rfl⟩
    have hf1 : ‖f‖ ≤ 1 := by simpa using hf
    have h := abs_ballGreenOperator_apply_sub_le hd hR hδ0 hδ1 hA hμ f x x₀
    have hI : 0 ≤ ∫ y in ball q R, |ballGreen d q R x y - ballGreen d q R x₀ y| ∂μ :=
      integral_nonneg fun _ => abs_nonneg _
    change dist (K f x₀) (K f x) < ε
    rw [Real.dist_eq, abs_sub_comm]
    calc |K f x - K f x₀| ≤ ‖f‖ * ∫ y in ball q R, |ballGreen d q R x y - ballGreen d q R x₀ y| ∂μ := h
      _ ≤ 1 * ∫ y in ball q R, |ballGreen d q R x y - ballGreen d q R x₀ y| ∂μ :=
        mul_le_mul_of_nonneg_right hf1 hI
      _ < ε := by rw [one_mul]; exact hx

/-- **The Fredholm alternative for `I + 𝒦`** (Paper Lemma 9.10, Step 2): if `f + 𝒦f = 0` only for `f = 0`, then every
`F ∈ C(B̄)` is `f + 𝒦f` for some `f`. (Mathlib's `IsCompactOperator.hasEigenvalue_or_mem_resolventSet`.) -/
theorem exists_add_ballGreenOperator_eq
    (hinj : ∀ f, f + ballGreenOperator hd hR hδ0 hδ1 hA hμ f = 0 → f = 0) (F : closedBall q R →ᵇ ℝ) :
    ∃ f, f + ballGreenOperator hd hR hδ0 hδ1 hA hμ f = F := by
  set K := ballGreenOperator hd hR hδ0 hδ1 hA hμ with hK
  rcases (isCompactOperator_ballGreenOperator hd hR hδ0 hδ1 hA hμ).hasEigenvalue_or_mem_resolventSet
    (μ := (-1 : ℝ)) (by norm_num) with h | h
  · exfalso
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    have hKv : K v = (-1 : ℝ) • v := Module.End.mem_eigenspace_iff.1 hv.1
    refine hv.2 (hinj v ?_)
    calc v + K v = v + (-1 : ℝ) • v := by rw [hKv]
      _ = v + -v := congrArg (v + ·) (neg_one_smul ℝ v)
      _ = 0 := add_neg_cancel v
  · rw [spectrum.mem_resolventSet_iff] at h
    obtain ⟨u, hu⟩ := h
    have hF : (↑u : (closedBall q R →ᵇ ℝ) →L[ℝ] (closedBall q R →ᵇ ℝ))
        ((↑u⁻¹ : (closedBall q R →ᵇ ℝ) →L[ℝ] (closedBall q R →ᵇ ℝ)) F) = F := by
      change ((↑u * ↑u⁻¹ : (closedBall q R →ᵇ ℝ) →L[ℝ] (closedBall q R →ᵇ ℝ))) F = F
      rw [Units.mul_inv]
      rfl
    have key : ∀ w, (algebraMap ℝ ((closedBall q R →ᵇ ℝ) →L[ℝ] (closedBall q R →ᵇ ℝ)) (-1) - K) w = -w - K w :=
      fun w => by
        rw [Algebra.algebraMap_eq_smul_one]
        change (-1 : ℝ) • w - K w = -w - K w
        exact congrArg (· - K w) (neg_one_smul ℝ w)
    rw [hu, key] at hF
    refine ⟨-((↑u⁻¹ : (closedBall q R →ᵇ ℝ) →L[ℝ] (closedBall q R →ᵇ ℝ)) F), ?_⟩
    rw [map_neg, ← sub_eq_add_neg]
    exact hF

end Operator

end ParameterizedWalk
