import ParameterizedWalk.Analysis.BallGreenPotential

/-!
# Lemma 9.4 and boundary behaviour of Green potentials on balls (Lemma 9.9, bounded densities)

* `ballGreen_le` (Paper Lemma 9.4, blueprint form with explicit constant): for `x ≠ y` in `B = B_R(q)`,
  `G_B(x,y) ≤ (4/σ_d) |x - y|^{1-d} (R - |x - q|) = 4 |∇Γ(x - y)| (R - |x - q|)`.
  Proof as in the blueprint: `G_B = Γ_d(a) - Γ_d(b) ≤ (b - a) a^{1-d}/σ_d` (mean value, `a = |x-y| ≤ b`) and
  `b - a = (b² - a²)/(a + b) ≤ 4(R - |x - q|)` from `b ≥ R - |y - q|`.
* `abs_ballGreenPotential_le` (Paper Lemma 9.9 for bounded densities): `|u(x)| ≤ 8 M R (R - |x - q|)` on `B̄`.
* `continuousOn_ballGreenPotential`: `u ∈ C(B̄)`, and `u = 0` on `∂B` (`ballGreenPotential_eq_zero_of_mem_sphere`).
These are the inputs of the occupation formula (Lemma 9.9.A: `v = G_B h ∈ C(B̄) ∩ C¹(B)`, `v = 0` on `∂B`,
`-Δv = h` weakly).
-/

open MeasureTheory Metric Filter Set Function
open scoped InnerProductSpace Topology ContDiff NNReal
open InnerProductSpace Laplacian

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- `t ↦ F(t²) = Γ_d(t)` has derivative `-t/(t^d σ_d)` for `t > 0`. -/
theorem hasDerivAt_newtonProfile_sq (hd : 2 ≤ d) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => newtonProfile d (t ^ 2)) (-(t / (t ^ d * unitSphereArea d))) t := by
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have h := HasDerivAt.comp (h₂ := newtonProfile d) (h := fun t : ℝ => t ^ 2) t
    (hasDerivAt_newtonProfile hd (pow_pos ht 2)) h2
  refine h.congr_deriv ?_
  have hσ := unitSphereArea_pos (d := d) (by omega)
  have key : 2 * newtonProfileDeriv d (t ^ 2) = -(t ^ d)⁻¹ / unitSphereArea d :=
    two_mul_newtonProfileDeriv_sq ht.le
  have : newtonProfileDeriv d (t ^ 2) * (2 * t) = 2 * newtonProfileDeriv d (t ^ 2) * t := by ring
  rw [this, key]
  have : t ^ d ≠ 0 := pow_ne_zero _ ht.ne'
  field_simp

/-- Mean value bound: `Γ_d(a) - Γ_d(b) ≤ (b - a) a/(a^d σ_d)` for `0 < a ≤ b`. -/
theorem newtonProfile_sq_sub_le (hd : 2 ≤ d) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    newtonProfile d (a ^ 2) - newtonProfile d (b ^ 2) ≤ (b - a) * (a / (a ^ d * unitSphereArea d)) := by
  have hσ := unitSphereArea_pos (d := d) (by omega)
  have hderiv : ∀ t ∈ Icc a b, HasDerivWithinAt (fun t : ℝ => newtonProfile d (t ^ 2))
      (-(t / (t ^ d * unitSphereArea d))) (Icc a b) t := fun t ht =>
    (hasDerivAt_newtonProfile_sq hd (lt_of_lt_of_le ha ht.1)).hasDerivWithinAt
  have hbound : ∀ t ∈ Ico a b, ‖-(t / (t ^ d * unitSphereArea d))‖ ≤ a / (a ^ d * unitSphereArea d) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
    rw [norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have e1 : ∀ s : ℝ, 0 < s → s / (s ^ d * unitSphereArea d) = ((s ^ (d - 1))⁻¹) / unitSphereArea d := by
      intro s hs
      have : s ^ d = s ^ (d - 1) * s := by rw [← pow_succ]; congr 1; omega
      rw [this]; field_simp
    rw [e1 t ht0, e1 a ha]
    refine div_le_div_of_nonneg_right ?_ hσ.le
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ ha.le ht.1 _)
  have := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound b (right_mem_Icc.2 hab)
  rw [Real.norm_eq_abs] at this
  have h2 := neg_abs_le (newtonProfile d (b ^ 2) - newtonProfile d (a ^ 2))
  nlinarith

/-- `b(x,y) ≥ R - ‖y - q‖` for `x ∈ B̄`. -/
theorem sub_le_sqrt_ballReflectionSq {q x y : Euc d} {R : ℝ} (hR : 0 < R) (hx : x ∈ closedBall q R)
    (hy : y ∈ closedBall q R) : R - ‖y - q‖ ≤ Real.sqrt (ballReflectionSq q R x y) := by
  rw [mem_closedBall, dist_eq_norm] at hx hy
  have h1 := sq_le_ballReflectionSq (x := x) (y := y) (q := q) hR
  have h2 : R - ‖y - q‖ ≤ R - ‖x - q‖ * ‖y - q‖ / R := by
    have : ‖x - q‖ * ‖y - q‖ / R ≤ ‖y - q‖ := by
      rw [div_le_iff₀ hR]; nlinarith [norm_nonneg (y - q)]
    linarith
  have h3 : 0 ≤ R - ‖y - q‖ := by linarith
  calc R - ‖y - q‖ ≤ R - ‖x - q‖ * ‖y - q‖ / R := h2
    _ = Real.sqrt ((R - ‖x - q‖ * ‖y - q‖ / R) ^ 2) := (Real.sqrt_sq (by linarith)).symm
    _ ≤ Real.sqrt (ballReflectionSq q R x y) := Real.sqrt_le_sqrt h1

/-- **Paper Lemma 9.4**: for `x ≠ y` in `B̄_R(q)` (`x` in the open ball),
`G_B(x,y) ≤ 4 ‖∇Γ(x - y)‖ (R - ‖x - q‖) = (4/σ_d) |x - y|^{1-d} (R - |x - q|)`. -/
theorem ballGreen_le (hd : 2 ≤ d) {q x y : Euc d} {R : ℝ} (hR : 0 < R) (hx : x ∈ closedBall q R)
    (hy : y ∈ closedBall q R) (hxy : x ≠ y) :
    ballGreen d q R x y ≤ 4 * ‖fundamentalGradient d (x - y)‖ * (R - ‖x - q‖) := by
  have hσ := unitSphereArea_pos (d := d) (by omega)
  set a := ‖x - y‖
  have ha : 0 < a := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  set s := ballReflectionSq q R x y
  have has : a ^ 2 ≤ s := norm_sub_sq_le_ballReflectionSq hR hx hy
  have hs0 : 0 ≤ s := le_trans (sq_nonneg a) has
  set b := Real.sqrt s
  have hb2 : b ^ 2 = s := Real.sq_sqrt hs0
  have hab : a ≤ b := by rw [← Real.sqrt_sq ha.le]; exact Real.sqrt_le_sqrt has
  have hmv := newtonProfile_sq_sub_le hd ha hab
  rw [hb2] at hmv
  have hG : ballGreen d q R x y = newtonProfile d (a ^ 2) - newtonProfile d s := rfl
  rw [hG]
  rw [mem_closedBall, dist_eq_norm] at hx hy
  -- `b - a ≤ 4 (R - ‖x - q‖)`
  have hbR : R - ‖y - q‖ ≤ b := sub_le_sqrt_ballReflectionSq hR
    (by rw [mem_closedBall, dist_eq_norm]; exact hx) (by rw [mem_closedBall, dist_eq_norm]; exact hy)
  have hdiff : b ^ 2 - a ^ 2 = (R ^ 2 - ‖x - q‖ ^ 2) * (R ^ 2 - ‖y - q‖ ^ 2) / R ^ 2 := by
    rw [hb2]; simp only [s, ballReflectionSq, a]; ring
  have hx1 : R ^ 2 - ‖x - q‖ ^ 2 ≤ 2 * R * (R - ‖x - q‖) := by nlinarith [norm_nonneg (x - q)]
  have hy1 : R ^ 2 - ‖y - q‖ ^ 2 ≤ 2 * R * b := by nlinarith [norm_nonneg (y - q)]
  have hx0 : 0 ≤ R ^ 2 - ‖x - q‖ ^ 2 := by nlinarith [norm_nonneg (x - q)]
  have hy0 : 0 ≤ R ^ 2 - ‖y - q‖ ^ 2 := by nlinarith [norm_nonneg (y - q)]
  have hb0 : 0 < b := lt_of_lt_of_le ha hab
  have hba : b - a ≤ 4 * (R - ‖x - q‖) := by
    have h1 : (b - a) * (a + b) = b ^ 2 - a ^ 2 := by ring
    have h2 : b ^ 2 - a ^ 2 ≤ 4 * b * (R - ‖x - q‖) := by
      rw [hdiff, div_le_iff₀ (by positivity)]
      have := mul_le_mul hx1 hy1 hy0 (by nlinarith)
      nlinarith
    have h3 : 0 ≤ R - ‖x - q‖ := by linarith
    by_contra hcon
    rw [not_le] at hcon
    have : 4 * (R - ‖x - q‖) * (a + b) < (b - a) * (a + b) :=
      mul_lt_mul_of_pos_right hcon (by linarith)
    nlinarith
  have hK : ‖fundamentalGradient d (x - y)‖ = a / (a ^ d * unitSphereArea d) :=
    norm_fundamentalGradient (by omega) _
  rw [hK]
  have hpos : 0 ≤ a / (a ^ d * unitSphereArea d) := by positivity
  calc newtonProfile d (a ^ 2) - newtonProfile d s ≤ (b - a) * (a / (a ^ d * unitSphereArea d)) := hmv
    _ ≤ (4 * (R - ‖x - q‖)) * (a / (a ^ d * unitSphereArea d)) := mul_le_mul_of_nonneg_right hba hpos
    _ = 4 * (a / (a ^ d * unitSphereArea d)) * (R - ‖x - q‖) := by ring

/-- Boundary values of the Green potential: `u = 0` on `∂B`. -/
theorem ballGreenPotential_eq_zero_of_mem_sphere {q x : Euc d} {R : ℝ} (f : Euc d → ℝ)
    (hx : x ∈ sphere q R) : ballGreenPotential d q R f x = 0 := by
  simp [ballGreenPotential, ballGreen_eq_zero_of_mem_sphere hx]

/-- **Paper Lemma 9.9 for bounded densities**: `|u(x)| ≤ 8 M R (R - |x - q|)` on `B̄_R(q)`. -/
theorem abs_ballGreenPotential_le (hd : 2 ≤ d) {q : Euc d} {R M : ℝ} {f : Euc d → ℝ} (hR : 0 < R)
    (hM : ∀ y, |f y| ≤ M) {x : Euc d} (hx : x ∈ closedBall q R) :
    |ballGreenPotential d q R f x| ≤ 8 * M * R * (R - ‖x - q‖) := by
  have := nontrivial_euc (d := d) (by omega)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hxR : ‖x - q‖ ≤ R := by rwa [mem_closedBall, dist_eq_norm] at hx
  set k := fun y => (ball x (2 * R)).indicator (fun y => ‖fundamentalGradient d (x - y)‖) y
  have hk := integrable_indicator_ball_norm_fundamentalGradient_sub (d := d) (by omega) x (2 * R)
  have hbound : Integrable fun y => 4 * M * (R - ‖x - q‖) * k y := hk.const_mul _
  unfold ballGreenPotential
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hbound.integrableOn) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae (Measure.ae_ne volume x)]
      with y hy hyx
    have hyc : y ∈ closedBall q R := ball_subset_closedBall hy
    have hxy : x ≠ y := fun h => hyx h.symm
    have hG0 := ballGreen_nonneg hd hR hx hyc hxy
    have hG := ballGreen_le hd hR hx hyc hxy
    have hyB : y ∈ ball x (2 * R) := by
      rw [mem_ball, dist_eq_norm]
      rw [mem_ball, dist_eq_norm] at hy
      calc ‖y - x‖ = ‖(y - q) - (x - q)‖ := by rw [sub_sub_sub_cancel_right]
        _ ≤ ‖y - q‖ + ‖x - q‖ := norm_sub_le _ _
        _ < 2 * R := by linarith
    simp only [k, indicator_of_mem hyB]
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hG0]
    have h1 : 0 ≤ R - ‖x - q‖ := by linarith
    calc ballGreen d q R x y * |f y| ≤ (4 * ‖fundamentalGradient d (x - y)‖ * (R - ‖x - q‖)) * M :=
          mul_le_mul hG (hM y) (abs_nonneg _) (by positivity)
      _ = 4 * M * (R - ‖x - q‖) * ‖fundamentalGradient d (x - y)‖ := by ring
  · have h1 : 0 ≤ 4 * M * (R - ‖x - q‖) := by
      have : 0 ≤ R - ‖x - q‖ := by linarith
      positivity
    have hk0 : ∀ y, 0 ≤ k y := fun y => indicator_nonneg (fun _ _ => norm_nonneg _) y
    calc ∫ y in ball q R, 4 * M * (R - ‖x - q‖) * k y
        ≤ ∫ y, 4 * M * (R - ‖x - q‖) * k y :=
          setIntegral_le_integral hbound (Eventually.of_forall fun y => mul_nonneg h1 (hk0 y))
      _ = 4 * M * (R - ‖x - q‖) * (2 * R) := by
          rw [integral_const_mul, integral_indicator_ball_norm_fundamentalGradient_sub (by omega) x
            (by positivity)]
      _ = 8 * M * R * (R - ‖x - q‖) := by ring

/-- **Continuity up to the boundary** (Paper Lemma 9.9 for bounded densities): `u ∈ C(B̄)`. -/
theorem continuousOn_ballGreenPotential (hd : 2 ≤ d) {q : Euc d} {R M : ℝ} {f : Euc d → ℝ}
    (hR : 0 < R) (hf : Measurable f) (hM : ∀ y, |f y| ≤ M) :
    ContinuousOn (ballGreenPotential d q R f) (closedBall q R) := by
  intro x hx
  by_cases hxB : x ∈ ball q R
  · exact ((contDiffOn_ballGreenPotential hd hR hf hM).continuousOn.continuousAt
      (isOpen_ball.mem_nhds hxB)).continuousWithinAt
  · have hxs : x ∈ sphere q R := by
      rw [mem_sphere, dist_eq_norm]
      rw [mem_closedBall, dist_eq_norm] at hx
      rw [mem_ball, dist_eq_norm, not_lt] at hxB
      linarith
    have hx0 := ballGreenPotential_eq_zero_of_mem_sphere f hxs (d := d)
    have hxq : ‖x - q‖ = R := by rwa [mem_sphere, dist_eq_norm] at hxs
    rw [ContinuousWithinAt, hx0, tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero, Real.norm_eq_abs]
    have hbound : ∀ᶠ z in 𝓝[closedBall q R] x,
        |ballGreenPotential d q R f z| ≤ 8 * M * R * ‖z - x‖ := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      refine (abs_ballGreenPotential_le hd hR hM hz).trans ?_
      have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have := norm_sub_norm_le (x - q) (z - q)
      rw [sub_sub_sub_cancel_right, norm_sub_rev x z] at this
      linarith
    have hlim : Tendsto (fun z => 8 * M * R * ‖z - x‖) (𝓝[closedBall q R] x) (𝓝 0) := by
      have : Tendsto (fun z => ‖z - x‖) (𝓝 x) (𝓝 0) := by
        have := ((continuous_id.sub continuous_const).norm.tendsto x (f := fun z : Euc d => ‖z - x‖))
        simpa using this
      simpa using (this.const_mul (8 * M * R)).mono_left nhdsWithin_le_nhds
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) hbound hlim

end ParameterizedWalk
