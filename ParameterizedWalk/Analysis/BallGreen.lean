import ParameterizedWalk.Analysis.FundamentalSolution

/-!
# The Green function of a ball (missing item M6 of the W5 notes)

Paper Lemma 9.4 (blueprint, proof): for the ball `B = B_R(q)` and `x, y ∈ B`,
`G_B(x,y) = Γ(x - y) - Γ_d(b(x,y))` with
`b(x,y)² = ‖x - y‖² + (R² - ‖x - q‖²)(R² - ‖y - q‖²)/R²`  (`ballReflectionSq`).
By the Kelvin identity (`ballReflectionSq_eq_kelvin`, W5 notes "Details": checked by expansion),
`b(x,y)² = (‖y - q‖²/R²) ‖x - y*‖²` with `y* = q + R²(y - q)/‖y - q‖²` outside `B̄`, so `x ↦ Γ_d(b(x,y))` is
harmonic in `B` (`laplacian_newtonProfile_comp` with `e = 0`).

Main results: `ballGreen_symm`, `ballGreen_eq_zero_of_mem_sphere` (boundary values `0`),
`ballGreen_nonneg` (on `B̄ × B̄` off the diagonal), `isHarmonicOn_ballGreen` (harmonic in `x` on `B ∖ {y}`),
`isHarmonicOn_ballGreenCorrector` (the corrector `x ↦ Γ_d(b(x,y))` is harmonic on all of `B`).
Convention 9.0(d): this is the Green function of `-Δ` (generator `Δ`, ruling W8).
-/

open MeasureTheory Metric Filter Set Function
open scoped InnerProductSpace Topology ContDiff
open InnerProductSpace Laplacian

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- `b(x,y)² = ‖x - y‖² + (R² - ‖x - q‖²)(R² - ‖y - q‖²)/R²`, the squared "reflected distance" of the ball
`B_R(q)` (Paper Lemma 9.4, proof). -/
noncomputable def ballReflectionSq (q : Euc d) (R : ℝ) (x y : Euc d) : ℝ :=
  ‖x - y‖ ^ 2 + (R ^ 2 - ‖x - q‖ ^ 2) * (R ^ 2 - ‖y - q‖ ^ 2) / R ^ 2

/-- The corrector `H_B(x,y) = Γ_d(b(x,y)) = F(b(x,y)²)` of the Green function of `B_R(q)`. -/
noncomputable def ballGreenCorrector (d : ℕ) (q : Euc d) (R : ℝ) (x y : Euc d) : ℝ :=
  newtonProfile d (ballReflectionSq q R x y)

/-- The Green function of `-Δ` on the ball `B_R(q)`: `G_B(x,y) = Γ(x - y) - Γ_d(b(x,y))`
(Paper Convention 9.0(d), Lemma 9.4). Junk value on the diagonal. -/
noncomputable def ballGreen (d : ℕ) (q : Euc d) (R : ℝ) (x y : Euc d) : ℝ :=
  fundamentalSolution d (x - y) - ballGreenCorrector d q R x y

/-- The Kelvin reflection `y* = q + R²(y - q)/‖y - q‖²` of `y` in the sphere `∂B_R(q)`. -/
noncomputable def kelvinReflection (q : Euc d) (R : ℝ) (y : Euc d) : Euc d :=
  q + (R ^ 2 / ‖y - q‖ ^ 2) • (y - q)

theorem ballReflectionSq_symm (q : Euc d) (R : ℝ) (x y : Euc d) :
    ballReflectionSq q R x y = ballReflectionSq q R y x := by
  unfold ballReflectionSq
  rw [norm_sub_rev]
  ring

theorem ballGreen_symm (q : Euc d) (R : ℝ) (x y : Euc d) :
    ballGreen d q R x y = ballGreen d q R y x := by
  unfold ballGreen ballGreenCorrector
  rw [fundamentalSolution_sub_comm, ballReflectionSq_symm]

theorem ballReflectionSq_of_mem_sphere {q x : Euc d} {R : ℝ} (hx : x ∈ sphere q R) (y : Euc d) :
    ballReflectionSq q R x y = ‖x - y‖ ^ 2 := by
  rw [mem_sphere, dist_eq_norm] at hx
  simp [ballReflectionSq, hx]

/-- Boundary values: `G_B(x, y) = 0` for `x ∈ ∂B`. -/
theorem ballGreen_eq_zero_of_mem_sphere {q x : Euc d} {R : ℝ} (hx : x ∈ sphere q R) (y : Euc d) :
    ballGreen d q R x y = 0 := by
  simp [ballGreen, ballGreenCorrector, fundamentalSolution, ballReflectionSq_of_mem_sphere hx]

theorem sq_sub_norm_sq_nonneg {q x : Euc d} {R : ℝ} (hR : 0 ≤ R) (hx : x ∈ closedBall q R) :
    0 ≤ R ^ 2 - ‖x - q‖ ^ 2 := by
  rw [mem_closedBall, dist_eq_norm] at hx
  nlinarith [norm_nonneg (x - q)]

theorem sq_sub_norm_sq_pos {q x : Euc d} {R : ℝ} (hx : x ∈ ball q R) :
    0 < R ^ 2 - ‖x - q‖ ^ 2 := by
  rw [mem_ball, dist_eq_norm] at hx
  nlinarith [norm_nonneg (x - q)]

theorem norm_sub_sq_le_ballReflectionSq {q x y : Euc d} {R : ℝ} (hR : 0 < R)
    (hx : x ∈ closedBall q R) (hy : y ∈ closedBall q R) :
    ‖x - y‖ ^ 2 ≤ ballReflectionSq q R x y := by
  unfold ballReflectionSq
  have := mul_nonneg (sq_sub_norm_sq_nonneg hR.le hx) (sq_sub_norm_sq_nonneg hR.le hy)
  have : 0 ≤ (R ^ 2 - ‖x - q‖ ^ 2) * (R ^ 2 - ‖y - q‖ ^ 2) / R ^ 2 := by positivity
  linarith

theorem ballReflectionSq_pos {q x y : Euc d} {R : ℝ} (hR : 0 < R) (hx : x ∈ ball q R)
    (hy : y ∈ ball q R) : 0 < ballReflectionSq q R x y := by
  unfold ballReflectionSq
  have := mul_pos (sq_sub_norm_sq_pos hx) (sq_sub_norm_sq_pos hy)
  have : 0 < (R ^ 2 - ‖x - q‖ ^ 2) * (R ^ 2 - ‖y - q‖ ^ 2) / R ^ 2 := by positivity
  nlinarith [sq_nonneg ‖x - y‖]

/-- `G_B ≥ 0` on `B̄ × B̄` off the diagonal (Convention 9.0(d), (G3)). -/
theorem ballGreen_nonneg (hd : 2 ≤ d) {q x y : Euc d} {R : ℝ} (hR : 0 < R)
    (hx : x ∈ closedBall q R) (hy : y ∈ closedBall q R) (hxy : x ≠ y) :
    0 ≤ ballGreen d q R x y := by
  unfold ballGreen ballGreenCorrector fundamentalSolution
  have h0 : 0 < ‖x - y‖ ^ 2 := by
    have : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    positivity
  have hle := norm_sub_sq_le_ballReflectionSq hR hx hy
  have := (strictAntiOn_newtonProfile hd).antitoneOn h0 (lt_of_lt_of_le h0 hle) hle
  linarith

/-- **Kelvin identity** (W5 notes, Details): for `y ≠ q`,
`b(x,y)² = (‖y - q‖²/R²) ‖x - y*‖²`. -/
theorem kelvin_identity_aux {a b : Euc d} {R : ℝ} (hR : R ≠ 0) (hb : b ≠ 0) :
    ‖a - b‖ ^ 2 + (R ^ 2 - ‖a‖ ^ 2) * (R ^ 2 - ‖b‖ ^ 2) / R ^ 2 =
      ‖b‖ ^ 2 / R ^ 2 * ‖a - (R ^ 2 / ‖b‖ ^ 2) • b‖ ^ 2 := by
  have hb' : ‖b‖ ≠ 0 := norm_ne_zero_iff.2 hb
  rw [norm_sub_sq_real a b, norm_sub_sq_real a ((R ^ 2 / ‖b‖ ^ 2) • b), inner_smul_right,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  field_simp
  ring

/-- **Kelvin identity** (W5 notes, Details): for `y ≠ q`,
`b(x,y)² = (‖y - q‖²/R²) ‖x - y*‖²`. -/
theorem ballReflectionSq_eq_kelvin {q y : Euc d} {R : ℝ} (hR : R ≠ 0) (hy : y ≠ q) (x : Euc d) :
    ballReflectionSq q R x y = ‖y - q‖ ^ 2 / R ^ 2 * ‖x - kelvinReflection q R y‖ ^ 2 := by
  unfold ballReflectionSq kelvinReflection
  have e1 : x - y = (x - q) - (y - q) := by abel
  have e2 : x - (q + (R ^ 2 / ‖y - q‖ ^ 2) • (y - q)) =
      (x - q) - (R ^ 2 / ‖y - q‖ ^ 2) • (y - q) := by abel
  rw [e1, e2]
  exact kelvin_identity_aux hR (sub_ne_zero.2 hy)

theorem norm_kelvinReflection_sub {q y : Euc d} {R : ℝ} (hy : y ≠ q) :
    ‖kelvinReflection q R y - q‖ = R ^ 2 / ‖y - q‖ := by
  have hb : 0 < ‖y - q‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
  unfold kelvinReflection
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  field_simp

theorem ballReflectionSq_center (q : Euc d) {R : ℝ} (hR : R ≠ 0) (x : Euc d) :
    ballReflectionSq q R x q = R ^ 2 := by
  unfold ballReflectionSq
  rw [sub_self, norm_zero]
  have : R ^ 2 ≠ 0 := pow_ne_zero 2 hR
  rw [norm_sub_rev]
  field_simp
  ring

/-- The corrector `x ↦ Γ_d(b(x,y))` is harmonic on the open set where `b(·,y)² > 0`, in particular on
`B_R(q)` for `y ∈ B_R(q)`. -/
theorem isHarmonicOn_ballGreenCorrector (hd : 2 ≤ d) {q y : Euc d} {R : ℝ} (hR : 0 < R)
    (hy : y ∈ ball q R) :
    IsHarmonicOn (fun x => ballGreenCorrector d q R x y) (ball q R) := by
  by_cases hyq : y = q
  · subst hyq
    have hconst : (fun x => ballGreenCorrector d y R x y) = fun _ => newtonProfile d (R ^ 2) := by
      funext x
      simp [ballGreenCorrector, ballReflectionSq_center y hR.ne']
    rw [hconst]
    refine ⟨contDiffOn_const, fun x _ => ?_⟩
    simp [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_const_of_ne]
  · have heq : (fun x => ballGreenCorrector d q R x y) = fun x => newtonProfile d
        (‖y - q‖ ^ 2 / R ^ 2 * ‖x - kelvinReflection q R y‖ ^ 2 + 0) := by
      funext x
      simp [ballGreenCorrector, ballReflectionSq_eq_kelvin hR.ne' hyq]
    rw [heq]
    have hsub : ball q R ⊆ {x : Euc d | 0 < ‖y - q‖ ^ 2 / R ^ 2 *
        ‖x - kelvinReflection q R y‖ ^ 2 + 0} := by
      intro x hx
      have := ballReflectionSq_pos hR hx hy
      rw [ballReflectionSq_eq_kelvin hR.ne' hyq] at this
      simpa using this
    have h := isHarmonicOn_newtonProfile_comp hd (‖y - q‖ ^ 2 / R ^ 2) (kelvinReflection q R y)
    exact ⟨h.1.mono hsub, fun x hx => h.2 x (hsub hx)⟩

theorem isHarmonicOn_sub {f g : Euc d → ℝ} {U : Set (Euc d)} (hU : IsOpen U)
    (hf : IsHarmonicOn f U) (hg : IsHarmonicOn g U) : IsHarmonicOn (fun x => f x - g x) U := by
  refine ⟨hf.1.sub hg.1, fun x hx => ?_⟩
  have h1 : ContDiffAt ℝ 2 f x := hf.1.contDiffAt (hU.mem_nhds hx)
  have h2 : ContDiffAt ℝ 2 g x := hg.1.contDiffAt (hU.mem_nhds hx)
  rw [show (fun x => f x - g x) = f - g from rfl, h1.laplacian_sub h2, hf.2 x hx, hg.2 x hx,
    sub_zero]

theorem isHarmonicOn_of_subset {f : Euc d → ℝ} {U V : Set (Euc d)} (hf : IsHarmonicOn f U)
    (hVU : V ⊆ U) : IsHarmonicOn f V :=
  ⟨hf.1.mono hVU, fun x hx => hf.2 x (hVU hx)⟩

/-- `x ↦ G_B(x,y)` is harmonic on `B ∖ {y}` for `y ∈ B` (Convention 9.0(d)). -/
theorem isHarmonicOn_ballGreen (hd : 2 ≤ d) {q y : Euc d} {R : ℝ} (hR : 0 < R)
    (hy : y ∈ ball q R) : IsHarmonicOn (fun x => ballGreen d q R x y) (ball q R \ {y}) := by
  have h1 := isHarmonicOn_of_subset (isHarmonicOn_fundamentalSolution_sub hd y)
    (sdiff_subset_compl (ball q R) {y})
  have h2 := isHarmonicOn_of_subset (isHarmonicOn_ballGreenCorrector hd hR hy)
    (sdiff_subset (s := ball q R) (t := {y}))
  exact isHarmonicOn_sub (isOpen_ball.sdiff isClosed_singleton) h1 h2

theorem ballGreen_eq (q : Euc d) (R : ℝ) (x y : Euc d) :
    ballGreen d q R x y = newtonProfile d (‖x - y‖ ^ 2) - newtonProfile d (ballReflectionSq q R x y) :=
  rfl

/-- Convention 9.0(d), (G3): `G_B(x,y) ≤ Γ(x - y)` for `d ≥ 3` and `x, y ∈ B`. -/
theorem ballGreen_le_fundamentalSolution (hd : 3 ≤ d) {q x y : Euc d} {R : ℝ} (hR : 0 < R)
    (hx : x ∈ ball q R) (hy : y ∈ ball q R) :
    ballGreen d q R x y ≤ fundamentalSolution d (x - y) := by
  unfold ballGreen ballGreenCorrector
  have := newtonProfile_pos hd (ballReflectionSq_pos hR hx hy)
  linarith

end ParameterizedWalk
