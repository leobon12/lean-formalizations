import ParameterizedWalk.Domain.C2Domain
import ParameterizedWalk.Analysis.MeasureBallPotential
import ParameterizedWalk.Brownian.BallGreenFunction
import ParameterizedWalk.Brownian.PCAFRevuz

/-!
# Support for Paper Lemmas 9.1, 9.3, 9.4, 9.5, 9.6 (revised version, PDF pp. 55–57)

* `measure_ball_le_of_local` (**Lemma 9.1**, any exponent `s > 0`): if `ν(ℝ^d ∖ D) = 0` for a bounded `D` and
  `ν(B_r(x)) ≤ A r^s` for `0 < r < 1`, `x ∈ D`, then `ν(D) < ∞` and `ν(B_r(x)) ≤ 2^s max(A, ν(D)) r^s` for all
  `x ∈ ℝ^d`, `r > 0`. (The existing `HasDecayBound.of_decayCondition` is the case `s = d - δ`.)
* `isRevuzPCAF_restrict_iff`, `exists_isRevuzPCAF_of_hasDecayBound` (**Lemma 9.3**: existence of the PCAF of a
  measure with (9.1) on every bounded open `D`).
* `domainGreen_ball_eq` and `domainGreen_ball_le` (**Lemma 9.4**, constant `4/σ_d`, uniform in the radius).
* `abs_ballPotential_le_of_shell` (**Lemma 9.5**, quantitative: `≤ K η` on the shell, `K` independent of
  `η ∈ (0,1]`).
* `HasDecayBound.lintegral_ball_rpow_le_of_neg` (**Lemma 9.6**, the case `α < 0` of (9.10)).
-/

open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-! ### Lemma 9.1 -/

/-- **Paper Lemma 9.1**, general exponent: a measure `ν` with `ν(ℝ^d ∖ D) = 0` (`D` bounded) and
`ν(B_r(x)) ≤ A r^s` for `0 < r < 1`, `x ∈ D` is finite, and `ν(B_r(x)) ≤ 2^s max(A, ν(D)) r^s` for every
`x ∈ ℝ^d` and `r > 0`. -/
theorem measure_ball_le_of_local {D : Set (Euc d)} (hDb : Bornology.IsBounded D) {ν : Measure (Euc d)}
    (hν : ν Dᶜ = 0) {s A : ℝ} (hs : 0 < s)
    (h : ∀ r : ℝ, 0 < r → r < 1 → ∀ x ∈ D, ν (ball x r) ≤ ENNReal.ofReal (A * r ^ s)) :
    ν D < ⊤ ∧ ∀ x : Euc d, ∀ r : ℝ, 0 < r →
      ν (ball x r) ≤ ENNReal.ofReal (2 ^ s * max A (ν D).toReal * r ^ s) := by
  have hfin : ν D < ⊤ := by
    obtain ⟨t, htD, htfin, hcover⟩ := Metric.finite_approx_of_totallyBounded
      (hDb.isCompact_closure.totallyBounded.subset subset_closure) (1 / 2) (by norm_num)
    refine (measure_mono hcover).trans_lt ((measure_biUnion_lt_top htfin) fun x hx => ?_)
    exact (h (1 / 2) (by norm_num) (by norm_num) x (htD hx)).trans_lt ENNReal.ofReal_lt_top
  refine ⟨hfin, fun z r hr => ?_⟩
  have hpow : (2 * r) ^ s = 2 ^ s * r ^ s := Real.mul_rpow (by norm_num) hr.le
  have h2 : 0 ≤ (2 : ℝ) ^ s := Real.rpow_nonneg (by norm_num) _
  have hr' : 0 ≤ r ^ s := Real.rpow_nonneg hr.le _
  -- `ν(B) ≤ ν(B ∩ D)`
  have hBD : ∀ B : Set (Euc d), ν B ≤ ν (B ∩ D) := fun B =>
    calc ν B ≤ ν ((B ∩ D) ∪ Dᶜ) := measure_mono fun w hw => by
          by_cases hwD : w ∈ D
          · exact Or.inl ⟨hw, hwD⟩
          · exact Or.inr hwD
      _ ≤ ν (B ∩ D) + ν Dᶜ := measure_union_le _ _
      _ = ν (B ∩ D) := by rw [hν, add_zero]
  rcases (ball z r ∩ D).eq_empty_or_nonempty with he | ⟨y, hyB, hyD⟩
  · refine (hBD _).trans ?_
    rw [he, measure_empty]
    exact bot_le
  have hsub : ball z r ⊆ ball y (2 * r) := by
    intro w hw
    rw [mem_ball] at hw hyB ⊢
    linarith [dist_triangle w z y, dist_comm y z]
  by_cases h2r : 2 * r < 1
  · calc ν (ball z r) ≤ ν (ball y (2 * r)) := measure_mono hsub
      _ ≤ ENNReal.ofReal (A * (2 * r) ^ s) := h (2 * r) (by positivity) h2r y hyD
      _ ≤ ENNReal.ofReal (2 ^ s * max A (ν D).toReal * r ^ s) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hpow]
          have : A ≤ max A (ν D).toReal := le_max_left _ _
          nlinarith [mul_nonneg h2 hr']
  · push Not at h2r
    have hge : 1 ≤ (2 * r) ^ s := Real.one_le_rpow h2r hs.le
    calc ν (ball z r) ≤ ν (ball z r ∩ D) := hBD _
      _ ≤ ν D := measure_mono inter_subset_right
      _ = ENNReal.ofReal (ν D).toReal := (ENNReal.ofReal_toReal hfin.ne).symm
      _ ≤ ENNReal.ofReal (2 ^ s * max A (ν D).toReal * r ^ s) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (ν D).toReal ≤ max A (ν D).toReal := le_max_right _ _
          have h0 : 0 ≤ (ν D).toReal := ENNReal.toReal_nonneg
          calc (ν D).toReal ≤ (ν D).toReal * (2 * r) ^ s := le_mul_of_one_le_right h0 hge
            _ ≤ max A (ν D).toReal * (2 * r) ^ s :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = 2 ^ s * max A (ν D).toReal * r ^ s := by rw [hpow]; ring

/-! ### Lemma 9.3: the PCAF of a measure with (9.1) -/

/-- The Revuz identity only sees `µ` on `D`: `IsRevuzPCAF D µ A ↔ IsRevuzPCAF D (µ|_D) A`. -/
theorem isRevuzPCAF_restrict_iff {D : Set (Euc d)} {μ : Measure (Euc d)}
    {A : BrownianPath d → ℝ≥0 → ℝ≥0} : IsRevuzPCAF D (μ.restrict D) A ↔ IsRevuzPCAF D μ A := by
  have key : ∀ W : Set (Euc d), IsOpen W → W ⊆ D → ∀ G : Euc d → Euc d → ℝ≥0∞, ∀ x : Euc d,
      ∫⁻ y in W, G x y ∂(μ.restrict D) = ∫⁻ y in W, G x y ∂μ := by
    intro W hW hWD G x
    rw [Measure.restrict_restrict hW.measurableSet, inter_eq_left.2 hWD]
  constructor
  · intro h
    exact ⟨h.measurable, h.adapted, h.pathwise, fun W hW hWD G hG x hx => by
      rw [h.revuz W hW hWD G hG x hx, key W hW hWD G x]⟩
  · intro h
    exact ⟨h.measurable, h.adapted, h.pathwise, fun W hW hWD G hG x hx => by
      rw [h.revuz W hW hWD G hG x hx, key W hW hWD G x]⟩

/-- (9.1) implies the decay condition (1.14) on any `D`. -/
theorem HasDecayBound.decayCondition {μ : Measure (Euc d)} {δ A : ℝ} (h : HasDecayBound μ δ A)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hA : 0 < A) (D : Set (Euc d)) :
    DecayCondition D (μ.restrict D) δ A := by
  refine ⟨hδ0.le, hδ1, hA, fun z _ r hr0 _ => ?_⟩
  rcases hr0.lt_or_eq with hr | hr
  · exact (Measure.restrict_le_self _).trans (h z r hr)
  · subst hr
    rw [ball_zero, measure_empty]
    exact bot_le

/-- **Existence of the PCAF** (Lemma 9.3's `A^µ`): for `µ` with (9.1) and every bounded open `D`, the frozen
PCAF notion `IsRevuzPCAF D µ` is inhabited, by `measurePCAF (µ|_D) D`. -/
theorem exists_isRevuzPCAF_of_hasDecayBound (hd : 2 ≤ d) {μ : Measure (Euc d)} {δ A : ℝ}
    (h : HasDecayBound μ δ A) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hA : 0 < A) {D : Set (Euc d)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) : ∃ Aμ, IsRevuzPCAF D μ Aμ := by
  refine ⟨measurePCAF (μ.restrict D) D, isRevuzPCAF_restrict_iff.mp ?_⟩
  refine isRevuzPCAF_measurePCAF_of_decayCondition hd hD hDb ?_ (h.decayCondition hδ0 hδ1 hA D)
  rw [Measure.restrict_apply' hD.measurableSet, compl_inter_self, measure_empty]

/-! ### Lemma 9.4 -/

/-- On a ball, the Green function `domainGreen` is the explicit `ballGreen`. -/
theorem domainGreen_ball_eq (hd : 2 ≤ d) {q x y : Euc d} {R : ℝ} (hR : 0 < R) (hx : x ∈ ball q R)
    (hy : y ∈ ball q R) : domainGreen (ball q R) x y = ballGreen d q R x y := by
  simp only [domainGreen, exitPotential, integral_fundamentalSolution_exit_ball hd hR hx hy, ballGreen]

/-- **Paper Lemma 9.4**: `G_{B_R(q)}(x,y) ≤ (4/σ_d) |x - y|^{1-d} (R - |x - q|)` for `x ≠ y` in the ball. -/
theorem domainGreen_ball_le (hd : 2 ≤ d) {q x y : Euc d} {R : ℝ} (hR : 0 < R) (hx : x ∈ ball q R)
    (hy : y ∈ ball q R) (hxy : x ≠ y) :
    domainGreen (ball q R) x y ≤ 4 / unitSphereArea d * ‖x - y‖ ^ (1 - (d : ℝ)) * (R - ‖x - q‖) := by
  rw [domainGreen_ball_eq hd hR hx hy]
  have h := ballGreen_le hd hR (ball_subset_closedBall hx) (ball_subset_closedBall hy) hxy
  rw [norm_fundamentalGradient_eq_rpow hd, show -((d : ℝ) - 1) = 1 - (d : ℝ) by ring] at h
  calc ballGreen d q R x y ≤ 4 * (‖x - y‖ ^ (1 - (d : ℝ)) / unitSphereArea d) * (R - ‖x - q‖) := h
    _ = 4 / unitSphereArea d * ‖x - y‖ ^ (1 - (d : ℝ)) * (R - ‖x - q‖) := by ring

/-! ### Lemma 9.5 -/

/-- The Green potential `u_R(x) = ∫_{B_R(0)} G_{B_R(0)}(x,y) dµ(y)` of Lemma 9.5 (with `R = 1 + η`). -/
noncomputable def ballPotential (d : ℕ) (μ : Measure (Euc d)) (R : ℝ) (x : Euc d) : ℝ :=
  ∫ y in ball (0 : Euc d) R, domainGreen (ball (0 : Euc d) R) x y ∂μ

theorem ballPotential_eq (hd : 2 ≤ d) {μ : Measure (Euc d)} {R : ℝ} (hR : 0 < R) {x : Euc d}
    (hx : x ∈ ball (0 : Euc d) R) : ballPotential d μ R x = measureBallGreenPotential d 0 R μ x := by
  unfold ballPotential measureBallGreenPotential
  exact setIntegral_congr_fun measurableSet_ball fun y hy => domainGreen_ball_eq hd hR hx hy

theorem measureBallGreenConst_mono {δ A R R' : ℝ} (hδ1 : δ < 1) (hA : 0 ≤ A) (hR : 0 ≤ R)
    (hRR' : R ≤ R') : measureBallGreenConst d δ A R ≤ measureBallGreenConst d δ A R' := by
  unfold measureBallGreenConst
  have h1 : (2 : ℝ) ^ (-(1 - δ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h2 : (2 * R) ^ (1 - δ) ≤ (2 * R') ^ (1 - δ) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
  have h3 : 0 ≤ 2 ^ ((d : ℝ) - 1) * A / (1 - 2 ^ (-(1 - δ))) :=
    div_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hA) (by linarith)
  have hσ : 0 ≤ unitSphereArea d := mul_nonneg (Nat.cast_nonneg d) measureReal_nonneg
  gcongr

/-- **Paper Lemma 9.5, quantitative**: for `0 < η ≤ 1`, `|u_{1+η}(z)| ≤ K η` on the shell `1 ≤ |z| < 1 + η`,
with `K = measureBallGreenConst d δ A 2` independent of `η`. -/
theorem abs_ballPotential_le_of_shell (hd : 2 ≤ d) {μ : Measure (Euc d)} {δ A : ℝ}
    (h : HasDecayBound μ δ A) (hδ1 : δ < 1) (hA : 0 ≤ A) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    {z : Euc d} (hz : z ∈ ball (0 : Euc d) (1 + η) \ ball (0 : Euc d) 1) :
    |ballPotential d μ (1 + η) z| ≤ measureBallGreenConst d δ A 2 * η := by
  have hR : (0 : ℝ) < 1 + η := by linarith
  rw [ballPotential_eq hd hR hz.1]
  have hz1 : 1 ≤ ‖z‖ := by
    have := hz.2
    rwa [mem_ball, dist_zero_right, not_lt] at this
  have hzR : z ∈ closedBall (0 : Euc d) (1 + η) := ball_subset_closedBall hz.1
  have h1 := abs_measureBallGreenPotential_le_of_shell hd hR hδ1 hA (h.restrict _) hzR (η := η)
    (by rw [sub_zero]; linarith)
  exact h1.trans (mul_le_mul_of_nonneg_right
    (measureBallGreenConst_mono hδ1 hA hR.le (by linarith)) hη0.le)

/-! ### Lemma 9.6 for `α ≤ 0` -/

/-- **(9.10) for `α ≤ 0`** (Paper Lemma 9.6): `∫_{B_ε(x)} |x - y|^{-α} dσ ≤ A ε^{d-δ-α}`. -/
theorem HasDecayBound.lintegral_ball_rpow_le_of_nonpos {σ : Measure (Euc d)} {δ A : ℝ}
    (h : HasDecayBound σ δ A) {α : ℝ} (hα : α ≤ 0) (x : Euc d) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ y in ball x ε, ENNReal.ofReal (‖x - y‖ ^ (-α)) ∂σ ≤
      ENNReal.ofReal (A * ε ^ ((d : ℝ) - δ - α)) := by
  calc ∫⁻ y in ball x ε, ENNReal.ofReal (‖x - y‖ ^ (-α)) ∂σ
      ≤ ∫⁻ _ in ball x ε, ENNReal.ofReal (ε ^ (-α)) ∂σ := by
        refine setLIntegral_mono measurable_const fun y hy => ?_
        refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) ?_ (by linarith))
        rw [mem_ball, dist_eq_norm, norm_sub_rev] at hy
        exact hy.le
    _ = ENNReal.ofReal (ε ^ (-α)) * σ (ball x ε) := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal (ε ^ (-α)) * ENNReal.ofReal (A * ε ^ ((d : ℝ) - δ)) := by
        gcongr
        exact h x ε hε
    _ = ENNReal.ofReal (A * ε ^ ((d : ℝ) - δ - α)) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hε.le _)]
        congr 1
        rw [show (d : ℝ) - δ - α = -α + ((d : ℝ) - δ) by ring, Real.rpow_add hε]
        ring

end ParameterizedWalk
