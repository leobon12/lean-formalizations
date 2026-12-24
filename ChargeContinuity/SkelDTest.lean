import ChargeContinuity.SkelDSeam2

/-!
# Tests of `StD1` to `StD9`

Extreme cases: `badLev_true` (`StD2`: without a condition on `v` no level is bad, so the statement is not false for geometric reasons; both kinds of level functions), `cone_point` (`StD3`: the balls in which `y_j` lies are in the cone and in the shell, also for `κ = 1/2`), `regPt_window` (`StD4`: the simple form follows from the window form), `spans_zero` (`StD6` for `n = 0`),
`join_self` (`StD1` for `x = y`), `isRun_refl` (a one-point path is a guarded path), `isOpt_pos` (an optimizing path has `Z < ∞`), `not_isOpt_top` (if all distances are infinite, there is none; so `exists_opt` in `StD7` has content).
Numbers: `trial_count` (`StD9`), `reg_of_exit` (`StD8`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist intSetDist)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.Skel.DSeam

variable {d : ℕ}

/-- `StD2`: every level of the middle half is taken in the ball -/
theorem badLev_true {ϑ : Space d → ℝ} {y : Space d} {k : ℕ} (h : LevFn y k ϑ) : badLev ϑ y k (fun _ => True) = ∅ := by
  have hk := msh_pos k
  refine eq_empty_of_forall_notMem fun σ hσ => hσ.2 ?_
  have h1 : |σ - ϑ y| ≤ msh k / 2 := abs_le.2 ⟨by linarith [hσ.1.1], by linarith [hσ.1.2]⟩
  rcases h with ⟨i, rfl⟩ | ⟨rfl, hy⟩
  · refine ⟨y + EuclideanSpace.single i (σ - y i), ?_, by simp, trivial⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, PiLp.norm_single, Real.norm_eq_abs]; linarith
  · have hy0 : 0 < ‖y‖ := by linarith
    have hσ0 : 0 ≤ σ := by linarith [(abs_le.1 h1).1]
    refine ⟨(σ / ‖y‖) • y, ?_, by simp only [norm_smul, Real.norm_eq_abs]; rw [abs_of_nonneg (by positivity)]; field_simp, trivial⟩
    have e : (σ / ‖y‖) • y - y = ((σ - ‖y‖) / ‖y‖) • y := by rw [sub_div, sub_smul, div_self hy0.ne', one_smul]
    rw [Metric.mem_ball, dist_eq_norm, e, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hy0, div_mul_cancel₀ _ hy0.ne']; linarith

/-- `StD3`: the place of `y_j` -/
theorem cone_point {x e y : Space d} {κ : ℝ} (he : ‖e‖ = 1) (hκ' : κ ≤ 1 / 2) {j : ℕ} (h : ‖y - (x + msh j • e)‖ ≤ κ * msh j) : y ∈ Cone x e κ ∧ msh j / 4 ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ 2 * msh j := by
  have hj := msh_pos j
  have h1 : ‖msh j • e‖ = msh j := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg hj.le]
  have e1 : y - (x + msh j • e) = y - x - msh j • e := by abel
  rw [e1] at h
  have h2 : κ * msh j ≤ msh j / 2 := by nlinarith
  have h3 := norm_sub_norm_le (msh j • e) (y - x)
  have h4 := norm_sub_norm_le (y - x) (msh j • e)
  rw [norm_sub_rev (msh j • e) (y - x)] at h3
  exact ⟨⟨msh j, hj.le, h⟩, by linarith, by linarith⟩

/-- `StD4`: the simple form `T(r) ≤ M r^{c/(2K')}` for `r ≤ u²` is a case of the window form -/
theorem regPt_window {T : ℝ → ℝ} {c u M r E : ℝ} (hc : 0 ≤ c) (hr : 0 < r) (hr1 : r ≤ 1) (hu : 0 < u) (hru : r ≤ u ^ 2) (hrE : r ≤ E) (hM : T u ≤ M) (hM0 : 0 ≤ M)
    (h : ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ ≤ E → r₁ ^ (7 / 8 : ℝ) ≤ r₂ → r₂ ≤ u → T r₁ ≤ (r₁ / r₂) ^ c * T r₂) : T r ≤ M * r ^ (c / 2) := by
  have h1 : r ^ (1 / 2 : ℝ) ≤ u := by
    calc r ^ (1 / 2 : ℝ) ≤ (u ^ 2) ^ (1 / 2 : ℝ) := by gcongr
      _ = u := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hu.le]
  have h2 : r ^ (7 / 8 : ℝ) ≤ u := (Real.rpow_le_rpow_of_exponent_ge hr hr1 (by norm_num)).trans h1
  have h3 : r / u ≤ r ^ (1 / 2 : ℝ) := by
    rw [div_le_iff₀ hu]
    calc r = r ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hr]; norm_num
      _ ≤ _ := by gcongr
  have h4 : (r / u) ^ c ≤ r ^ (c / 2) := by
    calc (r / u) ^ c ≤ (r ^ (1 / 2 : ℝ)) ^ c := by gcongr
      _ = r ^ (c / 2) := by rw [← Real.rpow_mul hr.le]; congr 1; ring
  calc T r ≤ (r / u) ^ c * T u := h r u hr hrE h2 le_rfl
    _ ≤ (r / u) ^ c * M := by gcongr
    _ ≤ r ^ (c / 2) * M := by gcongr
    _ = _ := mul_comm _ _

/-- `StD6` for `n = 0`: the empty set of indices -/
theorem spans_zero (Q : ℕ → Prop) : ∃ I : Finset ℕ, I ⊆ Finset.Icc 0 (2 * 0) ∧ ((0 : ℕ) : ℝ) / 2 ≤ I.card ∧ ∀ i ∈ I, Q i := ⟨∅, by simp, by simp, by simp⟩

/-- `StD1` for `x = y`: internal distances of a point of the set to itself are `0` -/
theorem join_self (M : ExtMetric (Space d)) (x : Space d) (k : ℕ) (c : ℝ≥0∞) : intDist M (Metric.ball x (5 * msh k)) x x ≤ c := by
  have hx : x ∈ Metric.ball x (5 * msh k) := Metric.mem_ball_self (mul_pos (by norm_num) (msh_pos k))
  have hc : M.IsCurve (fun _ => x) 0 0 := ⟨le_rfl, continuousOn_const⟩
  refine (Tkt.intDist_le_len' hc (fun _ _ => hx) le_rfl le_rfl le_rfl).trans ?_
  have : M.len (fun _ => x) 0 0 = 0 := eVariationOn.subsingleton _ (by simp)
  rw [this]; exact bot_le

/-- a one-point path with any nondecreasing length -/
theorem isRun_refl (M : ExtMetric (Space d)) (E F : Set (Space d)) (K : ℝ) (P : ℝ → Space d) (ℓ : ℝ → ℝ) (s : ℝ) : IsRun M E F K P ℓ s s := by
  have h : ∀ {u v : ℝ}, s ≤ u → u ≤ v → v ≤ s → u = s ∧ v = s := fun h1 h2 h3 => ⟨le_antisymm (h2.trans h3) h1, le_antisymm h3 (h1.trans h2)⟩
  refine ⟨le_rfl, by simp, by simp, fun u v h1 h2 h3 _ => ?_, fun u v h1 h2 h3 _ _ => ?_⟩
  · obtain ⟨h5, h6⟩ := h h1 h2 h3
    rw [h5, h6]
    have h0 : M.len P s s = 0 := eVariationOn.subsingleton _ (by simp)
    exact ⟨⟨⟨le_rfl, by simp⟩, by rw [h0]; exact ENNReal.zero_ne_top⟩, by rw [h0]; exact bot_le⟩
  · obtain ⟨h5, h6⟩ := h h1 h2 h3
    rw [h5, h6]; simp

section Zt
variable [NeZero d]

/-- an optimizing path of finite weighted length forces `Z < ∞` -/
theorem isOpt_pos {M : ExtMetric (Space d)} {w : Space d → ℝ} {Pw : ℝ} {P : ℝ → Space d} {u v : ℝ} (h : IsOpt M w Pw P u v) (hf : wlen M w P u v < ∞) : Zt M w Pw < ∞ := by
  rw [h.attained] at hf
  refine lt_top_iff_ne_top.2 fun h1 => ?_
  rw [h1, ENNReal.top_mul (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (sub_pos.2 h.lt) _)).ne'] at hf
  exact lt_irrefl _ hf

/-- if different points have infinite distance there is no optimizing path -/
theorem not_isOpt_top {M : ExtMetric (Space d)} (hM : ∀ x y, x ≠ y → M (x, y) = ∞) (w : Space d → ℝ) (Pw : ℝ) (P : ℝ → Space d) (u v : ℝ) : ¬ IsOpt M w Pw P u v := fun h => by
  have h1 : P u ≠ P v := fun h1 => by have := h.lt; rw [h1] at this; exact lt_irrefl _ this
  exact h.finite (top_le_iff.1 ((hM _ _ h1).ge.trans (M.le_len P h.curve.1)))

end Zt

/-- `StD9`: `J` trials, each with success probability `≥ q`, joint failure `≤ ∏ P(E_l)^{1/2}` -/
theorem trial_count {q p' : ℝ} {J : ℕ} (hq : q ≤ 1) (hp : 0 < p') (hJ : Real.log (1 / p') ≤ q * J / 2) : ((1 - q) ^ (1 / 2 : ℝ)) ^ J ≤ p' := by
  have h1 : 1 - q ≤ Real.exp (-q) := by linarith [Real.add_one_le_exp (-q)]
  calc ((1 - q) ^ (1 / 2 : ℝ)) ^ J ≤ (Real.exp (-q) ^ (1 / 2 : ℝ)) ^ J := by gcongr
    _ = Real.exp (-(q * J / 2)) := by rw [← Real.exp_mul, ← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (Real.log p') := Real.exp_le_exp.2 (by rw [one_div, Real.log_inv] at hJ; linarith)
    _ = p' := Real.exp_log hp

/-- `StD8`: an exit from `x` to distance `2^{-k}` of cost `≤ e^{B - c'k log 2}` and the exit bound of `StD1` with `ε = c' log 2/4` give (4.1) at the level `k ≥ 4B/(c' log 2)`, with the margin `c'/(2b)`, `H = 0` -/
theorem reg_of_exit {χ : ℝ → ℝ} {t b c' B h : ℝ} {k : ℕ} (ht : 0 < t) (htb : t ≤ b) (hc : 0 < c') (hk : B ≤ c' / 4 * (k * Real.log 2)) (hex : Real.exp (-(c' * Real.log 2 / 4 * k)) * msh k ^ χ t * Real.exp (t * h) ≤ Real.exp (B - c' * (k * Real.log 2))) :
    h ≤ (chg χ t - c' / (2 * b)) * (k * Real.log 2) + 0 := by
  have hr := msh_pos k
  have hlr : Real.log (msh k) = -(k * Real.log 2) := by rw [msh, Real.log_pow, Real.log_inv]; ring
  have h1 := Real.log_le_log (by positivity) hex
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_exp, Real.log_exp, Real.log_rpow hr, hlr] at h1
  have hκ0 : 0 ≤ (k : ℝ) * Real.log 2 := by positivity
  have e0 : c' * Real.log 2 / 4 * k = c' / 4 * (k * Real.log 2) := by ring
  rw [e0] at h1
  set κ : ℝ := k * Real.log 2
  have h2 : t * h ≤ χ t * κ - c' / 2 * κ := by nlinarith
  have h3 : h ≤ (χ t * κ - c' / 2 * κ) / t := by rw [le_div_iff₀ ht]; linarith
  have h4 : c' / (2 * b) ≤ c' / 2 / t := by rw [div_div]; gcongr
  have h5 : (χ t * κ - c' / 2 * κ) / t = (chg χ t - c' / 2 / t) * κ := by rw [chg]; field_simp
  rw [add_zero]
  refine h3.trans (h5.le.trans ?_)
  gcongr

end ChargeContinuity.Skel.DSeam
