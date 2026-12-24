import ChargeContinuity.SkelSDef

/-!
# Templates exist; the smallest facts used by `StS1`

* `exists_tpl`: for `p ≥ 0` and `0 < ρ < R` there is a weight as in `StA6` on `B(0,R)`, equal to `1` on `B̄(0,ρ)`: `w = 1 + g(x)((R-|x|)^{-p} - 1)`, `g` a smooth cutoff near the sphere. (For `p < 0` there is none if `d ≥ 1`: `w ≥ 1` would fail near the boundary. So `p₀` is replaced by `max p₀ 0`.)
* `phi_le`: `φ((1+α)l + η) ≤ φ(l) + α + η`, page 39, also for `l = ∞`.
-/

set_option autoImplicit false
noncomputable section
open TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open scoped ENNReal NNReal ContDiff

namespace ChargeContinuity.SkelS
open ChargeContinuity.Skel

variable {d : ℕ}

theorem nonempty_compl_ball [NeZero d] (R : ℝ) : ((Metric.ball (0 : Space d) R)ᶜ).Nonempty := by
  refine ⟨EuclideanSpace.single 0 |R|, ?_⟩
  simp [le_abs_self]

/-- `dist(x, B(0,R)ᶜ) = R - |x|` for `0 < |x| < R`; `≥` always -/
theorem le_infDist_ball [NeZero d] {R : ℝ} (x : Space d) : R - ‖x‖ ≤ Metric.infDist x (Metric.ball (0 : Space d) R)ᶜ := by
  refine (Metric.le_infDist (nonempty_compl_ball R)).2 fun y hy => ?_
  have h1 : R ≤ ‖y‖ := by simpa using hy
  have h2 : ‖y‖ ≤ ‖x‖ + dist x y := by
    have := norm_le_norm_add_norm_sub x y
    rwa [dist_eq_norm]
  linarith

theorem infDist_ball [NeZero d] {R : ℝ} {x : Space d} (h0 : 0 < ‖x‖) (hx : ‖x‖ < R) : Metric.infDist x (Metric.ball (0 : Space d) R)ᶜ = R - ‖x‖ := by
  refine le_antisymm ?_ (le_infDist_ball x)
  have hR : 0 < R := h0.trans hx
  have hy : (R / ‖x‖) • x ∈ (Metric.ball (0 : Space d) R)ᶜ := by
    have h1 : ‖(R / ‖x‖) • x‖ = R := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_cancel₀ _ h0.ne']
    simp [h1]
  refine (Metric.infDist_le_dist_of_mem hy).trans (le_of_eq ?_)
  have h2 : x - (R / ‖x‖) • x = (1 - R / ‖x‖) • x := by rw [sub_smul, one_smul]
  rw [dist_eq_norm, h2, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by rw [sub_nonpos, one_le_div h0]; exact hx.le)]
  field_simp
  ring

/-- **Templates exist** for every exponent `p ≥ 0` -/
theorem exists_tpl [NeZero d] {p ρ R : ℝ} (hp : 0 ≤ p) (h0 : 0 < ρ) (h : ρ < R) : ∃ w : Space d → ℝ, IsTpl p 0 R w (Metric.closedBall 0 ρ) := by
  have hR : 0 < R := h0.trans h
  set ρ' : ℝ := max ρ (R - 1) with hρ'
  have h1 : ρ' < R := max_lt h (by linarith)
  have h2 : 0 < ρ' := h0.trans_le (le_max_left _ _)
  set σ : ℝ := (ρ' + R) / 2 with hσ
  have h3 : ρ' < σ := by rw [hσ]; linarith
  have h4 : σ < R := by rw [hσ]; linarith
  set g : Space d → ℝ := fun x => Real.smoothTransition ((‖x‖ - ρ') / (σ - ρ')) with hg
  have g0 : ∀ x, ‖x‖ ≤ ρ' → g x = 0 := fun x hx => Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have g1 : ∀ x, σ ≤ ‖x‖ → g x = 1 := fun x hx => Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
  refine ⟨fun x => 1 + g x * ((R - ‖x‖) ^ (-p) - 1), hR, isCompact_closedBall _ _, Metric.closedBall_subset_ball h, ?_, fun x hx => ?_, fun x hx => ?_, R - σ, by linarith, fun x hx hd => ?_⟩
  · intro x hx
    have hx' : ‖x‖ < R := by simpa using hx
    refine ContDiffAt.contDiffWithinAt ?_
    rcases eq_or_ne x 0 with rfl | hne
    · have : (fun x : Space d => 1 + g x * ((R - ‖x‖) ^ (-p) - 1)) =ᶠ[𝓝 0] fun _ => 1 := by
        filter_upwards [Metric.ball_mem_nhds (0 : Space d) h2] with x hx
        rw [g0 x (by simpa using (Metric.mem_ball.1 hx).le), zero_mul, add_zero]
      exact contDiffAt_const.congr_of_eventuallyEq this
    · have hn : ContDiffAt ℝ ∞ (fun x : Space d => ‖x‖) x := contDiffAt_norm ℝ hne
      exact contDiffAt_const.add ((Real.smoothTransition.contDiff.contDiffAt.comp x ((hn.sub contDiffAt_const).div_const _)).mul (((contDiffAt_const.sub hn).rpow_const_of_ne (by linarith)).sub contDiffAt_const))
  · have hx' : ‖x‖ < R := by simpa using hx
    change 1 ≤ 1 + g x * ((R - ‖x‖) ^ (-p) - 1)
    rcases le_or_gt ‖x‖ ρ' with h5 | h5
    · rw [g0 x h5]; simp
    · have h6 : R - 1 ≤ ρ' := le_max_right _ _
      have h7 : 1 ≤ (R - ‖x‖) ^ (-p) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith) (by linarith) (by linarith)
      have h8 : 0 ≤ g x := Real.smoothTransition.nonneg _
      nlinarith [mul_nonneg h8 (sub_nonneg.2 h7)]
  · rw [g0 x ((by simpa using hx : ‖x‖ ≤ ρ).trans (le_max_left _ _)), zero_mul, add_zero]
  · have hx' : ‖x‖ < R := by simpa using hx
    have h5 : σ < ‖x‖ := by linarith [le_infDist_ball (R := R) x]
    change 1 + g x * _ = _
    rw [g1 x h5.le, infDist_ball (by linarith) hx']; ring

/-- the increment of `φ`, page 39 -/
theorem phi_le (l : ℝ≥0∞) {α η : ℝ} (hα : 0 ≤ α) (hη : 0 ≤ η) : phi (ENNReal.ofReal (1 + α) * l + ENNReal.ofReal η) ≤ phi l + α + η := by
  have h1 : ∀ l : ℝ≥0∞, phi l ≤ 1 := fun l => by unfold phi; linarith [ENNReal.toReal_nonneg (a := (1 + l)⁻¹)]
  have h2 : ∀ r : ℝ, 0 ≤ r → phi (ENNReal.ofReal r) = 1 - (1 + r)⁻¹ := fun r hr => by
    rw [phi, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hr, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by linarith)]
  induction l with
  | top =>
    have : phi ⊤ = 1 := by simp [phi]
    linarith [h1 (ENNReal.ofReal (1 + α) * ⊤ + ENNReal.ofReal η)]
  | coe l =>
    obtain ⟨r, hr, hl⟩ : ∃ r : ℝ, 0 ≤ r ∧ ENNReal.ofReal r = l := ⟨l, l.2, ENNReal.ofReal_coe_nnreal⟩
    rw [← hl, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (by positivity) hη, h2 _ (by positivity), h2 _ hr]
    have a1 : 0 < 1 + r := by linarith
    have a2 : 0 < 1 + ((1 + α) * r + η) := by positivity
    have : (1 + r)⁻¹ - (1 + ((1 + α) * r + η))⁻¹ = (α * r + η) / ((1 + r) * (1 + ((1 + α) * r + η))) := by field_simp; ring
    have a3 : (α * r + η) / ((1 + r) * (1 + ((1 + α) * r + η))) ≤ α + η := by
      rw [div_le_iff₀ (by positivity)]
      have b1 : α * r + η ≤ (α + η) * (1 + r) := by nlinarith
      have b2 : (1 + r) * 1 ≤ (1 + r) * (1 + ((1 + α) * r + η)) := by gcongr; nlinarith [mul_nonneg hα hr]
      nlinarith [add_nonneg hα hη]
    linarith

end ChargeContinuity.SkelS
