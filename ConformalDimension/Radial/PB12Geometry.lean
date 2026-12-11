import ConformalDimension.Radial.Interfaces

/-!
# Geometry at a good index (packet PB-12, part 4; blueprint B §B11 "Geometry at a good index")

Deterministic: from the two envelope consequences of `EnvelopeGeometryStatement.pert` at the points `u⁻ < u⁺` (exterior
lower bound `e^{ξu⁻} ≤ e^{κ} R(u⁻) M(0, q)` for `|q| ≥ e^{t⁻ + c_E}`, and the ball inclusion
`B^E(0, e^{t⁺ − c_E}) ⊆ H•_ρ(0; M)` once `e^{κ} e^{ξu⁺} R(u⁺) ≤ ρ`) with `R(u^±) ≤ e^{εK}`, and from `F_*^{(b)}(0, j)`:
`v_j^{(b)}(M, 0; R₀) ≤ η + 128 e^{t⁻ + c_E} / e^{t⁺ − c_E}` (`vWeight_le_of_good`), provided
`64 b r_j < e^{ξu⁻ − κ − εK}` and `e^{κ} e^{ξu⁺} e^{εK} < u_j/2`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ConformalDimension.Radial.PB12

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open ConformalDimension.Hull ConformalDimension.Graph

variable {d : ℕ}

/-- An exterior lower bound `D(0, q) ≥ m > ρ` for `|q| ≥ e^T` gives `out₀ H•_ρ(0) ≤ e^T`. -/
theorem outRad_hullClosed_le {M : ContMetric d} {T m ρ : ℝ} (hρm : ρ < m)
    (h : ∀ q : Rd d, Real.exp T ≤ ‖q‖ → m ≤ M.1 (0, q)) : outRad 0 (hullClosed M 0 ρ) ≤ Real.exp T := by
  have hsub := hullClosed_subset_ball (D := M) (y := 0) (R := Real.exp T) hρm (fun q hq => h q (by simpa using hq))
  refine outRad_le (Real.exp_pos T).le fun z hz => ?_
  have := hsub hz
  rw [Metric.mem_ball, dist_eq_norm] at this
  exact this.le

/-- A Euclidean ball inside `H•_ρ(0)` with `ρ < ρ'` bounds `in₀ H°_{ρ'}(0)` from below (proper metric, `d ≥ 1`). -/
theorem exp_le_inRad_hullOpen (hd : 0 < d) {M : ContMetric d} [ProperSpace M.Space] {T ρ ρ' : ℝ} (hρ : ρ < ρ')
    (h : Metric.ball (0 : Rd d) (Real.exp T) ⊆ hullClosed M 0 ρ) : Real.exp T ≤ inRad 0 (hullOpen M 0 ρ') := by
  obtain ⟨q, hq⟩ := exists_notMem_hullClosed (D := M) hd 0 ρ'
  exact le_inRad (fun h' => hq (hullOpen_subset_hullClosed 0 ρ' h')) (Real.exp_pos T).le
    (h.trans (hullClosed_subset_hullOpen hρ))

/-- Under `F_*^{(b)}(0, j)`, `v_j^{(b)} ≤ η + 128 U / V` for `out ≤ U`, `0 < V ≤ in`. -/
theorem vWeight_le_of_fStarB {M : ContMetric d} {α ζ η R₀ b : ℝ} {j : ℤ} (hF : FStarB M α ζ R₀ b j 0) {U V : ℝ}
    (hU0 : 0 ≤ U) (hU : outRad 0 (hullClosed M 0 (64 * b * rScale α R₀ j)) ≤ U) (hV0 : 0 < V)
    (hV : V ≤ inRad 0 (hullOpen M 0 (uScale α ζ R₀ j / 2))) : vWeight M α ζ η R₀ b j 0 ≤ η + 128 * U / V := by
  unfold vWeight vFormula
  simp only [hF, ↓reduceIte, mul_zero, add_zero]
  refine (min_le_right _ _).trans ?_
  have : outRad 0 (hullClosed M 0 (64 * b * rScale α R₀ j)) / inRad 0 (hullOpen M 0 (uScale α ζ R₀ j / 2)) ≤
      U / V :=
    div_le_div₀ hU0 hU hV0 hV
  rw [mul_div_assoc, mul_div_assoc]
  linarith

/-- **Geometry at a good index** (deterministic; `M` proper, `d ≥ 1`). -/
theorem vWeight_le_of_good (hd : 0 < d) {M : ContMetric d} [ProperSpace M.Space] {α ζ η R₀ b ξ κ cE εK : ℝ}
    {j : ℤ} {uM uP tM tP : ℝ} {RM RP : ℝ≥0∞} (hF : FStarB M α ζ R₀ b j 0)
    (hb1 : ∀ q : Rd d, Real.exp (tM + cE) ≤ ‖q‖ →
      ENNReal.ofReal (Real.exp (ξ * uM)) ≤ ENNReal.ofReal (Real.exp κ) * RM * ENNReal.ofReal (M.1 (0, q)))
    (hb2 : ∀ ρ : ℝ, ENNReal.ofReal (Real.exp κ) * ENNReal.ofReal (Real.exp (ξ * uP)) * RP ≤ ENNReal.ofReal ρ →
      Metric.ball (0 : Rd d) (Real.exp (tP - cE)) ⊆ hullClosed M 0 ρ)
    (hRM : RM ≤ ENNReal.ofReal (Real.exp εK)) (hRP : RP ≤ ENNReal.ofReal (Real.exp εK))
    (hout : 64 * b * rScale α R₀ j < Real.exp (ξ * uM - κ - εK))
    (hin : Real.exp κ * Real.exp (ξ * uP) * Real.exp εK < uScale α ζ R₀ j / 2) :
    vWeight M α ζ η R₀ b j 0 ≤ η + 128 * Real.exp (tM + cE) / Real.exp (tP - cE) := by
  refine vWeight_le_of_fStarB hF (Real.exp_pos _).le ?_ (Real.exp_pos _) ?_
  · refine outRad_hullClosed_le hout fun q hq => ?_
    have h1 := (hb1 q hq).trans (mul_le_mul_left (mul_le_mul_right hRM _) _)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)] at h1
    have h2 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      (M.nonneg _ _))).1 h1
    have hpos : 0 < Real.exp κ * Real.exp εK := mul_pos (Real.exp_pos _) (Real.exp_pos _)
    have e : Real.exp (ξ * uM - κ - εK) = Real.exp (ξ * uM) / (Real.exp κ * Real.exp εK) := by
      rw [← Real.exp_add, ← Real.exp_sub]; ring_nf
    rw [e, div_le_iff₀ hpos]
    linarith
  · refine exp_le_inRad_hullOpen hd hin (hb2 _ ?_)
    rw [ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
      ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact mul_le_mul_right hRP _

end ConformalDimension.Radial.PB12
