import ConformalDimension.Radial.PB11Core

/-!
# PB11 scale bound: a good scale with a thin band has a long physical window (deterministic)

The deterministic step of blueprint B Proposition B10.1 at one scale `R` (packet PB11). The clock is abstracted as
a map `τ` (`= tClock ξ a ω`) with inverse `σ` (`= uClock ξ a ω`); the envelope `R(u)` as any `ℝ≥0∞`-valued `Renv`
satisfying the two conclusions of `EnvelopeGeometryStatement.pert` for the perturbed metric `M` (`Λ = e^{ξ c}`).

`thinBand_scale_bound`: at a scale `R` with envelope points `u₋ < u₊` (`e^{ξ u₋} = R e^{−2εK}`, `e^{ξ u₊} = R e^{2εK}`,
written with `E_ε = e^{εK}`), if
(i) `R(u_±) ≤ E_ε` and `Λ ≤ b₁ E_ε`, `Λ b₂ ≤ E_ε`,
(ii) the paddings `[u₋₋, u₋]`, `[u₊, u₊₊]` have physical durations `≥ c_E + 7`,
(iii) the marks are `≤ E_ε` on `t([u₋₋, u₊₊])`,
and `M` has a thin band at scale `R`, then `(b₂ − b₁)R ≤ (t(u₊) − t(u₋) + 2(c_E + 7) + 1)·Λ²E_ε²Δ`.

Proof: (i) places the escape levels in `(b₁R, b₂R)` inside `e^{t(u₋) − c_E} ≤ |x| < e^{t(u₊) + c_E}` (the ball
`B(0, e^{t(u₋) − c_E})` lies in `H•_{b₁R}`; outside `B(0, e^{t(u₊) + c_E})` every point has `M(0, q) ≥ b₂R`, so its
escape level is `≥ b₂R` by the radial escape path, `Hull.le_escLevel_cocompact`); (ii)+(iii) give the marks on the
physical window `[t(u₋) − c_E − 7, t(u₊) + c_E + 7] ⊆ t([u₋₋, u₊₊])`; then `thinBand_window_bound`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ConformalDimension.Radial.PB11

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- **The scale bound** (deterministic step of B10.1 at one scale). -/
theorem thinBand_scale_bound (hd : 2 ≤ d) {M D'' : ContMetric d} (hM : M.IsLength) [ProperSpace M.Space]
    (hD'' : D''.IsLength) {J Λ : ℝ} (hJ : 0 < J) (hΛ : 0 < Λ)
    (hw1 : ∀ x y, J * M.1 (x, y) ≤ Λ * D''.1 (x, y)) (hw2 : ∀ x y, D''.1 (x, y) ≤ Λ * (J * M.1 (x, y)))
    {ξ Θ : ℝ} {w : ℝ → ℝ} {mk : ℝ → ℝ≥0∞} (hmk : ∀ t, mk t = Marks.cellMark D'' Θ ⌈t - Θ⌉ (-ξ * w t))
    {τ σ : ℝ → ℝ} (hτσ : ∀ t, τ (σ t) = t) (hτle : ∀ u t, τ u ≤ t ↔ u ≤ σ t)
    (hleτ : ∀ u t, t ≤ τ u ↔ σ t ≤ u)
    {Renv : ℝ → ℝ≥0∞} {cE : ℝ}
    (hpert : ∀ u, (∀ q : Rd d, Real.exp (τ u + cE) ≤ ‖q‖ →
          ENNReal.ofReal (Real.exp (ξ * u)) ≤ ENNReal.ofReal Λ * Renv u * ENNReal.ofReal (M.1 (0, q))) ∧
        (∀ ρ : ℝ, ENNReal.ofReal Λ * ENNReal.ofReal (Real.exp (ξ * u)) * Renv u ≤ ENNReal.ofReal ρ →
          Metric.ball (0 : Rd d) (Real.exp (τ u - cE)) ⊆ Hull.hullClosed M 0 ρ))
    {R b₁ b₂ Δ Eε um2 um up up2 : ℝ} (hR : 0 < R) (hb₁ : 0 < b₁) (hb : b₁ < b₂) (hΔ : 0 ≤ Δ)
    (hEε : 0 < Eε) (hum : Real.exp (ξ * um) * Eε ^ 2 = R) (hup : Real.exp (ξ * up) = R * Eε ^ 2)
    (hK1 : Λ ≤ b₁ * Eε) (hK2 : Λ * b₂ ≤ Eε)
    (henvm : Renv um ≤ ENNReal.ofReal Eε) (henvp : Renv up ≤ ENNReal.ofReal Eε)
    (hpadL : τ um2 ≤ τ um - (cE + 7)) (hpadR : τ up + (cE + 7) ≤ τ up2)
    (hmarks : ∀ u, um2 ≤ u → u ≤ up2 → mk (τ u) ≤ ENNReal.ofReal Eε)
    (hthin : volume (Icc (b₁ * R) (b₂ * R) ∩ Hull.bigSphereRadii M 0 Δ) = 0) :
    (b₂ - b₁) * R ≤ (τ up - τ um + 2 * (cE + 7) + 1) * (Λ ^ 2 * Eε ^ 2 * Δ) := by
  refine thinBand_window_bound hd hM hD'' hJ hΛ hw1 hw2 hmk hR hb₁ hb hEε.le hΔ ?_ ?_ ?_ hthin
  · -- (H1) points with escape level above `b₁R` lie outside `B(0, e^{t(um) − c_E})`
    intro x hx
    by_contra hcon
    push Not at hcon
    set ρ := Λ * Real.exp (ξ * um) * Eε with hρ
    have hρle : ENNReal.ofReal Λ * ENNReal.ofReal (Real.exp (ξ * um)) * Renv um ≤ ENNReal.ofReal ρ := by
      rw [hρ, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hΛ.le]
      exact mul_le_mul' le_rfl henvm
    have hball := (hpert um).2 ρ hρle
    have hxb : x ∈ Metric.ball (0 : Rd d) (Real.exp (τ um - cE)) := by
      rw [mem_ball_zero_iff]; exact hcon
    have hlev : Hull.escLevel M (cocompact (Rd d)) 0 x ≤ ρ := Hull.mem_hullClosed.1 (hball hxb)
    have hρb : ρ ≤ b₁ * R := by
      have e1 : ρ * Eε = Λ * R := by rw [hρ, ← hum]; ring
      have e2 : Λ * R ≤ b₁ * R * Eε := by nlinarith
      nlinarith
    linarith
  · -- (H2) points with escape level below `b₂R` lie inside `B(0, e^{t(up) + c_E})`
    intro x hx
    by_contra hcon
    push Not at hcon
    have hq : ∀ q : Rd d, ‖x - 0‖ ≤ ‖q - 0‖ → b₂ * R ≤ M.1 (0, q) := by
      intro q hq
      rw [sub_zero, sub_zero] at hq
      have h1 := (hpert up).1 q (hcon.trans hq)
      have h2 : ENNReal.ofReal Λ * Renv up * ENNReal.ofReal (M.1 (0, q)) ≤
          ENNReal.ofReal (Λ * Eε * M.1 (0, q)) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hΛ.le]
        exact mul_le_mul' (mul_le_mul' le_rfl henvp) le_rfl
      have h3 : Real.exp (ξ * up) ≤ Λ * Eε * M.1 (0, q) :=
        (ENNReal.ofReal_le_ofReal_iff (by have := M.nonneg 0 q; positivity)).1 (h1.trans h2)
      rw [hup] at h3
      -- `R E_ε² ≤ Λ E_ε M(0,q)`, so `R E_ε ≤ Λ M(0,q)`, and `Λ b₂ R ≤ E_ε R`
      have h4 : R * Eε ≤ Λ * M.1 (0, q) := by
        have : Eε * (R * Eε) ≤ Eε * (Λ * M.1 (0, q)) := by nlinarith
        exact le_of_mul_le_mul_left this hEε
      have h5 : Λ * (b₂ * R) ≤ Λ * M.1 (0, q) := by nlinarith
      exact le_of_mul_le_mul_left h5 hΛ
    have := Hull.le_escLevel_cocompact M (y := 0) (p := x) (m := b₂ * R) hq
    linarith
  · -- (H3) the marks on the physical window
    intro t ht1 ht2
    have h1 : um2 ≤ σ t := (hτle um2 t).1 (by linarith)
    have h2 : σ t ≤ up2 := (hleτ up2 t).1 (by linarith)
    have := hmarks (σ t) h1 h2
    rwa [hτσ t] at this

end ConformalDimension.Radial.PB11
