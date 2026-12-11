import LBMHigherDim.PCAF.Paths
import GMCTilings.Clock.Approx

/-!
# The Brownian-motion facts used by the PCAF block (named input `PCAFBMFacts d`)

The block BM (packet LBM-BM, `LBMHigherDim/Brownian/`) proves these facts about `bm x` (the law of standard Brownian motion with
generator `½Δ` started at `x`); they were not on disk when this block was written, so the PCAF theorems take the ONE named input
`PCAFBMFacts d` as a hypothesis (packet LBM-PCAF). Each component is the exact statement of a blueprint item:

* `BMMarkovPlus d` — the Markov property at a fixed time `t` for `𝓕⁺_t`-measurable weights (the constant-time case of the strong
  Markov property at `𝓕⁺`-stopping times, [KS91, Thm 2.6.15], blueprint L2 §Brownian motion);
* `BMOccupation d` — the occupation formula of the ball (Lemma L2.6(d));
* `GreenBallFacts d` — the analytic facts on the Green function `G_R` (Lemma L2.6(a)–(c));
* `BMScaling d` — Brownian scaling (used in Theorem L2.10(g));
* `BMReversal d` — time reversal under `P_Leb` (Lemma L2.11, used in Theorem L2.10(h)).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

/-- The Markov property of `bm` at a fixed time for `𝓕⁺_t`-measurable weights: `E_x[g · Φ(θ_t B)] = E_x[g · E_{B_t}[Φ]]` for
`g ≥ 0` `𝓕⁺_t`-measurable and `Φ ≥ 0` Borel ([KS91, Thm 2.6.15] at the constant stopping time `t`). -/
def BMMarkovPlus (d : ℕ) : Prop :=
  ∀ (x : Euc d) (t : ℝ≥0) (g : BrownianPath d → ℝ≥0∞), Measurable[pathSigmaPlus d t] g →
    ∀ Φ : BrownianPath d → ℝ≥0∞, Measurable Φ →
      ∫⁻ ω, g ω * Φ (shiftPath t ω) ∂(bm x) = ∫⁻ ω, g ω * ∫⁻ ω', Φ ω' ∂(bm (ω t)) ∂(bm x)

/-- The occupation formula of the ball (Lemma L2.6(d)): for `x ∈ B(0,R)` and Borel `f ≥ 0`,
`E_x ∫_0^{τ_R} f(B_s) ds = ∫ G_R(x,y) f(y) dy`. -/
def BMOccupation (d : ℕ) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ x ∈ Metric.ball (0 : Euc d) R, ∀ f : Euc d → ℝ≥0∞, Measurable f →
    ∫⁻ ω, (∫⁻ s in Ioi (0 : ℝ), (if ENNReal.ofReal s < exitBall R ω then f (ω s.toNNReal) else 0)) ∂(bm x) =
      ∫⁻ y, greenBall d R x y * f y

/-- The analytic facts on `G_R` (Lemma L2.6(a)–(c)): finite and continuous off the diagonal; `G_R ≤ C φ_d(|x−y|)`; a Lipschitz
bound in `y` away from `x`. -/
def GreenBallFacts (d : ℕ) : Prop :=
  ∀ R : ℝ, 0 < R →
    ((∀ x y : Euc d, x ≠ y → greenBall d R x y ≠ ⊤) ∧
      ContinuousOn (fun p : Euc d × Euc d => greenBall d R p.1 p.2) {p | p.1 ≠ p.2}) ∧
    (∃ C : ℝ, ∀ x y : Euc d, x ≠ y → greenBall d R x y ≤ ENNReal.ofReal (C * greenProfile d ‖x - y‖)) ∧
    (∃ L : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ x y y' : Euc d, (∀ z ∈ segment ℝ y y', δ ≤ ‖x - z‖) →
      |(greenBall d R x y).toReal - (greenBall d R x y').toReal| ≤ L * δ ^ (-(d : ℝ)) * ‖y - y'‖)

/-- Brownian scaling: under `P_x`, `c⁻¹(B_{c²·} − z)` (GMCTilings' `scalePath z c`) has law `P_{c⁻¹(x−z)}`. -/
def BMScaling (d : ℕ) : Prop :=
  ∀ (z x : Euc d) (c : ℝ≥0), 0 < c → (bm x).map (GMCTilings.scalePath z c) = bm (((c : ℝ)⁻¹) • (x - z))

/-- Time reversal under `P_Leb = ∫ P_x dx` (Lemma L2.11): `(B_{(T−s)₊})_s` and `(B_{s∧T})_s` have the same law. -/
def BMReversal (d : ℕ) : Prop :=
  ∀ (T : ℝ≥0) (Ψ : BrownianPath d → ℝ≥0∞), Measurable Ψ →
    ∫⁻ x, ∫⁻ ω, Ψ (PCAF.revPath T ω) ∂(bm x) = ∫⁻ x, ∫⁻ ω, Ψ (PCAF.stopPath T ω) ∂(bm x)

/-- **The named input of the PCAF block**: the Brownian-motion facts it uses (discharged by the block BM). -/
def PCAFBMFacts (d : ℕ) : Prop :=
  BMMarkovPlus d ∧ BMOccupation d ∧ GreenBallFacts d ∧ BMScaling d ∧ BMReversal d

end LBMHigherDim
