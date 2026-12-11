import LBMHigherDim.GMC.Moments.Inputs

/-!
# The MOM components left as named inputs (precise statements; packet LBM-MOM, "leave it as a named input")

Each `def … : Prop` below is a statement of the blueprint that block MOM did not finish, stated exactly as its consumers need
it. The tools for each are proved in this folder (see the report `planning/reports/LBM-MOM.md`):

* `NegMomentGMC d α` — blueprint L1B, Thm L1B.5(a)–(c) (GMC-13): `E µ(B(z,r))^{−q} < ∞` for every `q > 0`.
  Tools: Kahane for Laplace transforms with independent copies (`integral_exp_neg_chaosMass_le`, `IsCGField.pi`),
  Prop L1B.4 (`lintegral_rpow_neg_lt_top_of_smoothing`), the GMC limit (`IsGMCLimitOf`).
* `BallBoundGS d α` — blueprint L1, Lemma A.2 uniformly over the Gram–Schmidt approximations (`n ∈ ℕ ∪ {∞}`).
  Missing: Doob's `L^q` maximal inequality for `q = q_* ∈ (1, 2d/α²)` and Prop L1.10 (`µ_{(n)}(A) = E[µ(A) | 𝓕_n]`, GMC2).
* `NEGStatement d γ` — blueprint L1B, Thm L1B.10 (GMC-14, NEG): `E ⊗ E₀ [F̄_t^{−q}] < ∞` for the clock `F̄` of
  `h̄ = h − β log|·|`, `β < Q`. Missing: the clock smoothing inequality (Thm L1B.8: strong Markov at exit times, Brownian
  scaling, Thm L2.B convergence of the clock approximations), Lemma L1B.9.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

/-- **Negative moments of the canonical GMC** (blueprint L1B, Thm L1B.5(a)–(c); GMC-13). -/
def NegMomentGMC (d : ℕ) (α : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
    IsNormalizedLGF h P → ∀ q : ℝ, 0 < q → ∀ (z : Rd d) (r : ℝ), 0 < r →
      ∫⁻ ω, canonGMC α (h ω) (ball z r) ^ (-q) ∂P < ⊤

/-- **Lemma A.2 uniformly over the Gram–Schmidt approximations** (blueprint L1, Lemma A.2; GMC-6). -/
def BallBoundGS (d : ℕ) (α : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
    IsNormalizedLGF h P → ∀ᵐ ω ∂P, ∀ a : ℝ, a < d + α ^ 2 / 2 - Real.sqrt (2 * d) * α → ∀ R : ℝ, 0 < R →
      ∃ C : ℝ, ∀ n : ℕ, ∀ x ∈ closedBall (0 : Rd d) R, ∀ r ∈ Ioc (0 : ℝ) 1,
        gsGMC α n (h ω) (ball x r) ≤ ENNReal.ofReal (C * r ^ a)

/-- **NEG** (blueprint L1B, Thm L1B.10; GMC-14): for the LBM parameter `γ`, `α = alpha d γ`, `Q = coupling d γ` and every
`β < Q`, the clock of `h̄ = h − β log|·|` from `0` has negative moments of every order at every fixed time. -/
def NEGStatement (d : ℕ) (γ : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
    IsNormalizedLGF h P → ∀ β : ℝ, β < GMCTilings.coupling d γ → ∀ t : ℝ≥0, 0 < t → ∀ q : ℝ, 0 < q →
      ∫⁻ ω, ∫⁻ b, pcafClock (gmcLog (GMCTilings.alpha d γ) β 0 (h ω)) b t ^ (-q) ∂(bm 0) ∂P < ⊤

end LBMHigherDim
