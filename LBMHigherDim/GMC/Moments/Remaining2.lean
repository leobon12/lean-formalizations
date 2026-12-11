import LBMHigherDim.GMC.Moments.ScaleBound

/-!
# The Appendix-A statements of LBM-MOM2 left open (precise statements; not used by slice L3)

* `GMCLowerBoundAt d α` — blueprint L1, Lemma A.1 (b) / Corollary L1B.6 (lower bound at a point, every `β < Q_α`).
  Route: as `ae_canonGMC_ball_dyadic_le` with `negMomentGMC` (`E Ψ_α(h)(B(0,1))^{−p} < ∞`) for the rescaled mass and the
  Gaussian lower tail (symmetric to `measure_le_exp_sphereAvg_le`); for `β < 0` the balls `B(x + (3/4)2^{−n}e₁, 2^{−n−2})`.
* `GMCLogBallBound d α` — blueprint L1, Lemma A.3 (uniform bound for `µ_{h − β log|·|, α}` on `B(0,R)`).
  Route: Lemma A.2 (`ae_isLocalPowerBound_canonGMC_of_subcritical`) away from `0`, `ae_gmcLog_ball_le_rpow` at `0`, and the
  shells `Σ_{n,k}` of the blueprint with `ae_scale_dyadic_le`'s single-index Borel–Cantelli.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

/-- **Lemma A.1 (b)** (GMC-7, lower bound at a point; blueprint L1, Lemma A.1 (b), Corollary L1B.6). -/
def GMCLowerBoundAt (d : ℕ) (α : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
    IsNormalizedLGF h P → ∀ β : ℝ, β < gmcQ d α → ∀ x : Rd d, ∀ᵐ ω ∂P, ∀ ε' : ℝ, 0 < ε' →
      ∃ C : ℝ, 0 < C ∧ ∀ r ∈ Ioc (0 : ℝ) 1,
        ENNReal.ofReal (C * r ^ ((d : ℝ) + α ^ 2 / 2 - α * β + ε')) ≤ gmcLog α β x (h ω) (ball x r)

/-- **Lemma A.3** (GMC-7; blueprint L1, Lemma A.3): a.s. `µ_{h − β log|·|, α}(B(x,r)) ≤ C r^{a_{α,β} − ε'}` for
`x ∈ B(0,R)`, `r ∈ (0,1]`, `a_{α,β} = d + α²/2 − max(β, √(2d)) α`. -/
def GMCLogBallBound (d : ℕ) (α : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
    IsNormalizedLGF h P → ∀ β : ℝ, β < gmcQ d α → ∀ R : ℝ, 0 < R → ∀ᵐ ω ∂P, ∀ ε' : ℝ, 0 < ε' →
      ∃ C : ℝ, ∀ x ∈ ball (0 : Rd d) R, ∀ r ∈ Ioc (0 : ℝ) 1,
        gmcLog α β 0 (h ω) (ball x r) ≤
          ENNReal.ofReal (C * r ^ ((d : ℝ) + α ^ 2 / 2 - max β (Real.sqrt (2 * d)) * α - ε'))

end LBMHigherDim
