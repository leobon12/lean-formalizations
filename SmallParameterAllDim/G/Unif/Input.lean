import HigherDimLQGContinuity.MarginalEuclid.Holder
import HigherDimLQGContinuity.Param.Defs
import HigherDimLQGMetric.Shell.Defs

/-!
# The unit-scale input of G §3 (packet PG-IN of `planning/PLAN-G.md`)

An internal interface (in the style of HigherDimLQGContinuity's `Core/Interfaces.lean`), not source-facing: the
unit-scale uniform moments of the mean-log normalized metric `rho D` (G (3.1)) that G §3's scaling argument (packet PG-SC,
`G/Unif/Scale.lean`) turns into the uniform estimates of Lemma 3.1 / Proposition 3.2. It replaces G's fixed-parameter
`K(P)` and the entropy bootstrap of §3.3 (PLAN-G finding PG-S1). Providers: d ≥ 3 PG-IN3 (`G/Unif/InputHigh.lean`, from
HigherDimLQGContinuity), d = 2 PG-IN2 (`G/Unif/InputTwo.lean`, from route R2's RB-FAT2).

* a fixed Hölder exponent `β ∈ (0, 1)` (PLAN-G PG-S3: one fixed β suffices);
* a window `(0, ξ₁]` of subcritical parameters with log-integrability of `D(0, e₁)` (G (3.1), (iv));
* Hölder moments of every order `p ≥ 1` on `B̄₄`, on order-dependent windows `(0, min ξ₁ ξp]`;
* inverse moments of every order `q > 0` of the crossing distance of every annulus `B̄(z, r₂) ∖ B(z, r₁)`, on
  order-dependent windows (both providers deliver per-order windows; PLAN-G §1 R1 "Moment-order windows").

Conventions (HigherDimLQGContinuity ruling N5): moments are `lintegral`s; inverse moments are `[0, ∞]`-valued.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace SmallParameterAllDim.G

open HigherDimLQGMetric HigherDimLQGContinuity
open HigherDimLFPP (Rd e₁)

/-- Unit-scale uniform moments of the mean-log normalized metric `rho D` (the input of G §3): a fixed Hölder exponent β,
log-integrability on a window `(0, ξ₁]`, and moments of every order on order-dependent windows `(0, min ξ₁ ξp]`. -/
structure UnitScaleInput (d : ℕ) (ξ₁ β : ℝ) : Prop where
  pos : 0 < ξ₁
  beta_pos : 0 < β
  beta_lt : β < 1
  sub : ∀ ξ ∈ Ioc (0 : ℝ) ξ₁, ξ ∈ subcritSet d
  logInt : ∀ ξ ∈ Ioc (0 : ℝ) ξ₁, ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
    Integrable (fun g => Real.log ((D g).1 (0, e₁ d))) (normLGFLaw d)
  holder : ∀ p : ℝ, 1 ≤ p → ∃ ξp C : ℝ, 0 < ξp ∧ ∀ ξ ∈ Ioc (0 : ℝ) (min ξ₁ ξp), ∀ D : DistRd d → ContMetric d,
    IsStrongExpMetric d ξ (distExp d ξ) D →
      ∫⁻ g, holderConstRd (rho D g).1 (Metric.closedBall 0 4) β ^ p ∂(normLGFLaw d) ≤ ENNReal.ofReal C
  cross : ∀ (z : Rd d) (r₁ r₂ q : ℝ), 0 < r₁ → r₁ < r₂ → 0 < q → ∃ ξq K : ℝ, 0 < ξq ∧
    ∀ ξ ∈ Ioc (0 : ℝ) (min ξ₁ ξq), ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      ∫⁻ g, (HigherDimLQGMetric.acrossDist (rho D g) z r₁ r₂)⁻¹ ^ q ∂(normLGFLaw d) ≤ ENNReal.ofReal K

end SmallParameterAllDim.G
