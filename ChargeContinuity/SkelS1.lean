import ChargeContinuity.SkelSNd
import ChargeContinuity.SkelPDef
import ChargeContinuity.SkelDDef

/-!
# The statements `StS1`, `StS2` (Section 8: increments): exact statements; the calibrated units exist

`StS1` and `StS2` are the only steps of Sections 8, 9 which speak about the calibration `E log Z_t = 0` (4.11). Order of the constants (`SNode`), the same as in Section 7 (`RNode`): `K` → `p₀`, `p₁` → `χ`, `I = [a,b]` → `b₀` → the family with `β`, `θ`, `R` (`IsWork`) → the data of the calibration → (`StS2`: the density `φ` of the averages) →
the exponent `p'` → the template with exponent `p ≥ p'`, the test function or the regularity data → `Ψ ∈ 𝒯` → the noise, `s`, `t`, `u`.

**`StS1` from `StP6` and `StR9`** (constants). `f` has support in `Q² × [0,1]`, `Q ⊂ U` compact, Lipschitz constant `L`, `0 ≤ f ≤ M_f`. Take `p' = b₁(P6) + 1`; `C₀ = 5/4`; the cap `MS` and the number `pS` of `StP6`; `StR9` with this cap and `pS` gives `Φ_R ∈ 𝒯` with `HProb K D t s MS (1+ε) pS` for `|s-t| ≤ 1/Φ_R(1/ε)`, both orders.
For `0 < u < 1/4` put `ε = c'u`, `c' = 1/(8(L+1))`, `n = ⌊c ε/|s-t|⌋`, `b' = 1+ε`. `StP6` for `(t,s)` and for `(s,t)`, `Kc = Q`: off `2C exp(-c n/Λ(1/ε))`, for `(x,y,a)` in the epigraph of `M_t`: if `M_t(x,y) ≤ e^{n/Λ}` there are `x', y' ∈ U` with `|x-x'|+|y-y'| ≤ η` and `M_s(x',y') ≤ (1+2ε)M_t(x,y) + η`, `η = e^{-cn/Λ}`,
so `(x',y',min(1,a+2ε+η))` is in the epigraph of `M_s` (`SkelS.phi_le`); if `M_t(x,y) > e^{n/Λ}`, then `a ≥ 1 - e^{-n/Λ}` and `(x,y,1)` is in it. So `Y_t ≤ Y_s + L(2ε + 2η + e^{-n/Λ}) ≤ Y_s + u` when `n ≥ Λ(1/ε)·C log(1/ε)`; the points outside `Q` give `f = 0 ≤ Y_s` (the epigraph is not empty).
All conditions are `|s-t| ≤ 1/Ψ(1/u)`, and `c n/Λ(1/ε) ≥ 1/(Ψ(1/u)|s-t|)` with `Ψ = C'(1+Λ+Φ+Φ_R)² (C'·)·id ∈ 𝒯` (closure rules of `A1.InT`). For `s = t` the difference is `0`; `S3.Tail` asks `s ≠ t` only.

**`StS2` from `StP7`(a), `StR9`, `StD1`.** `Kc = B̄(z,r)`. If `q ≤ q(s)`, data `(q,δ,H,k₀)` give data `(δ∧1, H⁺, k₀⁺)` at `s` (`RegPt.mono`; for `q ≤ q(s)` directly). `StD1`, clause `route`, for the family at `t`: off `Ce^{-cN}` all regular pairs have `M_t(x,y) ≤ W exp(C(N+k₀+|H|)+Φ(1/δ))`, `W = sup w` on a tube of `B̄(z,r)` in `U` (the segment is in the ball):
this is the last clause (`N → ∞`), and with `N = c''n/Λ(1/ε)` it is `≤ e^{n/Λ}`, so `StP7`(a) applies to all pairs in both directions: `1 + M_s ≤ (1+2ε)(1+M_t) + η`, hence `ldist ≤ 2ε + η ≤ u` with `ε = u/8`. The condition `H + k₀ + Φ(1/δ) ≤ cδ n/Λ(1/ε)` is `|s-t| ≤ 1/Ψ(1/u)`, `Ψ` depends on `δ, H, k₀, K, U, w`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.Skel

/-- **the frame of `StS1`, `StS2`**: the family satisfies the standing hypothesis and is calibrated -/
def SNode (d : ℕ) [NeZero d] (body : NoiseKernel d → (ℝ → ℝ) → (ℝ → Distr d → LSCMetric (Space d)) → ℝ → ℝ → Prop) : Prop :=
  ∀ K : NoiseKernel d, ∃ p₀ p₁ : ℝ, 0 < p₀ ∧ 0 < p₁ ∧ ∀ (χ : ℝ → ℝ) (a b : ℝ), ∃ b₀ : ℝ, ∀ (D : ℝ → Distr d → LSCMetric (Space d)) (β θ R : ℝ), IsWork K χ D a b β θ R p₀ p₁ →
    ∀ (wB : Space d → ℝ) (Pw pw : ℝ) (η : PinDensity (Space d)), IsCal b₀ wB Pw pw η → IsCalib K D wB Pw η a b → body K χ D a b

/-- **`StS1`, increments of the epigraph**: for a calibrated family `Inc1` holds for all exponents `p ≥ p'`. -/
def StS1 (d : ℕ) [NeZero d] : Prop := SNode d fun K _χ D a b => ∃ p' : ℝ, ∀ p : ℝ, p' ≤ p → Inc1 K D (Icc a b) p

/-- **`StS2`, increments on regular points**: for a calibrated family and each density `φ` of the averages `Inc2` holds for all exponents `p ≥ p'(φ)`. -/
def StS2 (d : ℕ) [NeZero d] : Prop := SNode d fun K χ D a b => ∀ φ : PinDensity (Space d), tsupport φ.toFun ⊆ Metric.closedBall 0 1 → ∃ p' : ℝ, ∀ p : ℝ, p' ≤ p → Inc2 K χ D φ (Icc a b) p

/-- **The calibrated units exist** (Sections 2 to 7 in one sentence): every family has factors `c(t) > 0` such that the increments of `StS1`, `StS2` hold for `c(t) D_t` on `I`. No regularity of `c` is claimed: in the Main theorem it follows from (N) and `StU3` that `c` is continuous. Derived in `SkelSJoin4.lean` from `StB7`, `StC11`, the units of `StA4`, `StD7`, `StS1`, `StS2`. -/
def StCal (d : ℕ) [NeZero d] : Prop := ∀ (K : NoiseKernel d) (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)), IsFam K χ D → ∀ a b : ℝ, 0 < a → a < b →
  ∃ c : ℝ → ℝ, (∀ t, 0 < c t) ∧ Incr K χ (scalF c D) (Icc a b)

variable {d : ℕ} [NeZero d]

end ChargeContinuity.Skel
