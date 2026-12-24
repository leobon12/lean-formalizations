import NonposCharge.Defs.S14
import NonposCharge.Defs.S09Cert
import AllChargeCovariance.StatementDefs

/-!
# Definitions: the certificates of the library metric, for every sign of the charge

`X` is a strong metric with charge `q = charge K ξ` (any sign), `S` a setup, `D̄ = S.barMet X ω = X(H_{0,∞})`, `f_j = S.levels ω j = H_{0,j}`, `κ_j = 2^{χj}`, `χ = 1 - ξq`. `S.Hfine` is an admissible field.

* `InverseTail` (the inverse tail): escape distances of `D̄` at unit scale have a tail which is smaller than every power.
* `UnitCertificate`: with probability close to `1` the label `(0,0)` is certified for `(D̄, D̄)`.
* `CertifiedWindows`: most labels in a window are certified for `(D̄, D̄)`, at all points of a cube.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open PositiveQMetric HigherDimLQGMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace AllChargeCovariance.Cer

variable {d : ℕ} [NeZero d]

/-- `κ_j = 2^{χ j}`, the normalizers of an exactly scale covariant metric. -/
def kapX (K : NoiseKernel d) (ξ : ℝ) (j : ℕ) : PosReal := twoPow (chi K ξ * j)

/-- **The inverse tail.** For bounded `V` and `ϱ > 0`: `P[inf {D̄(x,y) : x ∈ V, |x-y|_∞ ≥ ϱ} < e^{-v}] ≤ C exp(-c v²/log(v+2))`. -/
def InverseTail (K : NoiseKernel d) (X : Distribution d → LSCMetric (Space d)) : Prop :=
  ∀ (V : Set (Space d)) (ϱ : ℝ), Bornology.IsBounded V → 0 < ϱ →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (v : ℝ), 0 ≤ v →
      P {ω | ⨅ x ∈ V, ⨅ y ∈ (obox x ϱ)ᶜ, S.barMet X ω (x, y) < ENNReal.ofReal (Real.exp (-v))} ≤
        ENNReal.ofReal (C * Real.exp (-c * v ^ 2 / Real.log (v + 2)))

/-- The label `(0,0)` is certified for `(D̄, D̄)` with probability close to `1`, for all setups with one constant. -/
def UnitCertificate (K : NoiseKernel d) (ξ : ℝ) (X : Distribution d → LSCMetric (Space d)) : Prop :=
  ∀ p₀ : ℝ, 0 < p₀ → ∃ L : ℕ, ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P),
    P {ω | ¬ LabelCertified ξ (charge K ξ) (kapX K ξ) (kapX K ξ) (S.levels ω) (S.barMet X ω) (S.barMet X ω) L ⊤ 0 0} ≤ ENNReal.ofReal p₀

/-- **The certificates in a window.** For `ϑ < 1` and every `B` there is `Λ` such that, outside an event of probability `C R^d 2^{-BJ}`, for every `x` with `|x - z|_∞ ≤ 2^{-i}R` at most `ϑJ` of the labels `(z_j(x), j)`,
`i + J ≤ j ≤ i + 2J`, are not `Λ`-certified for `(D̄, D̄)`. The centre `z` is arbitrary. -/
def CertifiedWindows (K : NoiseKernel d) (ξ : ℝ) (X : Distribution d → LSCMetric (Space d)) : Prop :=
  ∀ ϑ ∈ Ioo (0 : ℝ) 1, ∀ B : ℝ, ∃ (Λ Js : ℕ) (C : ℝ), ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (z : Space d) (i R J : ℕ),
    1 ≤ R → Js ≤ J → P {ω | ¬ ∀ x ∈ cbox z ((2 : ℝ) ^ (-(i : ℝ)) * R), (Set.ncard {j : ℕ | i + J ≤ j ∧ j ≤ i + 2 * J ∧
      ¬ LabelCertified ξ (charge K ξ) (kapX K ξ) (kapX K ξ) (S.levels ω) (S.barMet X ω) (S.barMet X ω) Λ ⊤ (centerAt j x) j} : ℝ) ≤ ϑ * J} ≤
        ENNReal.ofReal (C * R ^ d * (2 : ℝ) ^ (-(B * J)))

/-- The two theorems of `CerFinal`, for `d ≥ 3`, `ξ > 0` and every sign of the charge. -/
def TargetE0 : Prop := ∀ {d : ℕ} [NeZero d], 3 ≤ d → ∀ (K : NoiseKernel d) {ξ : ℝ}, 0 < ξ → ∀ {X : Distribution d → LSCMetric (Space d)},
  IsStrongMetric ξ (setCharge K ξ) X → InverseTail K X
def TargetE : Prop := ∀ {d : ℕ} [NeZero d], 3 ≤ d → ∀ (K : NoiseKernel d) {ξ : ℝ}, 0 < ξ → ∀ {X : Distribution d → LSCMetric (Space d)},
  IsStrongMetric ξ (setCharge K ξ) X → CertifiedWindows K ξ X

end AllChargeCovariance.Cer
