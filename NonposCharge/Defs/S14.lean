import NonposCharge.Defs.S13

/-!
# Definitions for Section 14: the metrics `D̄`, `Ē` and the comparison system

| text | Lean |
|---|---|
| `D`, the strong metric of Theorem 13.8 | any `D` with `IsLimitMetric K ξ D` |
| `X`, another strong metric with the same parameters | any `X` with `IsStrongExpMetric ξ (charge K ξ) X` |
| `D̄(W) = X_{H_{0,∞}}`, `Ē(W) = D_{H_{0,∞}}` | `S.barMet X`, `S.barMet D` |
| `Y(W')` for another noise `W'`, `Y ∈ {D̄, Ē}`, `Y = Z_{H_{0,∞}}` | `(Z (F ω)).toExtMetric` for any version `F` of the field `H_{0,∞}` of `W'` (`IsFineVersion P W' K 1 F`) |
| `Y^{z,j}` | `zoomMet ξ (2^{χj}) (H_j) z j (S.barMet Z ω)` |
| the scale data of Proposition 14.4 | `S.axData ξ X D : ScaleData d Unit` |
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Setup

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `Z_{H_{0,∞}}` for a map `Z` from distributions to lsc extended metrics; `D̄(W)` for `Z = X`, `Ē(W)` for `Z = D`, Section 14.1. -/
def barMet (S : Setup K P) (Z : Distribution d → LSCMetric (Space d)) (ω : Ω) : ExtMetric (Space d) :=
  (Z (S.Hfine ω)).toExtMetric

/-- The data of **Proposition 14.4** (`prop:axsystem`): `𝔒 = {ω₀}`, `θω₀ = ω₀`, `κ_j = κ'_j = 2^{χj}`, and `P_{ω₀}` is the law of `(W, D̄, Ē)`. The map `ω ↦ (W, D̄, Ē)` is almost everywhere measurable by Lemma 14.2(c), so `Measure.map` is
not its default value `0`; the condition `noise` in `IsScaleFamily` excludes the value `0`. -/
def axData (S : Setup K P) (ξ : ℝ) (X D : Distribution d → LSCMetric (Space d)) : ScaleData d Unit where
  shift := id
  kD j _ := twoPow (chi K ξ * j)
  kE j _ := twoPow (chi K ξ * j)
  law _ := P.map fun ω => (fun v => S.W v ω, S.barMet X ω, S.barMet D ω)

end NonposCharge.Setup
