import AllChargeCovariance.PulDefs
import AllChargeCovariance.CerDefs
import NonposCharge.Defs.S12b

/-!
# The assembly for `d ≥ 3`: the statements of the two inputs

`X` is a strong metric with charge `q = charge K ξ` (any sign), `S` a setup, `η = S.Hfine` its field, `D̄ = S.barMet X ω = X(η)`, `f_j = S.levels ω j`, `κ_j = Cer.kapX K ξ j`, `ψ_p = Cha.psi p`.

`IsChartMet X p hp P η M`: `M ω` is the metric of `η^{ψ_p}` pulled back by `ψ_p` to the unit box `𝖶 = cbox 0 1` (`∞` for pairs which are not both in `𝖶`); it is `Pul.IsPullMet` for the chart `Cha.chart hp`.

* `LowerWindows K ξ X R₀`: (C2) of the certificate for `M`, at most labels of a window. Only (C2), only for `M`. Only points `x ∈ cbox 0 2` are needed: elsewhere it is trivial.
* `FewFar K ξ X R₀`: almost surely, for all large `J`, at most HALF of the labels `(z_j(x), j)`, `J ≤ j ≤ 2J`, are far, for all `x ∈ cbox 0 2`.

The crude bound `low` is NOT an input: it follows from `LowerWindows` (file `SkeLow`).
`R₀` is free: both statements get weaker if `R₀` grows, and the assembly works with every `R₀`. `ProofFinal` takes `R₀ = 4096 d`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open PositiveQMetric HigherDimLQGMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace AllChargeCovariance.Ske

variable {d : ℕ}

/-- The unit box `𝖶`, the window of the pulled-back metric. -/
def win (d : ℕ) : Set (Space d) := cbox 0 1

/-- `M ω` is the metric of `η^{ψ_p}`, pulled back by `ψ_p` to `𝖶`. -/
def IsChartMet (X : Distribution d → LSCMetric (Space d)) (q : ℝ) {p : Space d} (hp : p ≠ 0) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (η : Ω → Distribution d)
    (M : Ω → ExtMetric (Space d)) : Prop := Pul.IsPullMet X q (Cha.chart hp) (win d) P η M

/-- (C2) of the certificate of the label `(z, j)`, for one metric `D`, with the constant `L`: `D̂^{z,j}(x, y; 𝐀) ≥ L⁻¹ u_l(x)` for `l ≥ L`, `x, y ∈ 𝐀`, `|x - y|_∞ ≥ 2^{2-l}`. -/
def LabelLower (ξ q : ℝ) (κ : ℕ → PosReal) (f : ℕ → Space d → ℝ) (D : ExtMetric (Space d)) (L : ℕ) (z : Space d) (j : ℕ) : Prop :=
  ∀ l : ℕ, L ≤ l → ∀ x ∈ annA, ∀ y ∈ annA, y ∉ obox x ((2 : ℝ) ^ (2 - (l : ℝ))) →
    ENNReal.ofReal ((L : ℝ)⁻¹ * uFun ξ q (labelEta f z j) l x) ≤ intDist (labelMet ξ κ f D z j) annA x y

variable [NeZero d]

/-- **(C2) at most labels of a window.** For `ϑ < 1` and every `B` there are `Λ ≥ 1`, `Js`, `C` such that for every chart `ψ_p` with `|p| ≥ R₀`, outside an event of probability `C R^d 2^{-BJ}`, for every `x ∈ cbox 0 2` with
`|x - z|_∞ ≤ 2^{-i}R` at most `ϑJ` of the labels `(z_j(x), j)`, `i + J ≤ j ≤ i + 2J`, violate (C2) for `M`. -/
def LowerWindows (K : NoiseKernel d) (ξ : ℝ) (X : Distribution d → LSCMetric (Space d)) (R₀ : ℝ) : Prop :=
  ∀ ϑ ∈ Ioo (0 : ℝ) 1, ∀ B : ℝ, ∃ (Λ Js : ℕ) (C : ℝ), 1 ≤ Λ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {p : Space d} (hp : p ≠ 0), R₀ ≤ ‖p‖ →
    ∀ M : Ω → ExtMetric (Space d), IsChartMet X (charge K ξ) hp P S.Hfine M → ∀ (z : Space d) (i R J : ℕ), 1 ≤ R → Js ≤ J →
      P {ω | ¬ ∀ x ∈ cbox z ((2 : ℝ) ^ (-(i : ℝ)) * R), x ∈ cbox 0 2 → (Set.ncard {j : ℕ | i + J ≤ j ∧ j ≤ i + 2 * J ∧
        ¬ LabelLower ξ (charge K ξ) (Cer.kapX K ξ) (S.levels ω) (M ω) Λ (centerAt j x) j} : ℝ) ≤ ϑ * J} ≤ ENNReal.ofReal (C * R ^ d * (2 : ℝ) ^ (-(B * J)))

/-- **Few labels are far.** For `ε, A > 0`, every setup and every chart with `|p| ≥ R₀`: almost surely, for all large `J`, for every `x ∈ cbox 0 2`, at most half of the labels `(z_j(x), j)`, `J ≤ j ≤ 2J`, are in
`𝒩_{ε,A}` for the pair `(M, D̄)`. -/
def FewFar (K : NoiseKernel d) (ξ : ℝ) (X : Distribution d → LSCMetric (Space d)) (R₀ : ℝ) : Prop :=
  ∀ ε A : ℝ, 0 < ε → 1 ≤ A → ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {p : Space d} (hp : p ≠ 0), R₀ ≤ ‖p‖ →
    ∀ M : Ω → ExtMetric (Space d), IsChartMet X (charge K ξ) hp P S.Hfine M → ∀ᵐ ω ∂P, ∀ᶠ J : ℕ in atTop, ∀ x ∈ cbox (0 : Space d) 2,
      (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ IsFar ε A (labelMet ξ (Cer.kapX K ξ) (S.levels ω) (M ω) (centerAt j x) j)
        (labelMet ξ (Cer.kapX K ξ) (S.levels ω) (S.barMet X ω) (centerAt j x) j)} : ℝ) ≤ 1 / 2 * J

end AllChargeCovariance.Ske
