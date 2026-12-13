import CriticalCase.Prob.Reversible
import CriticalCase.Prob.LaplaceFwdY

/-!
# PLUG-3: R2b unconditional (R2a's Laplace transform plugged into the conditional R2b results)

R2b (`CriticalCase/Prob/Reversible.lean`, report `planning/reports/P-CD-R2b.md`) proved its headline and companions
conditionally on one hypothesis `hR2a`: R2a's headline with `sigmaU ξ ℓ` written out as `(1 − e^{−ξℓ})/2`. R2a's headline
`CriticalCase.Prob.lintegral_exp_neg_fwdY` (`CriticalCase/Prob/LaplaceFwdY.lean`) has landed; since `sigmaU` unfolds
definitionally, each theorem below is the corresponding `*_of` theorem applied to `lintegral_exp_neg_fwdY` (no adapter).

* **R2b plan headline** `fwdY_reversible` (PACKETS-CD §R2b, verbatim): reversibility of the u-time kernel w.r.t. Exp(2).
* Companions: `lintegral_exp_neg_fwdJoint`, `fwdJoint_map_swap`, `isReversible_fwdKernel`, `invariant_fwdKernel`,
  `lintegral_fwdY_mem_expMeasure`, `lintegral_exp_neg_fwdY_expMeasure` (R2.2/R2.3), `lintegral_fwdY_rpow_neg_le`
  (R2.4 smoothing), `measure_fwdY_le_le`, `lintegral_occupation_le` (R2.5 occupation).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set ProbabilityTheory ConformalDimension.Radial
open scoped ENNReal NNReal

namespace CriticalCase.Prob

/-- Joint Laplace transform of `(Y₀, Y_ℓ)` under `π₀ ⊗ W`: `2/(2 + α + θ + αθσ_ℓ)`. -/
theorem lintegral_exp_neg_fwdJoint {ξ ℓ : ℝ} (hξ : 0 < ξ) (hℓ : 0 ≤ ℓ) {α θ : ℝ} (hα : 0 ≤ α) (hθ : 0 ≤ θ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-(α * x.1 + θ * x.2))) ∂(fwdJoint ξ ℓ) =
      ENNReal.ofReal (2 / (2 + α + θ + α * θ * ((1 - Real.exp (-(ξ * ℓ))) / 2))) :=
  lintegral_exp_neg_fwdJoint_of lintegral_exp_neg_fwdY hξ hℓ hα hθ

/-- The joint law of `(Y₀, Y_ℓ)` under `π₀ ⊗ W` is swap-invariant. -/
theorem fwdJoint_map_swap {ξ ℓ : ℝ} (hξ : 0 < ξ) (hℓ : 0 ≤ ℓ) :
    (fwdJoint ξ ℓ).map Prod.swap = fwdJoint ξ ℓ :=
  fwdJoint_map_swap_of lintegral_exp_neg_fwdY hξ hℓ

/-- **R2b headline** (PACKETS-CD §R2b; CD-R R2.3): reversibility of the u-time kernel
`K_ℓ(y, ·) = W.map (fwdY ξ y · ℓ)` with respect to `π₀ = Exp(2)`. -/
theorem fwdY_reversible {ξ ℓ : ℝ} (hξ : 0 < ξ) (hℓ : 0 ≤ ℓ) {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    ∫⁻ y in A, BouRabeeGwynne.realWienerLaw {V | ConformalDimension.Radial.fwdY ξ y V ℓ ∈ B} ∂(expMeasure 2) =
      ∫⁻ y in B, BouRabeeGwynne.realWienerLaw {V | ConformalDimension.Radial.fwdY ξ y V ℓ ∈ A} ∂(expMeasure 2) :=
  fwdY_reversible_of lintegral_exp_neg_fwdY hξ hℓ hA hB

/-- R2.3, kernel form: `fwdKernel ξ ℓ` is reversible with respect to `Exp(2)`. -/
theorem isReversible_fwdKernel {ξ ℓ : ℝ} (hξ : 0 < ξ) (hℓ : 0 ≤ ℓ) :
    Kernel.IsReversible (fwdKernel ξ ℓ) (expMeasure 2) :=
  isReversible_fwdKernel_of lintegral_exp_neg_fwdY hξ hℓ

/-- R2.2 invariance, kernel form. -/
theorem invariant_fwdKernel {ξ ℓ : ℝ} (hξ : 0 < ξ) (hℓ : 0 ≤ ℓ) :
    Kernel.Invariant (fwdKernel ξ ℓ) (expMeasure 2) :=
  invariant_fwdKernel_of lintegral_exp_neg_fwdY hξ hℓ

/-- R2.2 invariance, set form: `∫ W(Y_ℓ(y,·) ∈ B) π₀(dy) = π₀(B)`. -/
theorem lintegral_fwdY_mem_expMeasure {ξ ℓ : ℝ} (hξ : 0 < ξ) (hℓ : 0 ≤ ℓ) {B : Set ℝ} (hB : MeasurableSet B) :
    ∫⁻ y, BouRabeeGwynne.realWienerLaw {V | fwdY ξ y V ℓ ∈ B} ∂(expMeasure 2) = expMeasure 2 B :=
  lintegral_fwdY_mem_expMeasure_of lintegral_exp_neg_fwdY hξ hℓ hB

/-- R2.2 invariance, Laplace form: `E_{π₀} e^{−θY_ℓ} = 2/(2+θ)`. -/
theorem lintegral_exp_neg_fwdY_expMeasure {ξ ℓ θ : ℝ} (hξ : 0 < ξ) (hℓ : 0 ≤ ℓ) (hθ : 0 ≤ θ) :
    ∫⁻ y, ∫⁻ V, ENNReal.ofReal (Real.exp (-(θ * fwdY ξ y V ℓ))) ∂BouRabeeGwynne.realWienerLaw
        ∂(expMeasure 2) = ENNReal.ofReal (2 / (2 + θ)) :=
  lintegral_exp_neg_fwdY_expMeasure_of lintegral_exp_neg_fwdY hξ hℓ hθ

/-- R2.4 smoothing (S): `E_y Y_g^{−β} ≤ Γ(β)^{−1}(1/β + 1/(1−β)) σ_g^{−β}` for `0 < β < 1`. -/
theorem lintegral_fwdY_rpow_neg_le {ξ y g β : ℝ} (hξ : 0 < ξ) (hy : 0 < y) (hg : 0 < g) (hβ0 : 0 < β)
    (hβ1 : β < 1) :
    ∫⁻ V, ENNReal.ofReal (fwdY ξ y V g ^ (-β)) ∂BouRabeeGwynne.realWienerLaw ≤
      ENNReal.ofReal ((Real.Gamma β)⁻¹ * (1 / β + 1 / (1 - β)) *
        ((1 - Real.exp (-(ξ * g))) / 2) ^ (-β)) :=
  lintegral_fwdY_rpow_neg_le_of lintegral_exp_neg_fwdY hξ hy hg hβ0 hβ1

/-- R2.5: `W(Y_u ≤ r) ≤ e r/(r + σ_u)`. -/
theorem measure_fwdY_le_le {ξ y u r : ℝ} (hξ : 0 < ξ) (hy : 0 < y) (hu : 0 ≤ u) (hr : 0 < r) :
    BouRabeeGwynne.realWienerLaw {V | fwdY ξ y V u ≤ r} ≤
      ENNReal.ofReal (Real.exp 1 * r / (r + (1 - Real.exp (-(ξ * u))) / 2)) :=
  measure_fwdY_le_le_of lintegral_exp_neg_fwdY hξ hy hu hr

/-- R2.5 occupation (K2): `E_y ∫_0^1 1{Y_u ≤ r} du ≤ e(1 + 2/(1 − e^{−ξ})) r (1 + log(1/r))` for `0 < r ≤ 1`,
uniformly in `y > 0`. -/
theorem lintegral_occupation_le {ξ y r : ℝ} (hξ : 0 < ξ) (hy : 0 < y) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∫⁻ V, (∫⁻ u in Ioc (0 : ℝ) 1, (Iic r).indicator (1 : ℝ → ℝ≥0∞) (fwdY ξ y V u))
        ∂BouRabeeGwynne.realWienerLaw ≤
      ENNReal.ofReal (Real.exp 1 * (1 + 2 / (1 - Real.exp (-ξ))) * r * (1 + Real.log (1 / r))) :=
  lintegral_occupation_le_of lintegral_exp_neg_fwdY hξ hy hr0 hr1

end CriticalCase.Prob
