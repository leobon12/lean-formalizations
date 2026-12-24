import AllChargeCovariance.CerDefs
import NonposCharge.Defs.S09Cert

/-!
# Definitions: the coarse field at the source against averages of the field

The average on the target, `⟨h ∘ ψ⁻¹, ρ⟩` for a bump `ρ` near `ψ(x)`, is `⟨h, χ⟩` for the transported bump `χ = |det Dψ| · (ρ ∘ ψ)` (`ConformalDiffeo.pushTest`). All that is needed of `χ` is `IsBumpAt A r x χ`: the support is within
distance `A r` of `x`, the height is at most `A r^{-d}`, the integral is `1`. So the result is stated without charts, uniformly in `χ`; `CoaPush.lean` checks `IsBumpAt` for the transported bumps.

* `CoarseAverage K` (first half): `⟨H_{0,∞}, χ⟩ - H_{0,m}(x)` is exactly a centered Gaussian variable `W(w)` of the white noise, `‖w‖² ≤ C(A)`, for all setups, `m`, `x` and `χ` at scale `2^{-m}`.
* `CoarseOsc K` (second half): `H_{0,m}(x) - H_{0,m}(x') = W(w)`, `‖w‖² ≤ C` for `|x - x'| ≤ A 2^{-m}`.
* `gauss_tail`: the tail `2 e^{-v²/(2C)}` of such variables.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open PositiveQMetric HigherDimLQGMetric NonposCharge
open scoped NNReal ENNReal

namespace AllChargeCovariance.Coa

variable {d : ℕ}

/-- `χ` is a bump of integral `1` at the point `x` and the scale `r`, with constant `A`. -/
structure IsBumpAt (A r : ℝ) (x : Space d) (χ : Test d) : Prop where
  supp : ∀ y, χ y ≠ 0 → ‖y - x‖ ≤ A * r
  height : ∀ y, |χ y| ≤ A * (r ^ d)⁻¹
  mass : ∫ y, |χ y| ≤ A
  integral : ∫ y, χ y = 1

variable [NeZero d]

/-- **The coarse average**, first half. -/
def CoarseAverage (K : NoiseKernel d) : Prop :=
  ∀ A : ℝ, 0 ≤ A → ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (m : ℕ) (x : Space d) (χ : Test d), IsBumpAt A ((2 : ℝ) ^ (-(m : ℝ))) x χ →
    ∃ w : WhiteNoiseIndex d, ‖w‖ ^ 2 ≤ C ∧ (fun ω => S.Hfine ω χ - S.H 0 m x ω) =ᵐ[P] S.W w

/-- **The coarse average**, second half. -/
def CoarseOsc (K : NoiseKernel d) : Prop :=
  ∀ A : ℝ, 0 ≤ A → ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (m : ℕ) (x x' : Space d), ‖x - x'‖ ≤ A * (2 : ℝ) ^ (-(m : ℝ)) →
    ∃ w : WhiteNoiseIndex d, ‖w‖ ^ 2 ≤ C ∧ (fun ω => S.H 0 m x ω - S.H 0 m x' ω) =ᵐ[P] S.W w

omit [NeZero d] in
/-- The tail of a white noise variable. -/
theorem gauss_tail {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) {X : Ω → ℝ} {w : WhiteNoiseIndex d} (hX : X =ᵐ[P] W w)
    {C : ℝ} (hC : ‖w‖ ^ 2 ≤ C) {v : ℝ} (hv : 0 ≤ v) : P {ω | v < |X ω|} ≤ ENNReal.ofReal (2 * Real.exp (-v ^ 2 / (2 * C))) := by
  have := hW.isProbabilityMeasure
  have hC0 : 0 ≤ C := (sq_nonneg _).trans hC
  have h := QuantumZipper.ZeroRegBdry.zrb_measureReal_abs_ge_le (hW.measurable w) (hW.hasLaw_single w).map_eq (Real.toNNReal_le_toNNReal hC) hv
  rw [Real.coe_toNNReal _ hC0] at h
  calc P {ω | v < |X ω|} ≤ P {ω | v ≤ |W w ω|} := measure_mono_ae (by filter_upwards [hX] with ω h1 h2; exact (h1 ▸ (show v < |X ω| from h2).le : v ≤ |W w ω|))
    _ = ENNReal.ofReal (P.real {ω | v ≤ |W w ω|}) := (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal h

end AllChargeCovariance.Coa
