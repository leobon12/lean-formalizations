import ThickPoints.SkelRT1
import ThickPoints.SkelRT4
import ThickPoints.SkelRT6

/-! The exact statements of the steps S1 to S6: the slope of the annular heights. Its existence comes from the exponents of path lengths (steps L7a, L7b, L8a of Section 10), not from the medians of Section 3 of the paper. The proofs are listed in `JnInputs.lean`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric
open scoped unitInterval ENNReal

namespace ThickPoints.X

/-- S1: the slope of the annular heights exists, for every band kernel, `d ≥ 2`, and `a - d/ξ ≤ -q(ξ) ≤ a`. -/
def StS1 : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ K : Space d → ℝ, IsBandKernel K → ∃ a : ℝ, RT4.BandSlope d K a ∧ ∀ {ξ q : ℝ}, 0 < ξ → RT6.IsCharge d ξ q → a - d / ξ ≤ -q ∧ -q ≤ a

/-- S2: almost surely the slope is the same for all dyadic annuli with rational centre. -/
def StS2 : Prop :=
  ∀ {d : ℕ} (K : Space d → ℝ) (a : ℝ), 2 ≤ d → IsBandKernel K → RT4.BandSlope d K a →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ) (H : ℕ → Space d → Ω → ℝ), IsWhiteNoise P W → IsBandSequence P W K H →
      ∀ᵐ ω ∂P, ∀ (m : ℕ) (q : Space d), (∀ i, ∃ c : ℚ, q i = c) →
        Tendsto (fun n : ℕ => (annularHeight fun x => H n (q + (2 : ℝ)⁻¹ ^ m • x) ω) / (n * Real.log 2)) atTop (𝓝 a)

/-- S3: the slope is at least `0`. -/
def StS3 : Prop := ∀ {d : ℕ} (K : Space d → ℝ) (a : ℝ), 2 ≤ d → IsBandKernel K → RT4.BandSlope d K a → 0 ≤ a

/-- S4: the upper bound for the slope. -/
def StS4 : Prop := ∀ {d : ℕ} (K : Space d → ℝ) (a : ℝ), 2 ≤ d → IsBandKernel K → RT4.BandSlope d K a → a ≤ √(2 * ((d : ℝ) - 1))

/-- S5: Corollary 3.3, for the bands and for the field. -/
def StS5 : Prop :=
  ∀ {d : ℕ} (K : Space d → ℝ) (a : ℝ), 2 ≤ d → IsBandKernel K → RT4.BandSlope d K a →
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ) (H : ℕ → Space d → Ω → ℝ), IsWhiteNoise P W → IsBandSequence P W K H →
      ∀ᵐ ω ∂P, ∀ b > a, ∀ T : Set (Space d), (∀ x ∈ T, ∃ M : ℕ, ∀ n ≥ M, b * (n * Real.log 2) ≤ H n x ω) → coveringDim T ≤ 0) ∧
    ∀ ρ : SmoothDensity d, ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw d, ∀ β > a, coveringDim (thick ρ h β) ≤ 0

/-- S6: in the plane every negative level has a nonsingleton component; from paths of finite length for the exponential metric of `-h` at a large `ξ`. -/
def StS6 : Prop := ∀ α < 0, ∀ ρ : SmoothDensity 2, ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw 2, HasNonsingletonComponent (thick ρ h α)

end ThickPoints.X
