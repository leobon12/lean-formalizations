import PositiveQMetric.S03.SourceBridge
import PositiveQMetric.Field.Exponent

/-!
# F-0 exports for §3 (PR-SV-03's named §2 inputs)

The four named inputs of `PositiveQMetric/S03/Inputs.lean`, for the actual F-0 objects:

* `ConvolutionDecompositionInput`, `ConvolutionSymmetryInput`, `FineRestrictionInput`: already
  discharged by PR-SV-03 in `S03/SourceBridge.lean` for the F-0 sharp versions `IsSharpVersion`,
  the fine random distribution `IsFineVersion … ⟨1,_⟩` and the mollified fields. They are
  re-exported here under the uniform `_holds` names; nothing is re-proved.
* `ElementaryPointGrowthInput`: for the actual internal point median `a_ε` of (2.8)
  (`internalPointMedian`), from F-0's `exists_normalizerLogRatio_bounds`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace PositiveQMetric.Bridges

section Field

variable {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : WhiteNoiseIndex d → Ω → ℝ}

/-- (2.10) for the actual F-0 fields: `H_k` = continuous sharp versions, `X_t = H_{0,∞} * ρ_{2^{-t}}`,
`X^f_{k,t}` = the mollified fine remainder. Reference: `convolutionDecompositionInput_source`. -/
theorem ConvolutionDecompositionInput_holds (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ}
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) :
    ConvolutionDecompositionInput P ρ (sourceSharp Hs fun k => (hH k).continuous)
      (sourceStationary ρ Fd) (sourceFine ρ Fd Hs fun k => (hH k).continuous) :=
  convolutionDecompositionInput_source hW K hF ρ hH

/-- Rigid-motion invariance of the law of the actual stationary field.
Reference: `convolutionSymmetryInput_source`. -/
theorem ConvolutionSymmetryInput_holds (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) : ConvolutionSymmetryInput P (sourceStationary ρ Fd) :=
  convolutionSymmetryInput_source hW K hF ρ

/-- Finite-range locality of the actual fine convolution field, with the Euclidean support
radii of `K` and `ρ`. Reference: `fineRestrictionInput_source`. -/
theorem FineRestrictionInput_holds (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ}
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) {R_K Rρ : ℝ}
    (hK : ∀ v, R_K ≤ ‖v‖ → K.1 v = 0) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) :
    FineRestrictionInput P W (sourceFine ρ Fd Hs fun k => (hH k).continuous) R_K Rρ :=
  fineRestrictionInput_source hW K hF ρ hH hK hRρ hρ

end Field

/-- The finiteness assertion before (2.9) for the actual internal point median `a_ε` of (2.8):
`|log a_ε / log(1/ε)|` is eventually bounded as `ε ↓ 0`. -/
theorem ElementaryPointGrowthInput_holds (d : Dimension) (ξ : ℝ) (ρ : Mollifier d.1) :
    ElementaryPointGrowthInput (internalPointMedian d ξ ρ) := by
  obtain ⟨A, hA, hb⟩ := exists_normalizerLogRatio_bounds d ρ
  exact ⟨|ξ| * A, mul_nonneg (abs_nonneg ξ) hA.le, hb ξ⟩

end PositiveQMetric.Bridges
