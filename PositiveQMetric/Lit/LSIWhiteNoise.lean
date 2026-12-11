import PositiveQMetric.Lit.LSIWhiteNoiseLaw
import PositiveQMetric.Lit.LSILawTransfer

noncomputable section

open MeasureTheory ProbabilityTheory
open GaussianLQG GaussianLQG.GaussLp
open scoped NNReal

namespace PositiveQMetric.Lit

/-- The sharp Herbst consequence for a function of orthonormal white-noise
coordinates on any space carrying the project's isonormal white noise. -/
theorem whiteNoise_hasSubgaussianMGF
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : HigherDimLFPP.WN d → Ω → ℝ} (hW : HigherDimLFPP.IsWhiteNoise P W)
    {v : ℕ → HigherDimLFPP.WN d} (hv : Orthonormal ℝ v)
    {F : Coord → ℝ} (hFm : Measurable F) (hFi : Integrable F stdP)
    {L : ℝ≥0}
    (hL : ∀ n : ℕ, ∀ᵐ y ∂stdP, LipschitzWith L
      (fun x : EuclideanSpace ℝ (Fin n) => F (joinN n x.ofLp y))) :
    HasSubgaussianMGF
      (fun ω => F (fun k => W (v k) ω) - ∫ ω', F (fun k => W (v k) ω') ∂P)
      (L ^ 2) P :=
  countableGaussian_hasSubgaussianMGF_of_hasLaw (whiteNoise_orthonormal_hasLaw hW hv) hFm hFi hL

end PositiveQMetric.Lit
