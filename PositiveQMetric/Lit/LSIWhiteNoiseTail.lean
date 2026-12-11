import PositiveQMetric.Lit.LSIWhiteNoise
import PositiveQMetric.Lit.LSITail

noncomputable section

open MeasureTheory ProbabilityTheory
open GaussianLQG GaussianLQG.GaussLp
open scoped NNReal

namespace PositiveQMetric.Lit

/-- Lemma 2.4 / (2.11) on any probability space carrying white noise, for
an integrable Cameron–Martin Lipschitz function of orthonormal coordinates. -/
theorem whiteNoise_concentration
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : HigherDimLFPP.WN d → Ω → ℝ} (hW : HigherDimLFPP.IsWhiteNoise P W)
    {v : ℕ → HigherDimLFPP.WN d} (hv : Orthonormal ℝ v)
    {F : Coord → ℝ} (hFm : Measurable F) (hFi : Integrable F stdP)
    {L : ℝ≥0}
    (hL : ∀ n : ℕ, ∀ᵐ y ∂stdP, LipschitzWith L
      (fun x : EuclideanSpace ℝ (Fin n) => F (joinN n x.ofLp y)))
    {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | u < |F (fun k => W (v k) ω) - ∫ ω', F (fun k => W (v k) ω') ∂P|} ≤
      2 * Real.exp (-u ^ 2 / (2 * (L : ℝ) ^ 2)) := by
  have := hW.isProbabilityMeasure
  have hb := measureReal_abs_ge_le_of_hasSubgaussianMGF (whiteNoise_hasSubgaussianMGF hW hv hFm hFi hL) hu
  calc
    P.real {ω | u < |F (fun k => W (v k) ω) - ∫ ω', F (fun k => W (v k) ω') ∂P|} ≤
        P.real {ω | u ≤ |F (fun k => W (v k) ω) - ∫ ω', F (fun k => W (v k) ω') ∂P|} :=
      measureReal_mono
        (fun ω hω => (show u < |F (fun k => W (v k) ω) -
          ∫ ω', F (fun k => W (v k) ω') ∂P| from hω).le) (measure_ne_top _ _)
    _ ≤ _ := by simpa only [NNReal.coe_pow] using hb

end PositiveQMetric.Lit
