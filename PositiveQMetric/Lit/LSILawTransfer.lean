import PositiveQMetric.Lit.LSICountableMGF

noncomputable section

open MeasureTheory ProbabilityTheory
open GaussianLQG GaussianLQG.GaussLp
open scoped NNReal

namespace PositiveQMetric.Lit

/-- The countable Gaussian MGF bound on any probability space carrying the
Gaussian coordinate law, centered by its expectation on that probability space.
In particular, this transports the result to an orthonormal-coordinate
realization of white noise. -/
theorem countableGaussian_hasSubgaussianMGF_of_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Coord}
    (hX : HasLaw X stdP P) {F : Coord → ℝ} (hFm : Measurable F)
    (hFi : Integrable F stdP) {L : ℝ≥0}
    (hL : ∀ n : ℕ, ∀ᵐ y ∂stdP, LipschitzWith L
      (fun x : EuclideanSpace ℝ (Fin n) => F (joinN n x.ofLp y))) :
    HasSubgaussianMGF (fun ω => F (X ω) - ∫ ω', F (X ω') ∂P) (L ^ 2) P := by
  have hmean : ∫ ω, F (X ω) ∂P = ∫ y, F y ∂stdP := by
    rw [← hX.map_eq, integral_map hX.aemeasurable hFm.aestronglyMeasurable]
  rw [hmean]
  have h : HasSubgaussianMGF (fun y => F y - ∫ z, F z ∂stdP) (L ^ 2) (P.map X) := by
    rw [hX.map_eq]
    exact countableGaussian_hasSubgaussianMGF hFm hFi hL
  exact HasSubgaussianMGF.of_map hX.aemeasurable h

end PositiveQMetric.Lit
