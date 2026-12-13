import LocalMeasureNonexistence.Ergodic.Lemma31
import LocalMeasureNonexistence.Ergodic.Backward
import LocalMeasureNonexistence.Ergodic.Forward

/-!
# Lemma 3.1, unconditional (packet ERG-31)

`lemma31` (probe l. 296–300) from `lemma31_of` (P-LM-ERG-31) with the landed ERG-BACK `exists_future_ae_eq_of_invariant` and ERG-FWD
`trivial_of_future_invariant`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory

namespace LocalMeasureNonexistence.Ergodic

/-- Lemma 3.1 (abstract form): for iid marks with standard Gaussian increments, the skew product is measure preserving,
conservative and ergodic for `ν`, and almost every point visits every set of positive measure infinitely often. -/
theorem lemma31 {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ] (Z : E → ℝ)
    (hZ : Measurable Z) (hZlaw : μ.map Z = gaussianReal 0 1) :
    MeasurePreserving (skewT Z) (scaleNu μ) (scaleNu μ) ∧ Conservative (skewT Z) (scaleNu μ) ∧
      Ergodic (skewT Z) (scaleNu μ) ∧
      ∀ B, MeasurableSet B → scaleNu μ B ≠ 0 → ∀ᵐ x ∂(scaleNu μ), ∃ᶠ n in atTop, (skewT Z)^[n] x ∈ B :=
  lemma31_of (fun μ _ Z hZ hZlaw _ hA hinv => exists_future_ae_eq_of_invariant μ Z hZ hZlaw hA hinv)
    (fun μ _ Z hZ hZlaw _ hA hinv => trivial_of_future_invariant μ Z hZ hZlaw hA hinv) μ Z hZ hZlaw

end LocalMeasureNonexistence.Ergodic
