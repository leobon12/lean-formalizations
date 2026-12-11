import PositiveQMetric.Field.Fine
import HigherDimLQGMetric.Frozen.SphereAvg

/-!
# The remaining scalar Gaussian input for the core envelope

SV-14.13 uses the coupled coarse/sphere-average variance consequence of
SV-01.9 and SV-02.3 (paper Lemma 2.5 and (2.3), text lines 315–425).
The centered spatial supremum estimate is proved in `S14.LowerCharges`;
only this scalar coupling, absent from the current producing exports, is
an input. The sphere average is of the actual pre-pinned field: subtracting
the same global pin from the coarse field and the full field cancels.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace PositiveQMetric.S14

/-- Producing steps SV-01.9 / SV-02.3: scalar coarse/spherical-average
Gaussian exponential estimate for the common white-noise realization.
This concerns one linear Gaussian variable, with its actual sphere
average and the logarithmic scale variance. It asserts neither a compact
supremum estimate nor any metric/core conclusion. -/
def CoarseSphereAverageIncrementInput {d : ℕ} [NeZero d] {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω)
    (W : WhiteNoiseIndex d → Ω → ℝ) (K : NoiseKernel d)
    (H : Ω → Distribution d) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (s r : Scale), s.1 ≤ r.1 →
    ∀ (z : Space d) (G : Space d → Ω → ℝ),
      (∀ ω, Continuous fun x => G x ω) →
      (∀ x, Measurable (G x)) →
      (∀ x, G x =ᵐ[P] W (KernelBand.wnsPt K s.1 x)) →
      ∀ u : ℝ, 0 < u →
        Integrable (fun ω => Real.exp
          (u * (G z ω - HigherDimLQGMetric.sphereAvg (H ω) r.1 z))) P ∧
        (∫ ω, Real.exp
          (u * (G z ω - HigherDimLQGMetric.sphereAvg (H ω) r.1 z)) ∂P) ≤
          Real.exp (C * u ^ 2 * (1 + Real.log (r.1 / s.1)))

end PositiveQMetric.S14
