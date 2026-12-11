import PositiveQMetric.S12.B_21_Buffered
import PositiveQMetric.S12.WeightedCalculus
import PositiveQMetric.Metric.ContinuousWeights

/-!
# Earlier-step inputs for the backward prover

PR-SV-12-B: these are explicitly conditional internal interfaces, as authorized
by the packet. They are conclusions of earlier steps, not proved dependencies
and not source-facing versions of Proposition 12.18. In particular the
SV-12.18 original-space event still has its Proposition 13.10 forward gate.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
namespace PositiveQMetric.S12.Backward

/-- Rational evaluations of the actual intrinsic metric. The infima over
endpoint membership retain only legal evaluations; no value outside U is used
by the relative envelope. -/
def intrinsicRationalArray {d : ℕ} (D : ExtMetric (Space d))
    (U : Set (Space d)) : RationalPairArray d := fun p =>
  ⨅ (hp : HigherDimLFPP.ratPt p.1 ∈ U) (hq : HigherDimLFPP.ratPt p.2 ∈ U),
    D.internal U (⟨HigherDimLFPP.ratPt p.1, hp⟩, ⟨HigherDimLFPP.ratPt p.2, hq⟩)

theorem intrinsicRationalArray_apply {d : ℕ} (D : ExtMetric (Space d))
    (U : Set (Space d)) (p : (Fin d → ℚ) × (Fin d → ℚ))
    (hp : HigherDimLFPP.ratPt p.1 ∈ U) (hq : HigherDimLFPP.ratPt p.2 ∈ U) :
    intrinsicRationalArray D U p =
      D.internal U (⟨HigherDimLFPP.ratPt p.1, hp⟩, ⟨HigherDimLFPP.ratPt p.2, hq⟩) := by
  simp only [intrinsicRationalArray, iInf_pos hp, iInf_pos hq]

/-- SV-12.13, verbatim conclusion: "For every positive continuous w and every
open U, actual (w·D)ᵁ ... equals its rational lower envelope." The metric and
intrinsic distance are the existing literal path-infimum objects. -/
def WeightedIntrinsicEnvelopeInput {d : ℕ} (D : LSCMetric (Space d))
    (hD : Continuous D.toExtMetric.val) : Prop :=
  ∀ (w : PositiveWeight (Space d)) (U : Set (Space d)), IsOpen U →
    ∀ p : U × U, (D.toExtMetric.weightedMetric hD w).internal U p =
      localRationalEnvelope U
        (intrinsicRationalArray (D.toExtMetric.weightedMetric hD w) U) (p.1, p.2)

/-- SV-12.18, verbatim last conclusion: "The same original-space event supports
pathwise weighted buffered reconstruction for every continuous perturbation."
This is the (12.7) limsup clause after the exact prelimit Weyl identity; it
holds simultaneously in f,U,p,q on that one event. Its producer must consume
Proposition 13.10. This definition supplies no field determination theorem. -/
def OriginalSpaceWeightedBufferedInput {d : ℕ} (ξ : ℝ) (ρ : Mollifier d)
    (ε a : ℕ → Scale) (h : Distribution d) (D : LSCMetric (Space d))
    (hD : Continuous D.toExtMetric.val) : Prop :=
  ∀ (f : C(Space d, ℝ)) (U : Set (Space d)), IsOpen U →
    ∀ p : (Fin d → ℚ) × (Fin d → ℚ),
      ∀ (hp : HigherDimLFPP.ratPt p.1 ∈ U) (hq : HigherDimLFPP.ratPt p.2 ∈ U),
        bufferedLFPP ξ ρ ε a U (HigherDimLQGMetric.addFun h f)
          (HigherDimLFPP.ratPt p.1) (HigherDimLFPP.ratPt p.2) =
        (D.toExtMetric.weightedMetric hD (PositiveWeight.exp ξ f)).internal U
          (⟨HigherDimLFPP.ratPt p.1, hp⟩, ⟨HigherDimLFPP.ratPt p.2, hq⟩)

end PositiveQMetric.S12.Backward
