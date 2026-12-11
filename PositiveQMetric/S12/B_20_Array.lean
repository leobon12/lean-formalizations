import PositiveQMetric.S12.B_20_Validity
import PositiveQMetric.S12.EnvelopePair

/-!
# The Borel metric-valued array reconstruction

SV-12.20, Proposition 12.18, paper text lines 2712–2730. The domain is
the actual rational pair array from SV-12.19; the target is the existing
`LSCMetric` carrier with the measurable structure induced by Appendix A.4's
epigraph topology. The off-validity branch is the paper's infinite discrete
metric, with its metric and lsc proofs supplied in `B_20_Validity`.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
namespace PositiveQMetric.S12.Backward

/-- Forgetting the metric axioms retains the actual lower-semicontinuous function. -/
def metricAsEpigraph {X : Type*} [TopologicalSpace X] (D : LSCMetric X) :
    Appendix.EpigraphFun (X × X) := ⟨D, D.lowerSemicontinuous⟩

/-- The epigraph Borel structure on the existing metric carrier. -/
@[instance_reducible] def metricEpigraphMeasurableSpace (X : Type*) [TopologicalSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X] :
    MeasurableSpace (LSCMetric X) := MeasurableSpace.comap metricAsEpigraph (borel _)

/-- The literal countable tests, applied after symmetry and diagonal zero. -/
def arrayMetricTests {d : ℕ} (a : RationalPairArray d) : Prop :=
  MetricTests (rationalEnvelope a)

theorem rationalEnvelope_isExtMetric_iff {d : ℕ} (a : RationalPairArray d) :
    SupercriticalLQGUniqueness.IsExtMetric (rationalEnvelope a) ↔ arrayMetricTests a :=
  isExtMetric_iff_countableTests _ (lowerSemicontinuous_rationalEnvelope a)
    (rationalEnvelope_self a) (fun x y => (rationalEnvelope_swap a (x, y)).symm)

theorem measurableSet_arrayMetricTests {d : ℕ} :
    MeasurableSet {a : RationalPairArray d | arrayMetricTests a} := by
  have h := measurableSet_metricTests_of_continuous_approximants pairLipschitzEnvelope
    continuous_pairLipschitzEnvelope measurable_pairLipschitzEnvelope
    monotone_pairLipschitzEnvelope (d := d)
  simpa only [← rationalEnvelope_eq_iSup, arrayMetricTests] using h

/-- The source's total Borel rule on every rational array. -/
def borelMetricOfArray {d : ℕ} (a : RationalPairArray d) : LSCMetric (Space d) := by
  classical
  exact if h : arrayMetricTests a then
    ⟨rationalEnvelope a, (rationalEnvelope_isExtMetric_iff a).mpr h,
      lowerSemicontinuous_rationalEnvelope a⟩
  else infiniteDiscreteMetric _

/-- No fallback is used on an array whose envelope is an actual metric. -/
theorem borelMetricOfArray_eq_of_valid {d : ℕ} (a : RationalPairArray d)
    (h : SupercriticalLQGUniqueness.IsExtMetric (rationalEnvelope a)) :
    (borelMetricOfArray a : Space d × Space d → ℝ≥0∞) = rationalEnvelope a := by
  have ht : arrayMetricTests a := (rationalEnvelope_isExtMetric_iff a).mp h
  change (borelMetricOfArray a).1 = rationalEnvelope a
  simp [borelMetricOfArray, ht]

/-- SV-12.20: the entire metric-valued assignment is Borel in the epigraph
encoding, not merely measurable at fixed endpoints. -/
theorem measurable_borelMetricOfArray {d : ℕ} :
    @Measurable (RationalPairArray d) (LSCMetric (Space d)) _
      (metricEpigraphMeasurableSpace _) borelMetricOfArray := by
  classical
  rw [metricEpigraphMeasurableSpace, measurable_comap_iff]
  have heq : metricAsEpigraph ∘ (borelMetricOfArray (d := d)) =
      {a | arrayMetricTests a}.piecewise rationalEnvelopeAsEpigraph
        (fun _ => metricAsEpigraph (infiniteDiscreteMetric (Space d))) := by
    funext a
    apply Appendix.EpigraphFun.ext
    intro p
    by_cases h : arrayMetricTests a <;>
      simp [Function.comp_def, borelMetricOfArray, Set.piecewise,
        metricAsEpigraph, rationalEnvelopeAsEpigraph, h]
  rw [heq]
  exact Measurable.piecewise measurableSet_arrayMetricTests measurable_rationalEnvelope measurable_const

end PositiveQMetric.S12.Backward

#print axioms PositiveQMetric.S12.Backward.isExtMetric_iff_countableTests
#print axioms PositiveQMetric.S12.Backward.rationalEnvelope_isExtMetric_iff
#print axioms PositiveQMetric.S12.Backward.measurableSet_arrayMetricTests
#print axioms PositiveQMetric.S12.Backward.measurable_borelMetricOfArray
#print axioms PositiveQMetric.S12.Backward.lowerSemicontinuous_infiniteDiscrete
