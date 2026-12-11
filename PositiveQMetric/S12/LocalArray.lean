import PositiveQMetric.Field.Normalizer
import PositiveQMetric.S12.RationalPolycube
import PositiveQMetric.S12.MetricTests

/-!
# The literal buffered LFPP array on distributional inputs

SV-12.21, Proposition 12.18, paper pp. 50–51, text lines 2682–2730.
The scalar normalizer is the shared F-0 internal-point median (2.8).
The formula is defined directly from the input distribution and a fixed
deterministic subsequence, with the countable compactly contained buffers.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

/-- The source's local array `A_U(g;p,q)`, with an empty buffer infimum equal
to infinity. Endpoints are rational, and the buffer index retains them. -/
def bufferedLFPPArray (d : Dimension) (ξ : ℝ) (ρ : Mollifier d.1)
    (ε : ℕ → Scale) (U : Set (Space d.1))
    (p q : Fin d.1 → ℚ) (g : Distribution d.1) : ℝ≥0∞ :=
  ⨅ V : BufferPolycube U (HigherDimLFPP.ratPt p) (HigherDimLFPP.ratPt q),
    limsup (fun n => (ENNReal.ofReal (internalPointMedian d ξ ρ (ε n)))⁻¹ *
      lfppDistanceIn ξ ρ (ε n) g V.1.openSet
        (HigherDimLFPP.ratPt p) (HigherDimLFPP.ratPt q)) atTop

/-- Every local rational coordinate is Borel on the whole distribution
space, before restricting to good fields or choosing any decomposition. -/
theorem measurable_bufferedLFPPArray (d : Dimension) (ξ : ℝ) (ρ : Mollifier d.1)
    (ε : ℕ → Scale) (U : Set (Space d.1)) (p q : Fin d.1 → ℚ) :
    Measurable (bufferedLFPPArray d ξ ρ ε U p q) := by
  apply Measurable.iInf
  intro V
  apply Measurable.limsup
  intro n
  exact measurable_const.mul
    (measurable_lfppDistanceIn ξ ρ (ε n) V.1.isOpen _ _)

/-- The global rational array supplied to the explicit Borel metric tests. -/
def globalLFPPArray (d : Dimension) (ξ : ℝ) (ρ : Mollifier d.1)
    (ε : ℕ → Scale) (g : Distribution d.1) : S12.RationalPairArray d.1 :=
  fun p => bufferedLFPPArray d ξ ρ ε univ p.1 p.2 g

theorem measurable_globalLFPPArray (d : Dimension) (ξ : ℝ) (ρ : Mollifier d.1)
    (ε : ℕ → Scale) : Measurable (globalLFPPArray d ξ ρ ε) :=
  Measurable.of_eval fun p => measurable_bufferedLFPPArray d ξ ρ ε univ p.1 p.2

/-- The literal Borel assignment prescribed in Proposition 12.18: the
rational lower envelope when its metric tests pass, and the infinite
discrete separating lsc metric otherwise. -/
def distributionMetricAssignment (d : Dimension) (ξ : ℝ) (ρ : Mollifier d.1)
    (ε : ℕ → Scale) (g : Distribution d.1) : LSCMetric (Space d.1) :=
  S12.borelMetricOfArray (globalLFPPArray d ξ ρ ε g)

/-- The assignment is Borel into the actual countable epigraph code. -/
theorem measurable_distributionMetricAssignment (d : Dimension) (ξ : ℝ)
    (ρ : Mollifier d.1) (ε : ℕ → Scale) :
    @Measurable (Distribution d.1) (Appendix.EpigraphFun (Space d.1 × Space d.1))
      _ (borel _) (fun g =>
      (⟨distributionMetricAssignment d ξ ρ ε g,
        (distributionMetricAssignment d ξ ρ ε g).lowerSemicontinuous⟩ :
          Appendix.EpigraphFun (Space d.1 × Space d.1))) :=
  S12.measurable_borelMetricOfArray.comp (measurable_globalLFPPArray d ξ ρ ε)

end PositiveQMetric

#print axioms PositiveQMetric.measurable_bufferedLFPPArray
#print axioms PositiveQMetric.measurable_distributionMetricAssignment
