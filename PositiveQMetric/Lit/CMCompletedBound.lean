import PositiveQMetric.Lit.CMEventBound

/-!
# Cameron–Martin estimates for completed field events

The working events in Lemma 13.26 need only be measurable in the completion
of the field law. Equivalent shifted laws permit one common Borel version.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory
open scoped ENNReal
open HigherDimLFPP (Rd)
open HigherDimLQGMetric

namespace PositiveQMetric.Lit

/-- The quantitative change-of-measure bound holds for events in the completed
field sigma-algebra, using the actual event rather than a chosen Borel version. -/
theorem cameronMartin_completed_event_bound_of_bound {d : ℕ} (hd : 2 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistRd d} (hh : IsNormalizedLGF h P)
    (F : C(Rd d, ℝ)) {C : ℝ} (hF : IsCMBounded F C)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (A : Set (DistRd d)) (hA : NullMeasurableSet A (P.map h)) :
    P {ω | h ω ∈ A} ≤
      ENNReal.ofReal (Real.exp (α * C ^ 2 / (2 * (1 - α)))) *
        P {ω | shiftNorm (h ω) F ∈ A} ^ α := by
  let B : Set (DistRd d) := toMeasurable (P.map h) A
  have hB : MeasurableSet B := measurableSet_toMeasurable _ _
  have heq : A =ᵐ[P.map h] B := hA.toMeasurable_ae_eq.symm
  have hac := (map_shiftNorm_ac hd hh F hF).1
  have hmShift : Measurable (fun ω => shiftNorm (h ω) F) :=
    (measurable_addConst_left _).comp
      ((measurable_addFun_left F).comp hh.1.measurable)
  have hbase : P {ω | h ω ∈ A} = P {ω | h ω ∈ B} := by
    change P (h ⁻¹' A) = P (h ⁻¹' B)
    rw [← Measure.map_apply₀ hh.1.measurable.aemeasurable hA,
      ← Measure.map_apply hh.1.measurable hB]
    exact measure_congr heq
  have hshift : P {ω | shiftNorm (h ω) F ∈ A} =
      P {ω | shiftNorm (h ω) F ∈ B} := by
    change P ((fun ω => shiftNorm (h ω) F) ⁻¹' A) =
      P ((fun ω => shiftNorm (h ω) F) ⁻¹' B)
    rw [← Measure.map_apply₀ hmShift.aemeasurable (hA.mono_ac hac),
      ← Measure.map_apply hmShift hB]
    exact measure_congr (hac.ae_eq heq)
  rw [hbase, hshift]
  exact cameronMartin_event_bound_of_bound hd hh F hF hα0 hα1 B hB

end PositiveQMetric.Lit
