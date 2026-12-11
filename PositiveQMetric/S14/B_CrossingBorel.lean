import PositiveQMetric.S14.B_Inputs
import PositiveQMetric.Appendix.A12Distance
import PositiveQMetric.Appendix.A34

/-!
# The A.2/A.4 adapter needed by SV-14.21

Actual compactly constrained crossings are Borel functions of a Borel metric
rule. The metric parameter carries the topology induced by its existing
epigraph code. Its distance topology is used only on V-0's metric type copy.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.S14

/-- Direct reuse of A.2 and A.4 discharges the closed-crossing Borel input for
the fixed compact annulus and its compact boundary endpoint sets. -/
theorem closedCrossingBorelInput_of_compact
    (p : Assembly.Parameters) (U K₁ K₂ : Set (Space p.d))
    (hU : IsCompact U) (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) :
    ClosedCrossingBorelInput p U K₁ K₂ := by
  let : TopologicalSpace (Assembly.MetricValue p) :=
    TopologicalSpace.induced (Assembly.epi (p := p)) inferInstance
  let : MeasurableSpace (Assembly.MetricValue p) := borel _
  let : BorelSpace (Assembly.MetricValue p) := ⟨rfl⟩
  let : CompactSpace K₁ := isCompact_iff_compactSpace.mp hK₁
  let : CompactSpace K₂ := isCompact_iff_compactSpace.mp hK₂
  have hepi : Continuous (fun D : Assembly.MetricValue p => Assembly.epi D) :=
    continuous_induced_dom
  let m : Assembly.MetricValue p → EMetricSpace (Space p.d) :=
    fun D => inferInstanceAs (EMetricSpace D.toExtMetric.Space)
  have hm : LowerSemicontinuous (fun q : Assembly.MetricValue p × (Space p.d × Space p.d) =>
      Appendix.testedDistance (m q.1) q.2.1 q.2.2) :=
    Appendix.EpigraphFun.lowerSemicontinuous_eval.comp
      ((hepi.comp continuous_fst).prodMk continuous_snd)
  have hF := Appendix.lemmaA2_compact_curve_measurable m hm hU
    (fun q : Assembly.MetricValue p × K₁ => (q.2 : Space p.d))
    (fun q : Assembly.MetricValue p × K₂ => (q.2 : Space p.d))
    (continuous_subtype_val.comp continuous_snd) (continuous_subtype_val.comp continuous_snd)
  intro E hE
  have hEm : Measurable E := by
    change @Measurable _ _ _ (borel (Assembly.MetricValue p)) E
    rw [borel_comap]
    exact measurable_comap_iff.mpr hE
  have hdist (D : Assembly.MetricValue p) (x y : Space p.d) :
      Appendix.testedInternalDistance (m D) U x y = Assembly.internal D U x y := by
    unfold Assembly.internal
    rw [show D.toExtMetric.pt '' U = U from Set.image_id U]
    rfl
  simp_rw [hdist] at hF
  simpa only [Assembly.internalSetDist, iInf_subtype, Function.comp_def] using hF.comp hEm

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.closedCrossingBorelInput_of_compact
