import PositiveQMetric.S19.RadiusLaw
import PositiveQMetric.S13.Cubical
import PositiveQMetric.Assembly.Vocab

/-!
# Borel measurability of the reference internal distance

Used by SV-19.8 (Lemma 13.34) and SV-19.9. The reference variable
`E_h(0,e₁;B₂)` is the actual open internal distance in the open sup-norm cube
`B₂(0)`. A.2 (AP-A12, bounded open domains; packaged as SV-19.2's
`s19_openRadiusDistance_joint_measurable`) makes it a Borel function of the
metric in the epigraph topology; composition with a Borel rule (Definition
1.1(i), `Assembly.BorelRule`) gives a Borel function of the field.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly
open HigherDimLQGMetric.DGZ (linfDist)

theorem s19_cube_eq_linf (d : ℕ) :
    HigherDimLFPP.cube d = {x : Space d | linfDist 0 x < 2} := by
  ext x
  rw [mem_setOf_eq, HigherDimLQGMetric.DGZ.linfDist_lt_iff two_pos]
  simp [HigherDimLFPP.cube, HigherDimLFPP.DGZ.obox]

/-- A Borel rule is measurable into the explicit epigraph Borel structure of
SV-19.2 (`s19_metricMeasurableSpace`, the Borel sets of the induced epigraph
topology, i.e. the comap of A.4's Borel sets). -/
theorem s19_measurable_rule (p : Parameters) (D : Rule p) (hD : BorelRule D) :
    @Measurable _ _ _ (s19_metricMeasurableSpace (Space p.d)) D := by
  rw [measurable_iff_comap_le]
  show MeasurableSpace.comap D
    (@borel _ (TopologicalSpace.induced s19_metricEpigraph _)) ≤ _
  rw [borel_comap, MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp hD

/-- The reference internal distance of a Borel rule is a Borel function of the
field. -/
theorem s19_measurable_reference (p : Parameters) (D : Rule p) (hD : BorelRule D) :
    Measurable (reference D) := by
  letI : TopologicalSpace (LSCMetric (Space p.d)) := s19_metricTopology _
  letI : MeasurableSpace (LSCMetric (Space p.d)) := s19_metricMeasurableSpace _
  have hDm : Measurable D := s19_measurable_rule p D hD
  have hjoint := s19_openRadiusDistance_joint_measurable (X := Space p.d) (linfDist 0)
    (HigherDimLQGMetric.DGZ.continuous_linfDist 0) (S13.isCompact_linfDist_sublevel 0) 0
    (HigherDimLFPP.e₁ p.d)
  have hcomp := hjoint.comp (hDm.prodMk (measurable_const (a := (2 : ℝ))))
  convert hcomp using 1
  funext h
  simp only [Function.comp_apply, reference, internal, s19_openRadiusDistance,
    s19_cube_eq_linf]

end PositiveQMetric

#print axioms PositiveQMetric.s19_measurable_rule
#print axioms PositiveQMetric.s19_measurable_reference
