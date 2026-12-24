import PositiveQMetric.Metric.PlanarBridge
import PositiveQMetric.S01.Epigraph
import SupercriticalLQGUniqueness.B2.LscTop.Metrizable

/-!
# The planar metrics as a Borel space: the bridge between the two libraries

The planar library and the library for `d ≥ 3` put the same topology on the lsc metrics of the plane, but the two instances are not equal by `rfl`.
`LSCMetric.ofPlanar` is continuous for them, so it is Borel. With it the clause "measurable" of (M1) for `d = 2` is the first clause of `IsStrongLQGMetric`.
-/

set_option autoImplicit false
open Filter Topology MeasureTheory
open scoped ENNReal

namespace StrongConfluence.Lm2

/-- The identity from the planar library to the general library is continuous. -/
theorem continuous_ofPlanar : Continuous PositiveQMetric.LSCMetric.ofPlanar := by
  refine continuous_iff_seqContinuous.2 fun F D hF => ?_
  have h1 : Tendsto (fun n => (F n).toLSCFun) atTop (𝓝 D.toLSCFun) := (continuous_induced_dom.tendsto D).comp hF
  obtain ⟨h2, h3⟩ := SupercriticalLQGUniqueness.LSCFun.lscTendsto_of_tendsto h1
  refine (PositiveQMetric.LSCMetric.tendsto_iff_epigraphCriterion _ _).2 ⟨fun p q hp => ?_, fun q => ?_⟩
  · have h4 : (((D q : ℝ≥0∞)) : EReal) ≤ liminf (fun n => ((F n (p n) : ℝ≥0∞) : EReal)) atTop := h2 p q hp
    have hm : Monotone fun x : ℝ≥0∞ => (x : EReal) := fun _ _ h => EReal.coe_ennreal_le_coe_ennreal_iff.2 h
    have h5 := hm.map_liminf_of_continuousAt (F := atTop) (fun n => F n (p n)) continuous_coe_ennreal_ereal.continuousAt
    exact EReal.coe_ennreal_le_coe_ennreal_iff.1 (h4.trans h5.ge)
  · obtain ⟨p, hp, h4⟩ := h3 q
    exact ⟨p, hp, EReal.isEmbedding_coe_ennreal.tendsto_nhds_iff.2 h4⟩

/-- The identity from the planar library to the general library is Borel. -/
theorem measurable_ofPlanar : Measurable PositiveQMetric.LSCMetric.ofPlanar :=
  continuous_ofPlanar.borel_measurable

end StrongConfluence.Lm2
