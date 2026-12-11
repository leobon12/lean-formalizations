import PositiveQMetric.S15.Geodesic
import PositiveQMetric.S15.Inputs
import PositiveQMetric.Appendix.A78
import PositiveQMetric.Appendix.A9Speed
import Mathlib.Topology.ContinuousMap.Interval
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Measurable rational-endpoint geodesics

SV-15.2, Proposition 13.10, paper pp. 60–62, text lines 3266–3275.
The sole geometric input is the geodesic-existence part of Proposition 12.7.
Countable speed tests come from A.9, selection and its Borel version from A.8.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

section BorelRelation
variable {Z X : Type*} [MeasurableSpace Z]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
  [SecondCountableTopology X]
  [MeasurableSpace C(unitInterval, X)] [BorelSpace C(unitInterval, X)]
  (D : Z → LSCMetric X) (p q : X) (L : Z → ℝ≥0)
  (hD : Measurable (fun zxy : Z × (X × X) => (D zxy.1).toExtMetric zxy.2))
  (hL : Measurable L)

private theorem geodesic_iff_speedBound (z : Z) (P : C(unitInterval, X)) :
    IsConstantSpeedGeodesic (D z).toExtMetric p q P (L z) ↔
      0 < L z ∧ P 0 = p ∧ P 1 = q ∧ (D z).toExtMetric (p, q) = L z ∧
      Appendix.MetricSpeedBound (fun x y => (D z).toExtMetric (x,y))
        (ContinuousMap.IccExtendCM P) (L z) 0 1 := by
  constructor
  · intro h
    refine ⟨h.1, h.2.1, h.2.2.1, ?_, ?_⟩
    · have he := h.2.2.2 0 1
      simpa [h.2.1, h.2.2.1] using he
    · intro s hs t ht
      rw [ContinuousMap.IccExtendCM_of_mem hs, ContinuousMap.IccExtendCM_of_mem ht]
      change (D z).toExtMetric (P ⟨s, hs⟩, P ⟨t, ht⟩) ≤ ENNReal.ofReal (L z * dist s t)
      rw [h.2.2.2, Real.dist_eq, ENNReal.ofReal_mul (L z).coe_nonneg,
        ENNReal.ofReal_coe_nnreal]
  · rintro ⟨hpos, h0, h1, hend, hb⟩
    apply constantSpeed_of_speedBound _ _ _ _ _ hpos h0 h1 hend
    intro s t
    have he := hb (s : ℝ) s.2 (t : ℝ) t.2
    simpa only [ContinuousMap.IccExtendCM_of_mem s.2,
      ContinuousMap.IccExtendCM_of_mem t.2, Real.dist_eq,
      ENNReal.ofReal_mul (L z).coe_nonneg, ENNReal.ofReal_coe_nnreal] using he

include hD hL in
/-- The geodesic relation is Borel even though the extended metric is only
lower semicontinuous in space. -/
theorem measurableSet_geodesic : MeasurableSet
    {zP : Z × C(unitInterval, X) |
      IsConstantSpeedGeodesic (D zP.1).toExtMetric p q zP.2 (L zP.1)} := by
  simp_rw [geodesic_iff_speedBound]
  have hspeed : MeasurableSet {zP : Z × C(unitInterval, X) |
      Appendix.MetricSpeedBound (fun x y => (D zP.1).toExtMetric (x,y))
        (ContinuousMap.IccExtendCM zP.2) (L zP.1) 0 1} := by
    apply Appendix.measurableSet_metricSpeedBound _ _ _ zero_le_one
    · intro zP
      exact (D zP.1).lowerSemicontinuous
    · exact hD.comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    · intro zP
      exact (ContinuousMap.IccExtendCM zP.2).continuous
    · intro t
      change Measurable (fun zP : Z × C(unitInterval, X) =>
        zP.2 (Set.projIcc 0 1 zero_le_one t))
      exact (continuous_eval_const _).measurable.comp measurable_snd
    · exact hL.comp measurable_fst
  have hp : Measurable (fun zP : Z × C(unitInterval, X) => zP.2 0) :=
    (continuous_eval_const 0).measurable.comp measurable_snd
  have hq : Measurable (fun zP : Z × C(unitInterval, X) => zP.2 1) :=
    (continuous_eval_const 1).measurable.comp measurable_snd
  have hend : Measurable (fun zP : Z × C(unitInterval, X) => (D zP.1).toExtMetric (p,q)) :=
    hD.comp (measurable_fst.prodMk measurable_const)
  exact (measurableSet_lt measurable_const (hL.comp measurable_fst)).inter
    ((measurableSet_eq_fun hp measurable_const).inter
      ((measurableSet_eq_fun hq measurable_const).inter
        ((measurableSet_eq_fun hend (hL.comp measurable_fst).coe_nnreal_ennreal).inter hspeed)))

end BorelRelation

section Selector
variable {Z X : Type*} [TopologicalSpace Z] [PolishSpace Z]
  [MeasurableSpace Z] [BorelSpace Z]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
  [SecondCountableTopology X]
  [MeasurableSpace C(unitInterval, X)] [BorelSpace C(unitInterval, X)]
  [PolishSpace C(unitInterval, X)] [Nonempty C(unitInterval, X)]

/-- Choose the geodesic before adjoining any random grid translation. The
chosen map has a Borel version under the fixed law; its characterization holds
almost surely. -/
theorem exists_measurable_geodesic (μ : Measure Z) [IsFiniteMeasure μ]
    (D : Z → LSCMetric X) (p q : X) (L : Z → ℝ≥0)
    (hD : Measurable (fun zxy : Z × (X × X) => (D zxy.1).toExtMetric zxy.2))
    (hL : Measurable L)
    (hex : GeodesicExistenceInput μ (fun z => (D z).toExtMetric) p q L) :
    ∃ P : Z → C(unitInterval, X), Measurable P ∧
      ∀ᵐ z ∂μ, IsConstantSpeedGeodesic (D z).toExtMetric p q (P z) (L z) := by
  let A : Set (Z × C(unitInterval, X)) :=
    {zP | IsConstantSpeedGeodesic (D zP.1).toExtMetric p q zP.2 (L zP.1)}
  obtain ⟨P, hP, hsel⟩ := Appendix.lemmaA8_selection_borel_version
    (measurableSet_geodesic D p q L hD hL).analyticSet μ
  refine ⟨P, hP, ?_⟩
  filter_upwards [hex, hsel] with z hz hsz
  obtain ⟨γ, hγ⟩ := hz
  exact hsz ⟨(z, γ), hγ, rfl⟩

end Selector
end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.measurableSet_geodesic
#print axioms PositiveQMetric.S15.exists_measurable_geodesic
