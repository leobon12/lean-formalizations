import PositiveQMetric.S19.Radius
import PositiveQMetric.Appendix.A34
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# SV-19.2: exchange the radius and probability quantifiers

Lemma 13.32, paper p. 85, text lines 4514–4530. Joint Borel measurability
is proved before Tonelli is applied. The Borel structure on the existing V-0
metric carrier is induced by A.4's epigraph topology. No scalar independence
and no probability-one event common to every radius are asserted.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

/-- Read an existing V-0 metric as its actual lsc function in A.4's space. -/
def s19_metricEpigraph {X : Type*} [TopologicalSpace X] (E : LSCMetric X) :
    Appendix.EpigraphFun (X × X) := ⟨E.1, E.2.2⟩

/-- The epigraph topology on the existing V-0 carrier. Kept explicit so
importing this file never changes a global instance on that shared carrier. -/
@[instance_reducible] def s19_metricTopology (X : Type*) [TopologicalSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X] : TopologicalSpace (LSCMetric X) :=
  TopologicalSpace.induced s19_metricEpigraph inferInstance

/-- The Borel sigma algebra used for the random metric in SV-19.2. -/
@[instance_reducible] def s19_metricMeasurableSpace (X : Type*) [TopologicalSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X] : MeasurableSpace (LSCMetric X) :=
  @borel _ (s19_metricTopology X)

section
variable {X : Type*} [MetricSpace X] [ProperSpace X] [SecondCountableTopology X]
local instance : TopologicalSpace (LSCMetric X) := s19_metricTopology X
local instance : MeasurableSpace (LSCMetric X) := s19_metricMeasurableSpace X
local instance : BorelSpace (LSCMetric X) := ⟨rfl⟩

private theorem metric_eval_lsc :
    LowerSemicontinuous (fun p : LSCMetric X × (X × X) => p.1 p.2) := by
  have he : Continuous (s19_metricEpigraph (X := X)) := continuous_induced_dom
  exact Appendix.EpigraphFun.lowerSemicontinuous_eval.comp (he.prodMap continuous_id)

/-- SV-19.2, the closed-distance joint measurability obligation. -/
theorem s19_closedRadiusDistance_joint_measurable (ρ : X → ℝ) (hρ : Continuous ρ)
    (hcompact : ∀ R : ℝ, IsCompact {x | ρ x ≤ R}) (p q : X) :
    Measurable (fun ER : LSCMetric X × ℝ =>
      s19_closedRadiusDistance ER.1.toExtMetric ρ p q ER.2) :=
  (s19_closedRadiusDistance_joint_lsc id metric_eval_lsc ρ hρ hcompact p q).measurable

/-- SV-19.2, the open-distance joint measurability obligation. The rational
compact exhaustion, rather than evaluation continuity, supplies this proof. -/
theorem s19_openRadiusDistance_joint_measurable (ρ : X → ℝ) (hρ : Continuous ρ)
    (hcompact : ∀ R : ℝ, IsCompact {x | ρ x ≤ R}) (p q : X) :
    Measurable (fun ER : LSCMetric X × ℝ =>
      s19_openRadiusDistance ER.1.toExtMetric ρ p q ER.2) := by
  simp_rw [s19_openRadiusDistance_eq_iInf_rational_closed _ ρ hρ hcompact p q]
  apply Measurable.iInf
  intro t
  have heq : (fun ER : LSCMetric X × ℝ =>
      ⨅ (_ : (t : ℝ) < ER.2), s19_closedRadiusDistance ER.1.toExtMetric ρ p q t) =
      (fun ER : LSCMetric X × ℝ => if (t : ℝ) < ER.2 then
        s19_closedRadiusDistance ER.1.toExtMetric ρ p q t else ∞) := by
    funext ER
    by_cases h : (t : ℝ) < ER.2 <;> simp [h]
  rw [heq]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    ((s19_closedRadiusDistance_joint_measurable ρ hρ hcompact p q).comp
      (measurable_fst.prodMk measurable_const)) measurable_const

/-- SV-19.2: for a.e. deterministic positive radius, almost surely the
actual open and closed distances agree for every point pair in a given
countable menu. The result is slightly stronger than restricting that menu
to the open cube. In applications the menu is the coordinate rational points. -/
theorem s19_ae_radius_countable_open_eq_closed
    {Ω A : Type*} [MeasurableSpace Ω] [Countable A]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (E : Ω → LSCMetric X) (hE : Measurable E)
    (ρ : X → ℝ) (hρ : Continuous ρ)
    (hcompact : ∀ R : ℝ, IsCompact {x | ρ x ≤ R}) (point : A → X) :
    ∀ᵐ R ∂volume.restrict (Ioi (0 : ℝ)), ∀ᵐ ω ∂P, ∀ p q : A,
      s19_openRadiusDistance (E ω).toExtMetric ρ (point p) (point q) R =
        s19_closedRadiusDistance (E ω).toExtMetric ρ (point p) (point q) R := by
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  have hgood : MeasurableSet {wR : Ω × ℝ | ∀ p q : A,
      s19_openRadiusDistance (E wR.1).toExtMetric ρ (point p) (point q) wR.2 =
        s19_closedRadiusDistance (E wR.1).toExtMetric ρ (point p) (point q) wR.2} := by
    simp only [ofPred_forall]
    refine MeasurableSet.iInter fun p => MeasurableSet.iInter fun q => ?_
    exact MeasurableSet.preimage isClosed_diagonal.measurableSet
      (Measurable.prodMk
      ((s19_openRadiusDistance_joint_measurable ρ hρ hcompact (point p) (point q)).comp
        ((hE.comp measurable_fst).prodMk measurable_snd))
      ((s19_closedRadiusDistance_joint_measurable ρ hρ hcompact (point p) (point q)).comp
        ((hE.comp measurable_fst).prodMk measurable_snd)))
  have hpathwise : ∀ ω, ∀ᵐ R ∂ν, ∀ p q : A,
      s19_openRadiusDistance (E ω).toExtMetric ρ (point p) (point q) R =
        s19_closedRadiusDistance (E ω).toExtMetric ρ (point p) (point q) R := by
    intro ω
    apply ae_all_iff.mpr
    intro p
    apply ae_all_iff.mpr
    intro q
    apply ae_iff.mpr
    exact (s19_countable_open_ne_closed (E ω) ρ hρ hcompact (point p) (point q)).measure_zero ν
  exact (Measure.ae_ae_comm hgood).mp (Filter.Eventually.of_forall hpathwise)

#print axioms s19_closedRadiusDistance_joint_measurable
#print axioms s19_openRadiusDistance_joint_measurable
#print axioms s19_ae_radius_countable_open_eq_closed

end
end PositiveQMetric
