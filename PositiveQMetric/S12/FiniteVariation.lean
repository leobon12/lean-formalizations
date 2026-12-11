import PositiveQMetric.S12.WeightedTopology
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.Order.LeftRight

/-!
# SV-12.11: finite variation and continuity in the limit metric

The expanded continuity argument in Proposition 12.16, paper p. 49,
text lines 2600–2602. Bounded variation supplies both one-sided metric
limits by Mathlib. Completeness of the finite components is the precise
external input from Proposition 12.7; ambient continuity identifies the limits.
Constant paths, including paths at singular points, are included.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal

namespace PositiveQMetric.ExtMetric
variable {α : Type*}

/-- A Cauchy sequence eventually lies in a single finite-distance component.
Thus completeness of all those components implies extended-metric completeness. -/
theorem completeSpace_of_completeComponents (D : ExtMetric α)
    (hcomplete : ∀ x, CompleteSpace (D.Component x)) : CompleteSpace D.Space := by
  apply EMetric.complete_of_cauchySeq_tendsto
  intro u hu
  obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.mp hu 1 zero_lt_one
  let v : ℕ → D.Component (D.val (u N)) := fun n =>
    ⟨u (n + N), by
      change edist (u N) (u (n + N)) < ⊤
      exact (hN N le_rfl (n + N) (Nat.le_add_left N n)).trans (by simp)⟩
  let : CompleteSpace (D.Component (D.val (u N))) := hcomplete _
  have hv : CauchySeq v := by
    apply EMetric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨M, hM⟩ := EMetric.cauchySeq_iff.mp hu ε hε
    refine ⟨M, fun m hm n hn => ?_⟩
    exact hM (m + N) (hm.trans (Nat.le_add_right m N))
      (n + N) (hn.trans (Nat.le_add_right n N))
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hv
  refine ⟨l.1, (tendsto_add_atTop_iff_nat N).mp ?_⟩
  exact continuous_subtype_val.tendsto l |>.comp hl

section Ambient
variable [TopologicalSpace α] [T2Space α]

/-- A finite-variation path that is continuous in the ambient Hausdorff topology
is continuous for the metric, provided metric convergence controls that topology. -/
theorem continuousOn_of_ambient_of_finiteVariation (D : ExtMetric α)
    (hcomplete : ∀ x, CompleteSpace (D.Component x)) (hval : Continuous D.val)
    {P : ℝ → α} {a b : ℝ} (hP : ContinuousOn P (Icc a b))
    (hvar : D.len P a b < ⊤) : ContinuousOn (D.pt ∘ P) (Icc a b) := by
  let : CompleteSpace D.Space := D.completeSpace_of_completeComponents hcomplete
  have hbv : BoundedVariationOn (D.pt ∘ P) (Icc a b) := ne_top_of_lt hvar
  intro t ht
  apply continuousWithinAt_iff_continuous_left'_right'.mpr
  constructor
  · obtain ⟨l, hl⟩ := hbv.exists_tendsto_left t
    rcases Filter.eq_or_neBot (𝓝[Icc a b ∩ Iio t] t) with hf | hf
    · simp only [ContinuousWithinAt, hf, tendsto_bot]
    · let := hf
      have hambient : Tendsto P (𝓝[Icc a b ∩ Iio t] t) (𝓝 (D.val l)) :=
        (hval.tendsto l).comp hl
      have heq : D.val l = P t := tendsto_nhds_unique hambient
        ((hP t ht).mono inter_subset_left)
      have heq' : l = D.pt (P t) := heq
      simpa only [ContinuousWithinAt, Function.comp_apply, heq'] using hl
  · obtain ⟨l, hl⟩ := hbv.exists_tendsto_right t
    rcases Filter.eq_or_neBot (𝓝[Icc a b ∩ Ioi t] t) with hf | hf
    · simp only [ContinuousWithinAt, hf, tendsto_bot]
    · let := hf
      have hambient : Tendsto P (𝓝[Icc a b ∩ Ioi t] t) (𝓝 (D.val l)) :=
        (hval.tendsto l).comp hl
      have heq : D.val l = P t := tendsto_nhds_unique hambient
        ((hP t ht).mono inter_subset_left)
      have heq' : l = D.pt (P t) := heq
      simpa only [ContinuousWithinAt, Function.comp_apply, heq'] using hl

end Ambient
end PositiveQMetric.ExtMetric

namespace PositiveQMetric
variable {α : Type*} [MetricSpace α] [ProperSpace α]

/-- SV-12.11, with exactly the external completeness and bounded-ball inputs
from Proposition 12.7. The path's finite partition variation is `ExtMetric.len`. -/
theorem metricContinuous_of_euclideanContinuous_of_finiteVariation
    (D : LSCMetric α) (hc : FiniteComponentCompleteInput D.toExtMetric)
    (hb : MetricBallsBoundedInput D.toExtMetric) {P : ℝ → α} {a b : ℝ}
    (hP : ContinuousOn P (Icc a b)) (hvar : D.toExtMetric.len P a b < ⊤) :
    ContinuousOn (D.toExtMetric.pt ∘ P) (Icc a b) :=
  D.toExtMetric.continuousOn_of_ambient_of_finiteVariation hc
    (sv12_continuous_val D hb) hP hvar

end PositiveQMetric
