import PositiveQMetric.Metric.LowerSemicontinuous
import PositiveQMetric.Appendix.A34
import SupercriticalLQGUniqueness.Frozen.LSCTendsto
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# The epigraph topology on separating lsc extended metrics

SV-01.3; paper (1.1)–(1.2), text lines 97–106, and Lemma A.4,
lines 5269–5272. We use Appendix A.4's actual countable epigraph topology
and the V-0 metric carrier, with its induced topology and Borel structure.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology TopologicalSpace MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

/-- The nonnegative extended-real embedding commutes with sequential liminf. -/
theorem ennreal_liminf_coe (u : ℕ → ℝ≥0∞) :
    ((liminf u atTop : ℝ≥0∞) : EReal) = liminf (fun n => (u n : EReal)) atTop :=
  EReal.coe_ennreal_strictMono.monotone.map_liminf_of_continuousAt u
    continuous_coe_ennreal_ereal.continuousAt

/-- The generic EReal convergence predicate has exactly the nonnegative
epigraph criterion, with moving points in both clauses. -/
theorem epigraphCriterion_iff_LSCTendsto {α : Type*} [TopologicalSpace α]
    (F : ℕ → Appendix.EpigraphFun (α × α)) (f : Appendix.EpigraphFun (α × α)) :
    Appendix.EpigraphFun.EpiConverges F f ↔
      SupercriticalLQGUniqueness.LSCTendsto
        (fun n p => (F n p : EReal)) (fun p => (f p : EReal)) := by
  unfold Appendix.EpigraphFun.EpiConverges SupercriticalLQGUniqueness.LSCTendsto
  simp only [← ennreal_liminf_coe, EReal.coe_ennreal_le_coe_ennreal_iff,
    EReal.tendsto_coe_ennreal]

namespace LSCMetric
variable {α : Type*} [TopologicalSpace α]

/-- The existing separating metric viewed in Appendix A.4's lsc carrier. -/
def toEpigraph (D : LSCMetric α) : Appendix.EpigraphFun (α × α) := ⟨D.1, D.2.2⟩

theorem toEpigraph_injective : Function.Injective (toEpigraph (α := α)) := by
  intro D E h
  exact Subtype.ext (congrArg (fun f : Appendix.EpigraphFun (α × α) => f.1) h)

section Topology
variable [LocallyCompactSpace α] [SecondCountableTopology α]

instance instEpigraphTopology : TopologicalSpace (LSCMetric α) :=
  TopologicalSpace.induced toEpigraph inferInstance

theorem isEmbedding_toEpigraph : Topology.IsEmbedding (toEpigraph (α := α)) :=
  ⟨⟨rfl⟩, toEpigraph_injective⟩

instance instEpigraphMetrizableSpace : MetrizableSpace (LSCMetric α) :=
  isEmbedding_toEpigraph.metrizableSpace

instance instEpigraphMeasurableSpace : MeasurableSpace (LSCMetric α) := borel _

instance instEpigraphBorelSpace : BorelSpace (LSCMetric α) := ⟨rfl⟩

theorem measurable_toEpigraph :
    @Measurable (LSCMetric α) (Appendix.EpigraphFun (α × α))
      inferInstance (borel _) toEpigraph :=
  by
    letI : MeasurableSpace (Appendix.EpigraphFun (α × α)) := borel _
    letI : BorelSpace (Appendix.EpigraphFun (α × α)) := ⟨rfl⟩
    exact isEmbedding_toEpigraph.continuous.measurable

/-- Convergence in the induced topology is precisely (1.1) and (1.2). -/
theorem tendsto_iff_epigraphCriterion (F : ℕ → LSCMetric α) (D : LSCMetric α) :
    Tendsto F atTop (𝓝 D) ↔
      (∀ (p : ℕ → α × α) (q : α × α), Tendsto p atTop (𝓝 q) →
        D q ≤ liminf (fun n => F n (p n)) atTop) ∧
      ∀ q : α × α, ∃ p : ℕ → α × α, Tendsto p atTop (𝓝 q) ∧
        Tendsto (fun n => F n (p n)) atTop (𝓝 (D q)) := by
  exact isEmbedding_toEpigraph.tendsto_nhds_iff.trans
    (Appendix.EpigraphFun.tendsto_iff_epiConverges
      (F := fun n => toEpigraph (F n)) (f := toEpigraph D))

/-- Exact adapter to the reused EReal predicate. No assertion that arbitrary
epigraph limits are metrics is made. -/
theorem tendsto_iff_LSCTendsto (F : ℕ → LSCMetric α) (D : LSCMetric α) :
    Tendsto F atTop (𝓝 D) ↔
      SupercriticalLQGUniqueness.LSCTendsto
        (fun n p => (F n p : EReal)) (fun p => (D p : EReal)) :=
  (tendsto_iff_epigraphCriterion F D).trans
    (epigraphCriterion_iff_LSCTendsto (fun n => toEpigraph (F n)) (toEpigraph D))

end Topology
end LSCMetric

#print axioms ennreal_liminf_coe
#print axioms epigraphCriterion_iff_LSCTendsto
#print axioms LSCMetric.tendsto_iff_epigraphCriterion
#print axioms LSCMetric.tendsto_iff_LSCTendsto

end PositiveQMetric
