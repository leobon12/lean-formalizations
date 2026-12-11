import PositiveQMetric.Appendix.A34Topology
import SLUMetricAPI
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Regularity of a law and the epigraph topology

Lemmas A.3 and A.4 of *Existence and uniqueness of positive-Q log-correlated
metrics in dimension d ≥ 3* (16 November 2026), pp. 99–100.
-/

noncomputable section

open Set Filter Topology TopologicalSpace MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.Appendix

/-- Lemma A.3 (pp. 99–100): a finite Borel measure on a complete separable
metric space is compact-inner-regular and open-outer-regular. -/
theorem finite_borel_regular {X : Type*} [MetricSpace X] [CompleteSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] : μ.InnerRegular ∧ μ.OuterRegular :=
  ⟨inferInstance, inferInstance⟩

/-- Lemma A.3: inner and outer approximation identities for each Borel set. -/
theorem finite_borel_regular_eq {X : Type*} [MetricSpace X] [CompleteSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {s : Set X} (hs : MeasurableSet s) :
    (μ s = ⨆ (K : Set X) (_ : K ⊆ s) (_ : IsCompact K), μ K) ∧
      (μ s = ⨅ (U : Set X) (_ : s ⊆ U) (_ : IsOpen U), μ U) :=
  ⟨hs.measure_eq_iSup_isCompact μ, s.measure_eq_iInf_isOpen μ⟩

/-- Lemma A.3 in the form used by A.7: compact approximation inside a Borel
set, with arbitrarily small loss of measure. -/
theorem finite_borel_compact_approx {X : Type*} [MetricSpace X] [CompleteSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {s : Set X} (hs : MeasurableSet s)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K, K ⊆ s ∧ IsCompact K ∧ μ (s \ K) < ε :=
  hs.exists_isCompact_sdiff_lt (measure_ne_top μ s) hε

/-- Lemma A.3: the singleton consisting of a finite Borel law is tight. -/
theorem finite_borel_tight {X : Type*} [MetricSpace X] [CompleteSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] : IsTightMeasureSet {μ} :=
  isTightMeasureSet_singleton

namespace EpigraphFun

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]

/-- Lemma A.4 (p. 100): evaluation is jointly lower semicontinuous in the
function and its spatial argument, for the epigraph topology. -/
theorem lowerSemicontinuous_eval :
    LowerSemicontinuous (fun p : EpigraphFun X × X => p.1 p.2) := by
  apply SupercriticalLQGUniqueness.lowerSemicontinuous_iff_seq.2
  intro p q hp
  exact le_liminf_of_tendsto hp.fst_nhds (fun n => (p n).2) q.2
    hp.snd_nhds

/-- The compact metrizable space in Lemma A.4 is completely metrizable. -/
instance instIsCompletelyMetrizableSpace : IsCompletelyMetrizableSpace (EpigraphFun X) := by
  let _ := metrizableSpaceMetric (EpigraphFun X)
  have : CompleteSpace (EpigraphFun X) := complete_of_compact
  infer_instance

/-- The countable epigraph carrier is a Polish space, as needed for its laws. -/
instance instPolishSpace : PolishSpace (EpigraphFun X) := inferInstance

end EpigraphFun

/-- Lemma A.4, general topological form: the epigraph topology is compact and
metrizable, evaluation is jointly lower semicontinuous, and its convergent
sequences are exactly (1.1)–(1.2). No finiteness condition on values is imposed. -/
theorem epigraph_topology (X : Type*) [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] :
    CompactSpace (EpigraphFun X) ∧ MetrizableSpace (EpigraphFun X) ∧
    LowerSemicontinuous (fun p : EpigraphFun X × X => p.1 p.2) ∧
    ∀ (F : ℕ → EpigraphFun X) (f : EpigraphFun X),
      Tendsto F atTop (𝓝 f) ↔
        (∀ (p : ℕ → X) (q : X), Tendsto p atTop (𝓝 q) →
          f q ≤ liminf (fun n => F n (p n)) atTop) ∧
        ∀ q : X, ∃ p : ℕ → X, Tendsto p atTop (𝓝 q) ∧
          Tendsto (fun n => F n (p n)) atTop (𝓝 (f q)) :=
  ⟨inferInstance, inferInstance, EpigraphFun.lowerSemicontinuous_eval,
    fun _ _ => EpigraphFun.tendsto_iff_epiConverges⟩

/-- Lemma A.4 (p. 100), on precisely the paper's Euclidean domain ℝᵐ. -/
theorem lemma_A4 (m : ℕ) :
    CompactSpace (EpigraphFun (EuclideanSpace ℝ (Fin m))) ∧
    MetrizableSpace (EpigraphFun (EuclideanSpace ℝ (Fin m))) ∧
    LowerSemicontinuous (fun p :
      EpigraphFun (EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) => p.1 p.2) ∧
    ∀ (F : ℕ → EpigraphFun (EuclideanSpace ℝ (Fin m)))
      (f : EpigraphFun (EuclideanSpace ℝ (Fin m))),
      Tendsto F atTop (𝓝 f) ↔
        (∀ (p : ℕ → EuclideanSpace ℝ (Fin m)) (q : EuclideanSpace ℝ (Fin m)),
          Tendsto p atTop (𝓝 q) → f q ≤ liminf (fun n => F n (p n)) atTop) ∧
        ∀ q : EuclideanSpace ℝ (Fin m), ∃ p : ℕ → EuclideanSpace ℝ (Fin m),
          Tendsto p atTop (𝓝 q) ∧ Tendsto (fun n => F n (p n)) atTop (𝓝 (f q)) :=
  epigraph_topology _

#print axioms finite_borel_regular
#print axioms finite_borel_regular_eq
#print axioms finite_borel_compact_approx
#print axioms finite_borel_tight

#print axioms EpigraphFun.tendsto_iff_epiConverges
#print axioms EpigraphFun.instMetrizableSpace
#print axioms EpigraphFun.instCompactSpace
#print axioms EpigraphFun.lowerSemicontinuous_eval
#print axioms EpigraphFun.instPolishSpace
#print axioms epigraph_topology
#print axioms lemma_A4

end PositiveQMetric.Appendix
