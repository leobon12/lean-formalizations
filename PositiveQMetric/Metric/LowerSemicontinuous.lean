import PositiveQMetric.Metric.Length
import SupercriticalLQGUniqueness.Support.LSCMetricLowerSemicontinuous
import Mathlib.Topology.MetricSpace.ProperSpace

/-! # Ambient lower semicontinuity

`LSCMetric` generalizes the planar subtype literally. Its ambient topology is
never identified with the topology of its distance. The continuity bridge below
uses precisely lower semicontinuity, separation, and boundedness of metric balls
in a proper ambient metric space (in particular ℝ^d).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal

namespace PositiveQMetric

/-- Separating extended metrics lower semicontinuous in the ambient topology. -/
def LSCMetric (α : Type*) [TopologicalSpace α] : Type _ :=
  {D : α × α → ℝ≥0∞ // SupercriticalLQGUniqueness.IsExtMetric D ∧ LowerSemicontinuous D}

namespace LSCMetric
section General
variable {α : Type*} [TopologicalSpace α]

instance : CoeFun (LSCMetric α) (fun _ => α × α → ℝ≥0∞) := ⟨Subtype.val⟩

/-- Forget only the ambient lower-semicontinuity proof. -/
def toExtMetric (D : LSCMetric α) : ExtMetric α := ⟨D, D.2.1⟩

theorem lowerSemicontinuous (D : LSCMetric α) : LowerSemicontinuous D := D.2.2

/-- Restriction preserves ambient lower semicontinuity. -/
def restrict (D : LSCMetric α) (U : Set α) : LSCMetric U :=
  ⟨D.toExtMetric.restrict U, (D.toExtMetric.restrict U).isExtMetric,
    D.lowerSemicontinuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))⟩

/-- The exact planar specialization; no change of distance, topology or carrier. -/
def ofPlanar (D : SupercriticalLQGUniqueness.LSCMetric) : LSCMetric ℂ := D

/-- The inverse exact planar specialization. -/
def toPlanar (D : LSCMetric ℂ) : SupercriticalLQGUniqueness.LSCMetric := D

@[simp] theorem toPlanar_ofPlanar (D : SupercriticalLQGUniqueness.LSCMetric) :
    toPlanar (ofPlanar D) = D := rfl

@[simp] theorem ofPlanar_toPlanar (D : LSCMetric ℂ) : ofPlanar (toPlanar D) = D := rfl

/-- Metric length is lower semicontinuous for the ambient pointwise topology
on curves. No compatibility between the two topologies is assumed. -/
theorem lowerSemicontinuous_len (D : LSCMetric α) (a b : ℝ) :
    LowerSemicontinuous (fun P : ℝ → α => D.toExtMetric.len P a b) := by
  unfold ExtMetric.len LQGMetric.MetricGeometry.curveLength eVariationOn
  apply lowerSemicontinuous_iSup
  intro p
  apply lowerSemicontinuous_sum
  intro i _
  exact D.lowerSemicontinuous.comp
    ((continuous_apply (p.2.1 (i + 1))).prodMk (continuous_apply (p.2.1 i)))

/-- Simultaneous ambient and metric limits agree, by the closed epigraph. -/
theorem eq_of_ambient_and_metric_limits (D : LSCMetric α) {u : ℕ → α} {w x : α}
    (hw : Tendsto u atTop (𝓝 w))
    (hd : Tendsto (D.toExtMetric.pt ∘ u) atTop (𝓝 (D.toExtMetric.pt x))) : w = x := by
  have hd0 : Tendsto (fun n => D (u n, x)) atTop (𝓝 0) :=
    (tendsto_iff_edist_tendsto_0).mp hd
  have hpair : Tendsto (fun n => ((u n, x), D (u n, x))) atTop
      (𝓝 ((w, x), (0 : ℝ≥0∞))) :=
    (hw.prodMk_nhds tendsto_const_nhds).prodMk_nhds hd0
  have hle : D (w, x) ≤ 0 :=
    D.lowerSemicontinuous.isClosed_epigraph.mem_of_tendsto hpair
      (Eventually.of_forall fun n => (show D (u n, x) ≤ D (u n, x) from le_rfl))
  exact (D.toExtMetric.eq_zero_iff _ _).mp (le_zero_iff.mp hle)

end General

section Proper
variable {α : Type*} [MetricSpace α] [ProperSpace α]

/-- The metric topology controls the ambient topology if unit metric balls are
ambient-bounded. This is the bridge needed for Euclidean-continuous weights. -/
theorem continuous_val_of_bounded_balls (D : LSCMetric α)
    (hbounded : ∀ x : α, Bornology.IsBounded {y : α | D (y, x) ≤ 1}) :
    Continuous D.toExtMetric.val := by
  apply SeqContinuous.continuous
  intro u p hu
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  have hmetric := hu.comp hns
  have hd0 : Tendsto (fun n => D (D.toExtMetric.val (u (ns n)), D.toExtMetric.val p))
      atTop (𝓝 0) := (tendsto_iff_edist_tendsto_0).mp hmetric
  have hevent : ∀ᶠ n in atTop,
      D.toExtMetric.val (u (ns n)) ∈ {y : α | D (y, D.toExtMetric.val p) ≤ 1} :=
    (hd0.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1))).mono fun _ h => h.le
  have hcompact := (hbounded (D.toExtMetric.val p)).isCompact_closure
  obtain ⟨w, _, φ, hφ, hw⟩ := hcompact.tendsto_subseq'
    (hevent.mono fun _ h => subset_closure h).frequently
  refine ⟨φ, ?_⟩
  have hD : Tendsto (fun n => D.toExtMetric.pt (D.toExtMetric.val (u (ns (φ n)))))
      atTop (𝓝 (D.toExtMetric.pt (D.toExtMetric.val p))) :=
    hmetric.comp hφ.tendsto_atTop
  have hweq := D.eq_of_ambient_and_metric_limits hw hD
  simpa only [hweq, Function.comp_def] using hw

end Proper
end LSCMetric
end PositiveQMetric
