import PositiveQMetric.S11.CompactSeparation
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Completeness of finite-distance components

SV-11.15, Proposition 12.7, paper p. 44, text lines 2332–2352.
The construction-specific bounded-ball conclusion is a predecessor of the
completeness argument proved here; it is not added to Proposition 12.7.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal

namespace PositiveQMetric.LSCMetric

section General
variable {X : Type*} [TopologicalSpace X]

/-- An ambient cluster point of a metric Cauchy sequence is its metric limit.
Only the closed epigraph and separation of the limiting metric are used. -/
theorem cauchy_tendsto_of_ambient_subsequence (D : LSCMetric X)
    {u : ℕ → D.toExtMetric.Space} (hu : CauchySeq u) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) {y : X}
    (hy : Tendsto (fun n => D.toExtMetric.val (u (φ n))) atTop (𝓝 y)) :
    Tendsto u atTop (𝓝 (D.toExtMetric.pt y)) := by
  apply EMetric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨e, he, heε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.mp hu (e : ℝ≥0∞) he
  refine ⟨N, fun n hn => ?_⟩
  have hpair : Tendsto
      (fun m => ((D.toExtMetric.val (u n), D.toExtMetric.val (u (φ m))),
        (e : ℝ≥0∞))) atTop (𝓝 ((D.toExtMetric.val (u n), y), (e : ℝ≥0∞))) :=
    (tendsto_const_nhds.prodMk_nhds hy).prodMk_nhds tendsto_const_nhds
  have hbound : D (D.toExtMetric.val (u n), y) ≤ (e : ℝ≥0∞) :=
    D.lowerSemicontinuous.isClosed_epigraph.mem_of_tendsto hpair (by
      filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop N)] with m hm
      exact le_of_lt (hN n hn (φ m) hm))
  exact hbound.trans_lt heε

end General

section Proper
variable {X : Type*} [MetricSpace X] [ProperSpace X]

/-- SV-11.15's deterministic completeness argument. The sole geometric
predecessor is ambient boundedness of finite metric balls. The ordinary metric
is installed on `D.toExtMetric.Component x`, after finiteness was proved. -/
theorem finiteComponent_complete_of_bounded_balls (D : LSCMetric X)
    (hbounded : ∀ x : X, ∀ R : ℝ,
      Bornology.IsBounded {y : X | D (y, x) ≤ ENNReal.ofReal R}) (x : X) :
    letI := D.toExtMetric.componentMetricSpace x
    CompleteSpace (D.toExtMetric.Component x) := by
  letI := D.toExtMetric.componentMetricSpace x
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  obtain ⟨R, hR⟩ := hu.isBounded_range.subset_closedBall (u 0)
  let v : ℕ → X := fun n => D.toExtMetric.val (u n).val
  have hvrange : range v ⊆ {y : X | D (y, v 0) ≤ ENNReal.ofReal R} := by
    rintro _ ⟨n, rfl⟩
    have hdist : dist (u n) (u 0) ≤ R := hR ⟨n, rfl⟩
    change edist (u n) (u 0) ≤ ENNReal.ofReal R
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal hdist
  have hcompact := (hbounded (v 0) R).subset hvrange |>.isCompact_closure
  obtain ⟨y, _, φ, hφ, hy⟩ := hcompact.tendsto_subseq
    (fun n => subset_closure (mem_range_self n))
  have huc : CauchySeq (fun n => (u n).val) :=
    hu.map uniformContinuous_subtype_val
  have hlim := D.cauchy_tendsto_of_ambient_subsequence huc hφ hy
  have hevent : ∀ᶠ n in atTop, edist (u n).val (D.toExtMetric.pt y) < 1 :=
    EMetric.tendsto_nhds.mp hlim 1 zero_lt_one
  obtain ⟨n, hn⟩ := hevent.exists
  have hxy : D.toExtMetric.FiniteDist x y :=
    D.toExtMetric.finiteDist_equivalence.trans (u n).property (hn.trans (by simp))
  refine ⟨⟨D.toExtMetric.pt y, hxy⟩, ?_⟩
  exact tendsto_subtype_rng.mpr hlim

/-- A bounded subset of a finite component is ambient bounded, once the metric
balls have the boundedness conclusion of SV-11.15. -/
theorem component_bounded_ambient_of_bounded_balls (D : LSCMetric X)
    (hbounded : ∀ x : X, ∀ R : ℝ,
      Bornology.IsBounded {y : X | D (y, x) ≤ ENNReal.ofReal R}) (x : X)
    (S : Set (D.toExtMetric.Component x)) :
    letI := D.toExtMetric.componentMetricSpace x
    Bornology.IsBounded S →
      Bornology.IsBounded ((fun y : D.toExtMetric.Component x =>
        D.toExtMetric.val y.val) '' S) := by
  letI := D.toExtMetric.componentMetricSpace x
  intro hS
  let o : D.toExtMetric.Component x := ⟨D.toExtMetric.pt x, by
    simp [ExtMetric.FiniteDist]⟩
  obtain ⟨R, hR⟩ := hS.subset_closedBall o
  apply (hbounded x R).subset
  rintro _ ⟨y, hy, rfl⟩
  change edist y o ≤ ENNReal.ofReal R
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (hR hy)

end Proper
end PositiveQMetric.LSCMetric
