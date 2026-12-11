import PositiveQMetric.Metric.LowerSemicontinuous
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Completeness of finite components

Blueprint SV-13.9, paper Lemma 13.1, text lines 2811–2813. Ambient boundedness
of unit metric balls supplies a convergent ambient subsequence. Lower
semicontinuity then turns the metric Cauchy bounds into convergence in the
actual metric, including the original finite-component subtype.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal

namespace PositiveQMetric.S13
variable {X : Type*} [MetricSpace X]

/-- SV-13.9: an ambient subsequential limit of a metric Cauchy sequence is its
metric limit. No ambient-to-metric continuity is assumed. -/
theorem cauchySeq_tendsto_of_ambient_subseq (D : LSCMetric X)
    {u : ℕ → D.toExtMetric.Space} (hu : CauchySeq u)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {y : X}
    (hy : Tendsto (fun n => D.toExtMetric.val (u (φ n))) atTop (𝓝 y)) :
    Tendsto u atTop (𝓝 (D.toExtMetric.pt y)) := by
  apply EMetric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := exists_between hε
  obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.mp hu δ hδ
  refine ⟨N, fun n hn => ?_⟩
  have hclosed : IsClosed {z : X | D (D.toExtMetric.val (u n), z) ≤ δ} :=
    (D.lowerSemicontinuous.comp (continuous_const.prodMk continuous_id)).isClosed_preimage δ
  have hbound : D (D.toExtMetric.val (u n), y) ≤ δ :=
    hclosed.mem_of_tendsto hy ((hφ.eventually (eventually_ge_atTop N)).mono
      (fun k hk => (hN n hn (φ k) hk).le))
  exact hbound.trans_lt hδε

/-- SV-13.9: all metric Cauchy sequences converge, even in the full extended
metric space with its possibly many finite components. -/
theorem completeSpace_of_bounded_unitBalls [ProperSpace X] (D : LSCMetric X)
    (hballs : ∀ x : X, Bornology.IsBounded {y : X | D (x, y) ≤ 1}) :
    CompleteSpace D.toExtMetric.Space := by
  apply EMetric.complete_of_cauchySeq_tendsto
  intro u hu
  obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff'.mp hu 1 zero_lt_one
  have hK := (hballs (D.toExtMetric.val (u N))).isCompact_closure
  have hevent : ∀ᶠ n in atTop,
      D.toExtMetric.val (u n) ∈ closure {y : X | D (D.toExtMetric.val (u N), y) ≤ 1} := by
    filter_upwards [eventually_ge_atTop N] with n hn
    apply subset_closure
    change D (D.toExtMetric.val (u N), D.toExtMetric.val (u n)) ≤ 1
    exact (D.toExtMetric.comm (D.toExtMetric.val (u N))
      (D.toExtMetric.val (u n))).le.trans (hN n hn).le
  obtain ⟨y, _, φ, hφ, hy⟩ := hK.tendsto_subseq' hevent.frequently
  exact ⟨D.toExtMetric.pt y, cauchySeq_tendsto_of_ambient_subseq D hu hφ.tendsto_atTop hy⟩

/-- SV-13.9: every finite-distance component is complete, including singleton
components. The emetric subtype has exactly V-0's ordinary component uniformity. -/
theorem complete_component_of_bounded_unitBalls [ProperSpace X] (D : LSCMetric X)
    (hballs : ∀ x : X, Bornology.IsBounded {y : X | D (x, y) ≤ 1}) (x : X) :
    CompleteSpace (D.toExtMetric.Component x) := by
  let := completeSpace_of_bounded_unitBalls D hballs
  have heq : {y : D.toExtMetric.Space | D.toExtMetric.FiniteDist x (D.toExtMetric.val y)} =
      Metric.eball (D.toExtMetric.pt x) ⊤ := by
    ext y
    change D.toExtMetric (x, D.toExtMetric.val y) < ⊤ ↔
      D.toExtMetric (D.toExtMetric.val y, x) < ⊤
    rw [D.toExtMetric.comm x (D.toExtMetric.val y)]
  have hclosed : IsClosed
      {y : D.toExtMetric.Space | D.toExtMetric.FiniteDist x (D.toExtMetric.val y)} := by
    rw [heq]
    exact Metric.isClosed_eball_top
  exact hclosed.isComplete.completeSpace_coe

end PositiveQMetric.S13

#print axioms PositiveQMetric.S13.cauchySeq_tendsto_of_ambient_subseq
#print axioms PositiveQMetric.S13.completeSpace_of_bounded_unitBalls
#print axioms PositiveQMetric.S13.complete_component_of_bounded_unitBalls
