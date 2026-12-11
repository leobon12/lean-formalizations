import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Uniformly vanishing small-ball mass (SV-15.5)

The geometric measure lemma in the proof of Proposition 13.10, paper text
lines 3313–3324. Finite atomless measures supported by a compact set assign
uniformly small mass to all sufficiently small balls. Compactness supplies a
Lebesgue number for open neighborhoods of arbitrarily small measure.
-/

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology

namespace PositiveQMetric.S15

/-- SV-15.5: a finite atomless measure with compact support has uniformly small
small-ball mass. This applies to the geodesic occupation measure in 13.10. -/
theorem small_ball_mass_uniformly_vanishes
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (K : Set X) (hK : IsCompact K) (houtside : μ Kᶜ = 0) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ r : ℝ, 0 < r ∧
      ∀ z : X, μ (ball z r) < ε := by
  intro ε hε
  have hU : ∀ x : X, ∃ U : Set X,
      {x} ⊆ U ∧ IsOpen U ∧ μ U < ε := by
    intro x
    exact ({x} : Set X).exists_isOpen_lt_of_lt ε (by simpa using hε)
  choose U hsub hopen hmass using hU
  obtain ⟨δ, hδ, hcover⟩ := lebesgue_number_lemma_of_metric hK hopen (by
    intro x hx
    exact mem_iUnion.mpr ⟨x, hsub x (mem_singleton x)⟩)
  refine ⟨δ / 2, half_pos hδ, fun z => ?_⟩
  by_cases hhit : (ball z (δ / 2) ∩ K).Nonempty
  · obtain ⟨y, hyball, hyK⟩ := hhit
    obtain ⟨x, hx⟩ := hcover y hyK
    apply lt_of_le_of_lt (measure_mono (show ball z (δ / 2) ⊆ U x from ?_)) (hmass x)
    intro u hu
    apply hx
    change dist u y < δ
    have huy : dist u y ≤ dist u z + dist z y := dist_triangle _ _ _
    have huz : dist u z < δ / 2 := hu
    have hzy : dist z y < δ / 2 := by simpa only [mem_ball, dist_comm] using hyball
    linarith
  · have hsubset : ball z (δ / 2) ⊆ Kᶜ := by
      intro x hx hxK
      exact hhit ⟨x, hx, hxK⟩
    exact lt_of_le_of_lt (by simpa only [houtside] using (measure_mono hsubset : μ (ball z (δ / 2)) ≤ μ Kᶜ)) hε

/-- The countable supremum used in SV-15.5 tends to zero along every sequence
of radii tending to zero. Centers need not lie in the compact support. -/
theorem small_ball_iSup_tendsto_zero
    {X ι : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (K : Set X) (hK : IsCompact K) (houtside : μ Kᶜ = 0)
    (z : ι → X) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => ⨆ i, μ (ball (z i) (r n))) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨δ, hδ, hmass⟩ := small_ball_mass_uniformly_vanishes μ K hK houtside ε hε
  filter_upwards [hr.eventually (gt_mem_nhds hδ)] with n hn
  apply iSup_le
  intro i
  exact (measure_mono (ball_subset_ball hn.le)).trans (hmass (z i)).le

end PositiveQMetric.S15
