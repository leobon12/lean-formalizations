import PositiveQMetric.Field.WhiteNoise
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic

/-!+# Borel first-hit coordinate sections

SV-08.2, Lemma 8.1, paper text lines 1652–1672. First hitting times of
increasing coordinate levels are monotone, even if the arm backtracks.
The argument applies to every continuous parametrization and uses no
differentiability of the arm and no probabilistic exceptional event.
-/

noncomputable section
open Set MeasureTheory

namespace PositiveQMetric

/-- A continuous scalar coordinate admits a monotone first-hit section.
Every chosen time is the least time with the specified coordinate value. -/
theorem exists_monotone_firstHitSection
    (g : C(unitInterval, ℝ)) {a b : ℝ}
    (hstart : g 0 ≤ a) (hend : b ≤ g 1) :
    ∃ T : Icc a b → unitInterval, Monotone T ∧
      ∀ t : Icc a b, IsLeast {s : unitInterval | g s = (t : ℝ)} (T t) := by
  have hex (t : Icc a b) : ∃ s, IsLeast {s : unitInterval | g s = (t : ℝ)} s := by
    apply (isClosed_eq g.continuous continuous_const).isCompact.exists_isLeast
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc
      (show (0 : unitInterval) ≤ 1 by exact zero_le_one) g.continuous.continuousOn
      ⟨hstart.trans t.property.1, t.property.2.trans hend⟩
    exact ⟨s, hs⟩
  choose T hT using hex
  refine ⟨T, ?_, hT⟩
  intro t u htu
  obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc
    (show (0 : unitInterval) ≤ T u from (T u).property.1)
    g.continuous.continuousOn
    (show (t : ℝ) ∈ Icc (g 0) (g (T u)) from
      ⟨hstart.trans t.property.1, by rw [(hT u).1]; exact htu⟩)
  exact ((hT t).2 hgs).trans hs.2

/-- The first-hit section of any continuous observable along a continuous path.
This more general form also handles the negative signed coordinate. -/
theorem exists_observableSection {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] (P : C(unitInterval, X))
    (g : C(X, ℝ)) {a b : ℝ}
    (hstart : g (P 0) ≤ a) (hend : b ≤ g (P 1)) :
    ∃ x : Icc a b → X, Measurable x ∧
      ∀ t, x t ∈ Set.range P ∧ g (x t) = (t : ℝ) := by
  obtain ⟨T, hmono, hT⟩ := exists_monotone_firstHitSection
    (g.comp P) hstart hend
  refine ⟨fun t => P (T t), P.continuous.measurable.comp hmono.measurable, ?_⟩
  intro t
  exact ⟨⟨T t, rfl⟩, (hT t).1⟩

/-- SV-08.2's section, with its precise buffered endpoint hypotheses. -/
theorem exists_coordinateSection {d : ℕ}
    (P : C(unitInterval, Space d)) (i : Fin d) (a b γ : ℝ)
    (_hab : a < b) (hγ : 0 < γ)
    (hstart : (P 0).ofLp i < a - γ)
    (hend : b + γ < (P 1).ofLp i) :
    ∃ x : Icc a b → Space d, Measurable x ∧
      ∀ t, x t ∈ Set.range P ∧ (x t).ofLp i = (t : ℝ) := by
  apply exists_observableSection P ⟨fun x => x.ofLp i, by fun_prop⟩
  · change (P 0).ofLp i ≤ a
    linarith
  · change b ≤ (P 1).ofLp i
    linarith

/-- Both orientations use the same first-hit argument and constants. -/
theorem exists_signedCoordinateSection {d : ℕ}
    (P : C(unitInterval, Space d)) (i : Fin d) (σ a b γ : ℝ)
    (_hab : a < b) (hγ : 0 < γ)
    (hstart : σ * (P 0).ofLp i < a - γ)
    (hend : b + γ < σ * (P 1).ofLp i) :
    ∃ x : Icc a b → Space d, Measurable x ∧
      ∀ t, x t ∈ Set.range P ∧ σ * (x t).ofLp i = (t : ℝ) := by
  apply exists_observableSection P ⟨fun x => σ * x.ofLp i, by fun_prop⟩
  · change σ * (P 0).ofLp i ≤ a
    linarith
  · change b ≤ σ * (P 1).ofLp i
    linarith

end PositiveQMetric

#print axioms PositiveQMetric.exists_coordinateSection
#print axioms PositiveQMetric.exists_signedCoordinateSection
