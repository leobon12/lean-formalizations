import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic

/-!+# Charging one completed old subpath per cell

SV-08.2, Lemma 8.1, text lines 1665–1672. The measure `arclength` is the
arclength measure on the parameter interval, so repeated traversals are
counted. This lemma is stated for any such measure, without a density or
smoothness restriction on the parametrization.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

/-- Bounded multiplicity of selected time pieces gives the shell-charge bound. -/
theorem sum_completedShellCharges_le {T ι : Type*} [MeasurableSpace T]
    [Fintype ι] (arclength : Measure T) (pieces : ι → Set T)
    (hmeas : ∀ i, MeasurableSet (pieces i)) (charge : ι → ℝ≥0∞) (J : ℕ)
    (hl : ∀ i, charge i ≤ arclength (pieces i))
    (hmult : ∀ t, (∑ i, (pieces i).indicator (fun _ => (1 : ℝ≥0∞)) t) ≤ J) :
    ∑ i, charge i ≤ (J : ℝ≥0∞) * arclength univ := by
  classical
  calc
    ∑ i, charge i ≤ ∑ i, arclength (pieces i) := Finset.sum_le_sum fun i _ => hl i
    _ = ∫⁻ t, ∑ i, (pieces i).indicator (fun _ => (1 : ℝ≥0∞)) t ∂arclength := by
      rw [lintegral_finsetSum _ (fun i _ => measurable_const.indicator (hmeas i))]
      apply Finset.sum_congr rfl
      intro i _
      rw [lintegral_indicator (hmeas i), lintegral_const, Measure.restrict_apply_univ,
        one_mul]
    _ ≤ ∫⁻ _ : T, (J : ℝ≥0∞) ∂arclength := lintegral_mono hmult
    _ = (J : ℝ≥0∞) * arclength univ := lintegral_const _

/-- Spatial support multiplicity controls the time-piece multiplicity, including
backtracking: every time in a selected piece maps into its supporting shell. -/
theorem timeMultiplicity_le_of_spatial {T X ι : Type*} [Fintype ι]
    (P : T → X) (pieces : ι → Set T) (support : ι → Set X) (J : ℕ)
    (hpiece : ∀ i, MapsTo P (pieces i) (support i))
    (hmult : ∀ x, (∑ i, (support i).indicator (fun _ => (1 : ℝ≥0∞)) x) ≤ J) :
    ∀ t, (∑ i, (pieces i).indicator (fun _ => (1 : ℝ≥0∞)) t) ≤ J := by
  classical
  intro t
  apply le_trans _ (hmult (P t))
  apply Finset.sum_le_sum
  intro i _
  by_cases ht : t ∈ pieces i
  · simp [ht, hpiece i ht]
  · simp [ht]

/-- The version with the exact spatial overlap assumption in SV-08.2. -/
theorem sum_completedShellCharges_le_of_support {T X ι : Type*}
    [MeasurableSpace T] [Fintype ι] (arclength : Measure T) (P : T → X)
    (pieces : ι → Set T) (support : ι → Set X)
    (hmeas : ∀ i, MeasurableSet (pieces i)) (charge : ι → ℝ≥0∞) (J : ℕ)
    (hl : ∀ i, charge i ≤ arclength (pieces i))
    (hpiece : ∀ i, MapsTo P (pieces i) (support i))
    (hmult : ∀ x, (∑ i, (support i).indicator (fun _ => (1 : ℝ≥0∞)) x) ≤ J) :
    ∑ i, charge i ≤ (J : ℝ≥0∞) * arclength univ :=
  sum_completedShellCharges_le arclength pieces hmeas charge J hl
    (timeMultiplicity_le_of_spatial P pieces support J hpiece hmult)

end PositiveQMetric

#print axioms PositiveQMetric.sum_completedShellCharges_le_of_support
