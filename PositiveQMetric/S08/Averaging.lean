import PositiveQMetric.Metric.Length
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!+# Coordinate-shell averaging, including extended nonnegative sums

SV-08.3, Lemma 8.1 and (8.1), paper text lines 1652–1672.
The cell budgets are integrated before selecting the coordinate level.
The overlap estimate used below is precisely the deterministic conclusion of
SV-08.2. There is no field assumption or integrability assumption hidden in
the infinite-scale statement.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

/-- A finite cell partition's nonnegative budget at a coordinate level. -/
def armCellBudget {α T : Type*} (S : Finset α) (cell : T → α) (U : α → ℝ≥0∞)
    (t : T) : ℝ≥0∞ := ∑ z ∈ S, {s | cell s = z}.indicator (fun _ => U z) t

theorem armCellBudget_eq {α T : Type*} {S : Finset α} {cell : T → α}
    {U : α → ℝ≥0∞} {t : T} (ht : cell t ∈ S) :
    armCellBudget S cell U t = U (cell t) := by
  classical
  unfold armCellBudget
  rw [Finset.sum_eq_single (cell t)]
  · simp
  · intro z _ hz
    simp [Ne.symm hz]
  · exact fun h => (h ht).elim

theorem measurable_armCellBudget {α T : Type*} [MeasurableSpace T]
    (S : Finset α) (cell : T → α) (U : α → ℝ≥0∞)
    (hcell : ∀ z ∈ S, MeasurableSet {t | cell t = z}) :
    Measurable (armCellBudget S cell U) := by
  classical
  exact Finset.measurable_fun_sum S fun z hz => measurable_const.indicator (hcell z hz)

/-- Integrate one scale's upper budget. The visited-cell charges are paid once. -/
theorem lintegral_armCellBudget_le {α T : Type*} [MeasurableSpace T]
    (μ : Measure T) (S : Finset α) (cell : T → α) (U l : α → ℝ≥0∞)
    (r A J len : ℝ≥0∞)
    (hcell : ∀ z ∈ S, MeasurableSet {t | cell t = z})
    (hwidth : ∀ z ∈ S, μ {t | cell t = z} ≤ r)
    (hupper : ∀ z ∈ S, U z ≤ A * l z)
    (hcharge : ∑ z ∈ S, l z ≤ J * len) :
    ∫⁻ t, armCellBudget S cell U t ∂μ ≤ r * A * J * len := by
  classical
  calc
    ∫⁻ t, armCellBudget S cell U t ∂μ =
        ∑ z ∈ S, U z * μ {t | cell t = z} := by
      change (∫⁻ t, ∑ z ∈ S, {s | cell s = z}.indicator (fun _ => U z) t ∂μ) = _
      rw [lintegral_finsetSum _
        (fun z hz => measurable_const.indicator (hcell z hz))]
      apply Finset.sum_congr rfl
      intro z hz
      rw [lintegral_indicator (hcell z hz), lintegral_const, Measure.restrict_apply_univ]
    _ ≤ ∑ z ∈ S, (A * l z) * r := by
      exact Finset.sum_le_sum fun z hz => mul_le_mul' (hupper z hz) (hwidth z hz)
    _ = r * A * ∑ z ∈ S, l z := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ ≤ r * A * (J * len) := mul_le_mul' le_rfl hcharge
    _ = r * A * J * len := by ring

/-- The actual budget at a selected coordinate level is at most its integrated
bound. This statement covers every countable set of scales, including the
infinite tail, and permits an infinite right side. -/
theorem coordinate_budget_averaging {κ α : Type*} [Countable κ]
    {a b : ℝ} (hab : a < b)
    (S : κ → Finset α) (cell : κ → ℝ → α) (U l : κ → α → ℝ≥0∞)
    (r A J : κ → ℝ≥0∞) (len : ℝ≥0∞)
    (hcell : ∀ k z, z ∈ S k → MeasurableSet {t | cell k t = z})
    (hwidth : ∀ k z, z ∈ S k →
      (volume.restrict (Icc a b)) {t | cell k t = z} ≤ r k)
    (hupper : ∀ k z, z ∈ S k → U k z ≤ A k * l k z)
    (hcharge : ∀ k, ∑ z ∈ S k, l k z ≤ J k * len) :
    ∃ t ∈ Icc a b, (∑' k, armCellBudget (S k) (cell k) (U k) t) ≤
      len / ENNReal.ofReal (b - a) * ∑' k, r k * A k * J k := by
  let F : ℝ → ℝ≥0∞ := fun t => ∑' k, armCellBudget (S k) (cell k) (U k) t
  have hF : Measurable F := Measurable.tsum
    (fun k => measurable_armCellBudget (S k) (cell k) (U k) (hcell k))
  have hint : ∫⁻ t in Icc a b, F t ≤ len * ∑' k, r k * A k * J k := by
    rw [show F = fun t => ∑' k, armCellBudget (S k) (cell k) (U k) t from rfl]
    rw [lintegral_tsum (fun k =>
      (measurable_armCellBudget (S k) (cell k) (U k) (hcell k)).aemeasurable)]
    calc
      _ ≤ ∑' k, r k * A k * J k * len := ENNReal.tsum_le_tsum
        (fun k => lintegral_armCellBudget_le _ _ _ _ _ _ _ _ _
          (hcell k) (hwidth k) (hupper k) (hcharge k))
      _ = len * ∑' k, r k * A k * J k := by
        rw [ENNReal.tsum_mul_right]
        ring
  obtain ⟨t, ht, havg⟩ := exists_le_setLAverage
    (μ := volume) (s := Icc a b) (f := F)
    (by rw [Real.volume_Icc]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne')
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) hF.aemeasurable
  refine ⟨t, ht, havg.trans ?_⟩
  rw [setLAverage_eq, Real.volume_Icc]
  calc
    _ ≤ (len * ∑' k, r k * A k * J k) / ENNReal.ofReal (b - a) :=
      ENNReal.div_le_div_right hint _
    _ = len / ENNReal.ofReal (b - a) * ∑' k, r k * A k * J k := by
      simp only [div_eq_mul_inv]
      ring

/-- Lemma 8.1 for the shared actual internal set-to-set distance.
`hattach` is the point-to-core estimate at the actual section point, as required
by the corrected blueprint; its image point lies on the original arm. -/
theorem coordinate_averaging {X κ α : Type*} [Countable κ]
    (D : ExtMetric X) (V : Set X) (P K : Set V)
    {a b : ℝ} (hab : a < b)
    (x : Icc a b → V) (hsection : ∀ t, x t ∈ P)
    (S : κ → Finset α) (cell : κ → ℝ → α) (U l : κ → α → ℝ≥0∞)
    (r A J : κ → ℝ≥0∞) (len : ℝ≥0∞)
    (hcell : ∀ k z, z ∈ S k → MeasurableSet {t | cell k t = z})
    (hwidth : ∀ k z, z ∈ S k →
      (volume.restrict (Icc a b)) {t | cell k t = z} ≤ r k)
    (hupper : ∀ k z, z ∈ S k → U k z ≤ A k * l k z)
    (hcharge : ∀ k, ∑ z ∈ S k, l k z ≤ J k * len)
    (hattach : ∀ t : Icc a b,
      D.internalSetDist V {x t} K ≤
        ∑' k, armCellBudget (S k) (cell k) (U k) t.val) :
    D.internalSetDist V P K ≤
      len / ENNReal.ofReal (b - a) * ∑' k, r k * A k * J k := by
  obtain ⟨t, ht, hbudget⟩ := coordinate_budget_averaging hab S cell U l r A J len
    hcell hwidth hupper hcharge
  have hset : D.internalSetDist V P K ≤ D.internalSetDist V {x ⟨t, ht⟩} K :=
    D.internalSetDist_anti_sets V (singleton_subset_iff.mpr (hsection ⟨t, ht⟩))
      (Subset.refl _)
  exact hset.trans ((hattach ⟨t, ht⟩).trans hbudget)

end PositiveQMetric

#print axioms PositiveQMetric.coordinate_budget_averaging
#print axioms PositiveQMetric.coordinate_averaging
