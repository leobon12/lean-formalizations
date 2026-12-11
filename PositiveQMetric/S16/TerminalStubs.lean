import PositiveQMetric.Metric.Weighted
import Mathlib.Tactic.Linarith

/-!
# Arbitrarily short terminal stubs

SV-16.5–6, Lemma 13.17, paper p. 67, text lines 3562–3567 and
3590–3597. Stub costs are measured in the original extended metric.
The proof reuses continuity of the real variation function for a finite
metric-continuous path, and establishes finiteness before using `toReal`.
-/

set_option autoImplicit false
noncomputable section

namespace PositiveQMetric

open Set Metric
open LQGMetric.MetricGeometry HigherDimLQGMetric
open scoped ENNReal

/-- Any terminal parameter stub of a finite continuous path can be made
arbitrarily short in its own extended metric (SV-16.5). -/
theorem s16_exists_short_terminal_stub {X : Type*} (E : ExtMetric X)
    (P : ℝ → X) (hP : E.IsCurve P 0 1) (hfinite : E.len P 0 1 ≠ ∞)
    {η : ℝ} (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ E.len P t 1 < ENNReal.ofReal η := by
  let σ := variationOnFromTo (E.pt ∘ P) (Icc (0 : ℝ) 1) 0
  have hσ : ContinuousOn σ (Icc (0 : ℝ) 1) :=
    continuousOn_variationOnFromTo zero_le_one hP.2 hfinite
  obtain ⟨ρ, hρ, hbound⟩ := Metric.continuousWithinAt_iff.mp
    (hσ 1 (right_mem_Icc.mpr zero_le_one)) η hη
  let ε : ℝ := min ρ 1 / 2
  have hε : 0 < ε := by dsimp [ε]; exact div_pos (lt_min hρ zero_lt_one) (by norm_num)
  have hερ : ε < ρ := by
    have hle : min ρ 1 ≤ ρ := min_le_left _ _
    dsimp [ε]
    linarith
  have hε1 : ε < 1 := by
    have hle : min ρ 1 ≤ 1 := min_le_right _ _
    dsimp [ε]
    linarith
  let t : ℝ := 1 - ε
  have ht : t ∈ Icc (0 : ℝ) 1 := by constructor <;> dsimp [t] <;> linarith
  have htpos : 0 < t := by dsimp [t]; linarith
  have htlt : t < 1 := by dsimp [t]; linarith
  have hdist : dist t 1 < ρ := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)]
    dsimp [t]
    linarith
  have hσdist : dist (σ t) (σ 1) < η := hbound ht hdist
  have hσt : σ t = (E.len P 0 t).toReal := by
    dsimp [σ]
    rw [variationOnFromTo.eq_of_le _ _ ht.1,
      inter_eq_right.mpr (Icc_subset_Icc le_rfl ht.2)]
    rfl
  have hσ1 : σ 1 = (E.len P 0 1).toReal := by
    dsimp [σ]
    rw [variationOnFromTo.eq_of_le _ _ zero_le_one, inter_self]
    rfl
  have h0t : E.len P 0 t ≠ ∞ :=
    ne_top_of_le_ne_top hfinite (curveLength_mono (E.pt ∘ P) le_rfl ht.2)
  have ht1 : E.len P t 1 ≠ ∞ :=
    ne_top_of_le_ne_top hfinite (curveLength_mono (E.pt ∘ P) ht.1 le_rfl)
  have hadd : (E.len P 0 t).toReal + (E.len P t 1).toReal =
      (E.len P 0 1).toReal := by
    rw [← ENNReal.toReal_add h0t ht1, E.len_add P ht.1 ht.2]
  have htail : (E.len P t 1).toReal < η := by
    rw [Real.dist_eq, hσt, hσ1] at hσdist
    have habs := (abs_lt.mp hσdist).1
    linarith
  refine ⟨t, htpos, htlt, ?_⟩
  apply (ENNReal.toReal_lt_toReal ht1 ENNReal.ofReal_ne_top).mp
  simpa only [ENNReal.toReal_ofReal hη.le] using htail

end PositiveQMetric
