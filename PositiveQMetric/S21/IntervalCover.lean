import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic

/-!
# SV-21.2 and SV-21.15: interval five-covering

Lemma 13.43, p. 94, lines 4967–4980, and the charged-interval selection
in Theorem 13.46, p. 97, lines 5112–5117. This is a direct application
of the pinned library's closed-ball Vitali theorem. Measures throughout
are outer measures, so no measurability of an arbitrary interval union is
presupposed.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal

namespace PositiveQMetric

/-- Closed intervals are precisely the balls needed by the five-covering
theorem, with no rational-endpoint approximation. -/
theorem s21_closedBall_midpoint (a b : ℝ) :
    closedBall ((a + b) / 2) ((b - a) / 2) = Icc a b := by
  rw [Real.closedBall_eq_Icc]
  congr 1 <;> ring

/-- A countable, disjoint five-cover of any bounded-length family of
nondegenerate closed intervals. -/
theorem s21_interval_five_cover {ι : Type*} (t : Set ι) (a b : ι → ℝ)
    (R : ℝ) (hab : ∀ i ∈ t, a i < b i)
    (hR : ∀ i ∈ t, (b i - a i) / 2 ≤ R) :
    ∃ u ⊆ t, u.Countable ∧ u.PairwiseDisjoint (fun i => Icc (a i) (b i)) ∧
      (⋃ i ∈ t, Icc (a i) (b i)) ⊆
        ⋃ i ∈ u, closedBall ((a i + b i) / 2) (5 * ((b i - a i) / 2)) := by
  obtain ⟨u, hut, hdisj, hcover⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall t
      (fun i => (a i + b i) / 2) (fun i => (b i - a i) / 2) R hR 5 (by norm_num)
  simp only [s21_closedBall_midpoint] at hdisj hcover
  have hcount : u.Countable := hdisj.countable_of_nonempty_interior (by
    intro i hi
    rw [interior_Icc]
    exact nonempty_Ioo.mpr (hab i (hut hi)))
  refine ⟨u, hut, hcount, hdisj, ?_⟩
  rintro x hx
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
  obtain ⟨j, hj, hij⟩ := hcover i hi
  exact mem_iUnion₂.mpr ⟨j, hj, hij hxi⟩

/-- The volume of a fivefold concentric dilation is five times the interval
length. This identity also holds for a degenerate interval. -/
theorem s21_volume_five_interval {a b : ℝ} (_hab : a ≤ b) :
    volume (closedBall ((a + b) / 2) (5 * ((b - a) / 2))) =
      ENNReal.ofReal 5 * ENNReal.ofReal (b - a) := by
  rw [Real.closedBall_eq_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

/-- A bound for every finite disjoint selection controls the outer measure
of the full union, with the Vitali constant five. -/
theorem s21_interval_union_volume_le {ι : Type*} (t : Set ι) (a b : ι → ℝ)
    (R B : ℝ) (hab : ∀ i ∈ t, a i < b i)
    (hR : ∀ i ∈ t, (b i - a i) / 2 ≤ R)
    (hbudget : ∀ F : Finset ι, (↑F : Set ι) ⊆ t →
      (↑F : Set ι).PairwiseDisjoint (fun i => Icc (a i) (b i)) →
      ∑ i ∈ F, (b i - a i) ≤ B) :
    volume (⋃ i ∈ t, Icc (a i) (b i)) ≤ ENNReal.ofReal (5 * B) := by
  classical
  obtain ⟨u, hut, hcount, hdisj, hcover⟩ := s21_interval_five_cover t a b R hab hR
  have : Countable u := hcount.to_subtype
  have hsum : (∑' i : u, ENNReal.ofReal (b i - a i)) ≤ ENNReal.ofReal B := by
    apply ENNReal.summable.tsum_le_of_sum_le
    intro F
    have hsub : (↑(F.image Subtype.val) : Set ι) ⊆ t := by
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact hut j.property
    have hd : (↑(F.image Subtype.val) : Set ι).PairwiseDisjoint
        (fun i => Icc (a i) (b i)) := by
      intro i hi j hj hij
      obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨j', _, rfl⟩ := Finset.mem_image.mp hj
      exact hdisj i'.property j'.property hij
    have hb := hbudget (F.image Subtype.val) hsub hd
    rw [Finset.sum_image (fun i _ j _ hij => Subtype.ext hij)] at hb
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun (i : u) (_hi : i ∈ F) => sub_nonneg.mpr (hab i (hut i.property)).le)]
    exact ENNReal.ofReal_le_ofReal hb
  have hvol : (∑' i : u,
      volume (closedBall ((a i + b i) / 2) (5 * ((b i - a i) / 2)))) ≤
        ENNReal.ofReal 5 * ENNReal.ofReal B := by
    simp_rw [s21_volume_five_interval (hab _ (hut (Subtype.property _))).le]
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul' le_rfl hsum
  calc
    volume (⋃ i ∈ t, Icc (a i) (b i)) ≤
        volume (⋃ i ∈ u, closedBall ((a i + b i) / 2) (5 * ((b i - a i) / 2))) :=
      measure_mono hcover
    _ = volume (⋃ i : u, closedBall ((a i + b i) / 2) (5 * ((b i - a i) / 2))) := by
      congr 1
      exact biUnion_eq_iUnion _ _
    _ ≤ ∑' i : u, volume (closedBall ((a i + b i) / 2) (5 * ((b i - a i) / 2))) :=
      measure_iUnion_le _
    _ ≤ ENNReal.ofReal 5 * ENNReal.ofReal B := hvol
    _ = ENNReal.ofReal (5 * B) := (ENNReal.ofReal_mul (by norm_num)).symm

end PositiveQMetric

#print axioms PositiveQMetric.s21_interval_five_cover
#print axioms PositiveQMetric.s21_interval_union_volume_le
