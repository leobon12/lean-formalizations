import PositiveQMetric.S21.IntervalCover

/-!
# SV-21.15: selecting disjoint intervals from disjoint charges

Theorem 13.46, paper p. 97, text lines 5112–5117. Parameter intervals
may overlap and need not be confined to disjoint spatial regions. Only
the measurable charges are pairwise disjoint. Degenerate intervals are
allowed and have length zero.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal

namespace PositiveQMetric

/-- SV-21.15: a disjoint-interior subfamily carries at least one fifth
of the lower bound on the total disjoint time charge. Substitute
`mass = n*b*q*S` to obtain the source's displayed bound. -/
theorem exists_disjoint_intervals_of_disjoint_charges {ι : Type*}
    (F : Finset ι) (a b : ι → ℝ) (H : ι → Set ℝ) {T mass : ℝ}
    (hinside : ∀ i ∈ F, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ T)
    (hH : ∀ i ∈ F, MeasurableSet (H i))
    (hHJ : ∀ i ∈ F, H i ⊆ Icc (a i) (b i))
    (hdisjH : (↑F : Set ι).PairwiseDisjoint H)
    (hmass : ENNReal.ofReal mass ≤ ∑ i ∈ F, volume (H i)) :
    ∃ G : Finset ι, G ⊆ F ∧
      (∀ i ∈ G, ∀ j ∈ G, i ≠ j → b i ≤ a j ∨ b j ≤ a i) ∧
      mass / 5 ≤ ∑ i ∈ G, (b i - a i) := by
  classical
  obtain ⟨u, huF, hdisju, hcover⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall (↑F : Set ι)
      (fun i => (a i + b i) / 2) (fun i => (b i - a i) / 2) (T / 2)
      (fun i hi => by linarith [(hinside i hi).1, (hinside i hi).2.2]) 5 (by norm_num)
  have hu : u.Finite := F.finite_toSet.subset huF
  let G := hu.toFinset
  have hG : ∀ i, i ∈ G ↔ i ∈ u := fun i => hu.mem_toFinset
  have hGF : G ⊆ F := fun i hi => huF ((hG i).mp hi)
  have hd : (↑G : Set ι).PairwiseDisjoint (fun i => Icc (a i) (b i)) := by
    simpa only [G, hu.coe_toFinset, s21_closedBall_midpoint] using hdisju
  have hcov : (⋃ i ∈ F, Icc (a i) (b i)) ⊆
      ⋃ i ∈ G, closedBall ((a i + b i) / 2) (5 * ((b i - a i) / 2)) := by
    rintro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    obtain ⟨j, hj, hij⟩ := hcover i hi
    rw [s21_closedBall_midpoint] at hij
    exact mem_iUnion₂.mpr ⟨j, (hG j).mpr hj, hij hxi⟩
  have hsum0 : 0 ≤ ∑ i ∈ G, (b i - a i) :=
    Finset.sum_nonneg (fun i hi => sub_nonneg.mpr (hinside i (hGF hi)).2.1)
  have hmeasure : ENNReal.ofReal mass ≤ ENNReal.ofReal (5 * ∑ i ∈ G, (b i - a i)) := by
    calc
      ENNReal.ofReal mass ≤ ∑ i ∈ F, volume (H i) := hmass
      _ = volume (⋃ i ∈ F, H i) := (measure_biUnion_finset hdisjH hH).symm
      _ ≤ volume (⋃ i ∈ F, Icc (a i) (b i)) := by
        apply measure_mono
        exact iUnion₂_mono (fun i hi => hHJ i hi)
      _ ≤ volume (⋃ i ∈ G, closedBall ((a i + b i) / 2) (5 * ((b i - a i) / 2))) :=
        measure_mono hcov
      _ ≤ ∑ i ∈ G, volume (closedBall ((a i + b i) / 2) (5 * ((b i - a i) / 2))) :=
        measure_biUnion_finset_le G _
      _ = ∑ i ∈ G, ENNReal.ofReal 5 * ENNReal.ofReal (b i - a i) :=
        Finset.sum_congr rfl (fun i hi => s21_volume_five_interval (hinside i (hGF hi)).2.1)
      _ = ENNReal.ofReal (5 * ∑ i ∈ G, (b i - a i)) := by
        rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg
          (fun i hi => sub_nonneg.mpr (hinside i (hGF hi)).2.1),
          ← ENNReal.ofReal_mul (by norm_num)]
  refine ⟨G, hGF, ?_, ?_⟩
  · intro i hi j hj hij
    have hdi := hd hi hj hij
    have hi' := (hinside i (hGF hi)).2.1
    have hj' := (hinside j (hGF hj)).2.1
    by_contra! hn
    have hx : max (a i) (a j) ∈ Icc (a i) (b i) :=
      ⟨le_max_left _ _, max_le hi' hn.1.le⟩
    have hy : max (a i) (a j) ∈ Icc (a j) (b j) :=
      ⟨le_max_right _ _, max_le hn.2.le hj'⟩
    exact Set.disjoint_left.mp hdi hx hy
  · have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) hsum0)).mp hmeasure
    linarith

end PositiveQMetric

#print axioms PositiveQMetric.exists_disjoint_intervals_of_disjoint_charges
