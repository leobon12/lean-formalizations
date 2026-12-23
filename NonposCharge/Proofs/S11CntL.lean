import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Proposition 11.17 (`prop:count`), part C1: hybrid paths and savings on disjoint intervals

The two estimates are for functions `I(a,b)` of two times with the triangle inequality. In the application `I(a,b) = E(P(a),P(b);𝖴)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace NonposCharge.Proofs.Cnt

/-- The hybrid path of Step 5. `S z`, `C z` are the times of the path in the support of `f_z` and in the cube of `z`. -/
theorem hybrid {ι : Type*} [DecidableEq ι] {I : ℝ → ℝ → ℝ≥0∞} (tri : ∀ a b c, I a c ≤ I a b + I b c) {S C : ι → Set ℝ} {W : Finset ι} {L : ℝ} {A : ι → ℝ≥0∞}
    (hC : ∀ z ∈ W, ∀ z' ∈ W, z ≠ z' → Disjoint (C z) (C z')) (hS : ∀ z ∈ W, IsCompact (Icc 0 L ∩ S z))
    (h1 : ∀ a b, 0 ≤ a → a ≤ b → b ≤ L → (∀ s ∈ Ioo a b, ∀ z ∈ W, s ∉ S z) → I a b ≤ ENNReal.ofReal (b - a))
    (h2 : ∀ z ∈ W, ∀ r, 0 ≤ r → r ∉ C z → ∀ tm, IsLeast (Icc r L ∩ S z) tm → ∃ s₁ s₂, r ≤ s₁ ∧ s₁ ≤ tm ∧ tm ≤ s₂ ∧ s₂ ≤ L ∧ (∀ s ∈ Icc r L ∩ S z, s ≤ s₂) ∧ s₂ ∈ C z ∧
      I s₁ s₂ ≤ ENNReal.ofReal (s₂ - s₁) + A z) :
    ∀ W' : Finset ι, W' ⊆ W → ∀ r, 0 ≤ r → r ≤ L → (∀ z ∈ W', r ∉ C z) → (∀ s ∈ Ioc r L, ∀ z ∈ W, z ∉ W' → s ∉ S z) → I r L ≤ ENNReal.ofReal (L - r) + ∑ z ∈ W', A z := by
  classical
  intro W'
  induction W' using Finset.strongInduction with
  | H W' ih =>
    intro hW' r hr hrL hrC hoff
    let M : Finset ι := W'.filter fun z => (Icc r L ∩ S z).Nonempty
    rcases M.eq_empty_or_nonempty with hM | hM
    · refine (h1 r L hr hrL le_rfl fun s hs z hz hsz => ?_).trans le_self_add
      by_cases hz' : z ∈ W'
      · have : z ∈ M := Finset.mem_filter.2 ⟨hz', s, ⟨hs.1.le, hs.2.le⟩, hsz⟩
        rw [hM] at this; exact absurd this (Finset.notMem_empty _)
      · exact hoff s ⟨hs.1, hs.2.le⟩ z hz hz' hsz
    · have hleast : ∀ z ∈ M, ∃ t, IsLeast (Icc r L ∩ S z) t := fun z hz => by
        obtain ⟨hz1, hz2⟩ := Finset.mem_filter.1 hz
        have hc : IsCompact (Icc r L ∩ S z) := by
          have e : Icc r L ∩ S z = Icc r L ∩ (Icc 0 L ∩ S z) := by
            ext s; exact ⟨fun h => ⟨h.1, ⟨hr.trans h.1.1, h.1.2⟩, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
          rw [e]; exact (hS z (hW' hz1)).inter_left isClosed_Icc
        exact hc.exists_isLeast hz2
      choose! t ht using hleast
      obtain ⟨z, hzM, hz⟩ := M.exists_min_image t hM
      have hzW' := (Finset.mem_filter.1 hzM).1
      obtain ⟨s₁, s₂, e1, e2, e3, e4, e5, e6, e7⟩ := h2 z (hW' hzW') r hr (hrC z hzW') (t z) (ht z hzM)
      have k1 : I r s₁ ≤ ENNReal.ofReal (s₁ - r) := h1 r s₁ hr e1 (e2.trans (e3.trans e4)) fun s hs z' hz' hsz => by
        have hsL : s ≤ L := hs.2.le.trans (e2.trans (e3.trans e4))
        by_cases hz'' : z' ∈ W'
        · have h3 : z' ∈ M := Finset.mem_filter.2 ⟨hz'', s, ⟨hs.1.le, hsL⟩, hsz⟩
          have h4 := (ht z' h3).2 ⟨⟨hs.1.le, hsL⟩, hsz⟩
          linarith [hz z' h3, hs.2]
        · exact hoff s ⟨hs.1, hsL⟩ z' hz' hz'' hsz
      have k2 := ih (W'.erase z) (Finset.erase_ssubset hzW') ((Finset.erase_subset _ _).trans hW') s₂ (by linarith) e4
        (fun z' hz' h => (disjoint_left.1 (hC z (hW' hzW') z' (hW' (Finset.mem_of_mem_erase hz')) (Finset.ne_of_mem_erase hz').symm) e6) h)
        (fun s hs z' hz' hz'' hsz => by
          by_cases h3 : z' = z
          · subst h3
            exact absurd (e5 s ⟨⟨by linarith [hs.1], hs.2⟩, hsz⟩) (not_le.2 hs.1)
          · exact hoff s ⟨by linarith [hs.1], hs.2⟩ z' hz' (fun h => hz'' (Finset.mem_erase.2 ⟨h3, h⟩)) hsz)
      have k3 : ENNReal.ofReal (L - r) = ENNReal.ofReal (s₁ - r) + ENNReal.ofReal (s₂ - s₁) + ENNReal.ofReal (L - s₂) := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith), ← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
      calc I r L ≤ I r s₁ + (I s₁ s₂ + I s₂ L) := (tri _ s₁ _).trans (add_le_add le_rfl (tri _ s₂ _))
        _ ≤ ENNReal.ofReal (s₁ - r) + ((ENNReal.ofReal (s₂ - s₁) + A z) + (ENNReal.ofReal (L - s₂) + ∑ z ∈ W'.erase z, A z)) := add_le_add k1 (add_le_add e7 k2)
        _ = _ := by rw [k3, ← Finset.add_sum_erase _ _ hzW']; ring

/-- Savings on disjoint intervals add up. -/
theorem savings {ι : Type*} {I : ℝ → ℝ → ℝ≥0∞} (tri : ∀ a b c, I a c ≤ I a b + I b c) {L : ℝ} (h1 : ∀ a b, 0 ≤ a → a ≤ b → b ≤ L → I a b ≤ ENNReal.ofReal (b - a))
    {s₁ s₂ : ι → ℝ} {g : ι → ℝ≥0∞} : ∀ (F : Finset ι) (a : ℝ), 0 ≤ a → a ≤ L → (∀ i ∈ F, a ≤ s₁ i ∧ s₁ i ≤ s₂ i ∧ s₂ i ≤ L ∧ I (s₁ i) (s₂ i) + g i ≤ ENNReal.ofReal (s₂ i - s₁ i)) →
      (∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (Icc (s₁ i) (s₂ i)) (Icc (s₁ j) (s₂ j))) → I a L + ∑ i ∈ F, g i ≤ ENNReal.ofReal (L - a) := by
  classical
  intro F
  induction F using Finset.strongInduction with
  | H F ih =>
    intro a ha haL hF hdis
    rcases F.eq_empty_or_nonempty with rfl | hne
    · rw [Finset.sum_empty, add_zero]; exact h1 a L ha haL le_rfl
    obtain ⟨i, hi, hmin⟩ := F.exists_min_image s₁ hne
    obtain ⟨e1, e2, e3, e4⟩ := hF i hi
    have k := ih (F.erase i) (Finset.erase_ssubset hi) (s₂ i) (by linarith) e3 (fun j hj => by
      obtain ⟨f1, f2, f3, f4⟩ := hF j (Finset.mem_of_mem_erase hj)
      refine ⟨?_, f2, f3, f4⟩
      by_contra h
      exact disjoint_left.1 (hdis i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm) ⟨hmin j (Finset.mem_of_mem_erase hj), (not_le.1 h).le⟩ ⟨le_rfl, f2⟩)
      (fun j hj j' hj' => hdis j (Finset.mem_of_mem_erase hj) j' (Finset.mem_of_mem_erase hj'))
    have k3 : ENNReal.ofReal (L - a) = ENNReal.ofReal (s₁ i - a) + (ENNReal.ofReal (s₂ i - s₁ i) + ENNReal.ofReal (L - s₂ i)) := by
      rw [← ENNReal.ofReal_add (by linarith) (by linarith), ← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
    calc I a L + ∑ i ∈ F, g i ≤ (I a (s₁ i) + (I (s₁ i) (s₂ i) + I (s₂ i) L)) + ∑ i ∈ F, g i := add_le_add ((tri _ (s₁ i) _).trans (add_le_add le_rfl (tri _ (s₂ i) _))) le_rfl
      _ = I a (s₁ i) + ((I (s₁ i) (s₂ i) + g i) + (I (s₂ i) L + ∑ i ∈ F.erase i, g i)) := by rw [← Finset.add_sum_erase _ _ hi]; ring
      _ ≤ _ := by rw [k3]; exact add_le_add (h1 _ _ ha e1 (e2.trans e3)) (add_le_add e4 k)

/-- The number of intervals with savings, when the times in the disjoint sets `R i` add up. -/
theorem act_count {ι : Type*} {I : ℝ → ℝ → ℝ≥0∞} (tri : ∀ a b c, I a c ≤ I a b + I b c) {L : ℝ} (hL : 0 ≤ L) (h1 : ∀ a b, 0 ≤ a → a ≤ b → b ≤ L → I a b ≤ ENNReal.ofReal (b - a))
    {s₁ s₂ : ι → ℝ} {R : ι → Set ℝ} {F : Finset ι} {c β δ : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (hδ : ENNReal.ofReal (L - δ) ≤ I 0 L)
    (hF : ∀ i ∈ F, 0 ≤ s₁ i ∧ s₁ i ≤ s₂ i ∧ s₂ i ≤ L ∧ I (s₁ i) (s₂ i) ≤ ENNReal.ofReal ((1 - c) * (s₂ i - s₁ i)) ∧ ENNReal.ofReal β ≤ volume (Icc (s₁ i) (s₂ i) ∩ R i))
    (hRm : ∀ i ∈ F, MeasurableSet (Icc 0 L ∩ R i))
    (hR : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (R i) (R j)) : (F.card : ℝ) * β ≤ 5 * δ / c := by
  classical
  let x : ι → ℝ := fun i => (s₁ i + s₂ i) / 2
  let ρ : ι → ℝ := fun i => (s₂ i - s₁ i) / 2
  have hball : ∀ i, Metric.closedBall (x i) (ρ i) = Icc (s₁ i) (s₂ i) := fun i => by
    rw [Real.closedBall_eq_Icc]; congr 1 <;> simp only [x, ρ] <;> ring
  obtain ⟨u, huF, hu1, hu2⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall (F : Set ι) x ρ (L / 2)
    (fun i hi => by obtain ⟨e1, -, e3, -⟩ := hF i hi; simp only [ρ]; linarith) 5 (by norm_num)
  let G : Finset ι := F.filter fun i => i ∈ u
  have hG : ∀ i, i ∈ G ↔ i ∈ u := fun i => ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨huF h, h⟩⟩
  have hGF : G ⊆ F := Finset.filter_subset _ _
  have k1 : (F.card : ℝ≥0∞) * ENNReal.ofReal β ≤ ∑ i ∈ G, ENNReal.ofReal (5 * (s₂ i - s₁ i)) := by
    calc (F.card : ℝ≥0∞) * ENNReal.ofReal β = ∑ _i ∈ F, ENNReal.ofReal β := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ F, volume (Icc (s₁ i) (s₂ i) ∩ R i) := Finset.sum_le_sum fun i hi => (hF i hi).2.2.2.2
      _ = volume (⋃ i ∈ F, Icc (s₁ i) (s₂ i) ∩ R i) := by
          refine (measure_biUnion_finset (fun i hi j hj hij => ((hR i hi j hj hij).mono inter_subset_right inter_subset_right)) fun i hi => ?_).symm
          obtain ⟨e1, -, e3, -⟩ := hF i hi
          have e : Icc (s₁ i) (s₂ i) ∩ R i = Icc (s₁ i) (s₂ i) ∩ (Icc 0 L ∩ R i) := by
            ext s; exact ⟨fun h => ⟨h.1, ⟨e1.trans h.1.1, h.1.2.trans e3⟩, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
          rw [e]; exact measurableSet_Icc.inter (hRm i hi)
      _ ≤ volume (⋃ i ∈ G, Metric.closedBall (x i) (5 * ρ i)) := measure_mono fun s hs => by
          obtain ⟨i, hi, hs⟩ := mem_iUnion₂.1 hs
          obtain ⟨j, hj, hij⟩ := hu2 i hi
          exact mem_iUnion₂.2 ⟨j, (hG j).2 hj, hij (by rw [hball]; exact hs.1)⟩
      _ ≤ ∑ i ∈ G, volume (Metric.closedBall (x i) (5 * ρ i)) := measure_biUnion_finset_le _ _
      _ = _ := Finset.sum_congr rfl fun i _ => by rw [Real.volume_closedBall]; congr 1; simp only [ρ]; ring
  have k2 := savings tri h1 (s₁ := s₁) (s₂ := s₂) (g := fun i => ENNReal.ofReal (c * (s₂ i - s₁ i))) G 0 le_rfl hL (fun i hi => by
    obtain ⟨e1, e2, e3, e4, -⟩ := hF i (hGF hi)
    refine ⟨e1, e2, e3, (add_le_add e4 le_rfl).trans_eq ?_⟩
    rw [← ENNReal.ofReal_add (mul_nonneg (by linarith [hc.2]) (by linarith)) (mul_nonneg hc.1.le (by linarith))]; congr 1; ring)
    (fun i hi j hj hij => by have := hu1 ((hG i).1 hi) ((hG j).1 hj) hij; simpa only [Function.onFun, hball] using this)
  have hnn : ∀ i ∈ G, 0 ≤ s₂ i - s₁ i := fun i hi => by linarith [(hF i (hGF hi)).2.1]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i hi => mul_nonneg hc.1.le (hnn i hi)] at k2
  have k3 : ENNReal.ofReal (L - δ) + ENNReal.ofReal (∑ i ∈ G, c * (s₂ i - s₁ i)) ≤ ENNReal.ofReal (L - 0) := (add_le_add hδ le_rfl).trans k2
  have hs0 : 0 ≤ ∑ i ∈ G, c * (s₂ i - s₁ i) := Finset.sum_nonneg fun i hi => mul_nonneg hc.1.le (hnn i hi)
  have k4 : ∑ i ∈ G, c * (s₂ i - s₁ i) ≤ δ := by
    have h5 : ENNReal.ofReal (L - δ + ∑ i ∈ G, c * (s₂ i - s₁ i)) ≤ ENNReal.ofReal (L - 0) := ENNReal.ofReal_add_le.trans k3
    rw [ENNReal.ofReal_le_ofReal_iff (by linarith)] at h5
    linarith
  rw [← ENNReal.ofReal_sum_of_nonneg fun i hi => mul_nonneg (by norm_num) (hnn i hi), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i hi => mul_nonneg (by norm_num) (hnn i hi))] at k1
  rw [← Finset.mul_sum] at k1 k4
  rw [le_div_iff₀ hc.1]
  nlinarith [mul_le_mul_of_nonneg_right k1 hc.1.le]

end NonposCharge.Proofs.Cnt
