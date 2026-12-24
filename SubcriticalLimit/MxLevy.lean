import SubcriticalLimit.MxWalk

/-! # For Lemma 2.1: Lévy's inequality for a white-noise family with orthogonal increments -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge NonposCharge.Proofs
open scoped ENNReal NNReal RealInnerProductSpace

namespace SubcriticalLimit.Mx

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}

theorem noise_nonneg_ge (hW : IsWhiteNoise P W) (f : WhiteNoiseIndex d) {b : ℝ} (hb : b = 1 ∨ b = -1) : 1 ≤ 2 * P {ω | 0 ≤ b * W f ω} := by
  have := hW.isProbabilityMeasure
  have key : ∀ A : Set Ω, MeasurableSet A → P.real Aᶜ ≤ 1 / 2 → 1 ≤ 2 * P A := fun A hA h => by
    rw [probReal_compl_eq_one_sub hA] at h
    have h2 : (1 / 2 : ℝ) ≤ P.real A := by linarith
    have h3 : ENNReal.ofReal (1 / 2) ≤ P A := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P A)]; exact ENNReal.ofReal_le_ofReal h2
    calc (1 : ℝ≥0∞) = 2 * ENNReal.ofReal (1 / 2) := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
      _ ≤ _ := by gcongr
  refine key _ (measurableSet_le measurable_const ((hW.measurable f).const_mul b)) ?_
  have h1 := noise_pos_le hW f
  have h2 := noise_half hW f 0
  rw [neg_zero] at h2
  rcases hb with rfl | rfl
  · rw [h2] at h1
    refine le_trans (le_of_eq ?_) h1
    congr 1; ext ω
    change ¬ 0 ≤ 1 * W f ω ↔ W f ω < 0
    rw [one_mul, not_le]
  · refine le_trans (le_of_eq ?_) h1
    congr 1; ext ω
    change ¬ 0 ≤ -1 * W f ω ↔ 0 < W f ω
    rw [not_le]; constructor <;> intro h <;> linarith

/-- **Lévy's inequality**: if the increments `g_i - f_{k,i}` after time `k` are orthogonal to the past, then
`P[∃ k ∈ S, ∃ i, |W(f_{k,i})| > u] ≤ 2 P[∃ i, |W(g_i)| > u]`. -/
theorem levy {ι : Type*} [LinearOrder ι] (hW : IsWhiteNoise P W) (S : Finset ι) (f : ι → ℕ → WhiteNoiseIndex d) (g : ℕ → WhiteNoiseIndex d)
    (horth : ∀ k ∈ S, ∀ j ∈ S, j ≤ k → ∀ i i', ⟪f j i', g i - f k i⟫ = 0) (u : ℝ) :
    P {ω | ∃ k ∈ S, ∃ i, u < |W (f k i) ω|} ≤ 2 * P {ω | ∃ i, u < |W (g i) ω|} := by
  classical
  -- first passage at time `k`, first index `i`
  let T : S × ℕ → Set Ω := fun p => {ω | (∀ j ∈ S, j < p.1 → ∀ i', |W (f j i') ω| ≤ u) ∧ (∀ i' < p.2, |W (f p.1 i') ω| ≤ u) ∧ u < |W (f p.1 p.2) ω|}
  have habs : ∀ v, Measurable fun ω => |W v ω| := fun v => (hW.measurable v).abs
  have hTm : ∀ p, MeasurableSet (T p) := fun p => by
    refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (measurableSet_lt (measurable_const (a := u)) (habs _)))
    · exact (MeasurableSet.iInter fun j : S => MeasurableSet.iInter fun _ : (j : ι) < p.1 => MeasurableSet.iInter fun i' : ℕ => measurableSet_le (habs (f j i')) (measurable_const (a := u))).congr (by
        ext ω; simp only [mem_iInter]; exact ⟨fun h j hj => h ⟨j, hj⟩, fun h j => h j j.2⟩)
    · exact (MeasurableSet.iInter fun i' : ℕ => MeasurableSet.iInter fun _ : i' < p.2 => measurableSet_le (habs (f p.1 i')) (measurable_const (a := u))).congr (by
        ext ω; simp only [mem_iInter]; exact Iff.rfl)
  have hdisj : Pairwise fun p p' => Disjoint (T p) (T p') := by
    rintro ⟨k, i⟩ ⟨k', i'⟩ hne
    refine disjoint_left.2 fun ω h h' => ?_
    rcases lt_trichotomy (k : ι) k' with hk | hk | hk
    · exact (h'.1 k k.2 hk i).not_gt h.2.2
    · obtain rfl : k = k' := Subtype.ext hk
      rcases lt_trichotomy i i' with hi | hi | hi
      · exact (h'.2.1 i hi).not_gt h.2.2
      · exact hne (by rw [hi])
      · exact (h.2.1 i' hi).not_gt h'.2.2
    · exact (h.1 k' k'.2 hk i').not_gt h'.2.2
  have hcov : {ω | ∃ k ∈ S, ∃ i, u < |W (f k i) ω|} ⊆ ⋃ p, T p := by
    rintro ω ⟨k, hk, i, hi⟩
    have hne : (S.filter fun k => ∃ i, u < |W (f k i) ω|).Nonempty := ⟨k, Finset.mem_filter.2 ⟨hk, i, hi⟩⟩
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.min'_mem _ hne)
    refine mem_iUnion.2 ⟨(⟨_, h1⟩, Nat.find h2), fun j hj hlt i' => ?_, fun i' hi' => not_lt.1 (Nat.find_min h2 hi'), Nat.find_spec h2⟩
    refine not_lt.1 fun hcon => ?_
    exact (Finset.min'_le _ j (Finset.mem_filter.2 ⟨hj, i', hcon⟩)).not_gt hlt
  -- symmetry of the increment
  have hhalf : ∀ p, P (T p) ≤ 2 * P (T p ∩ {ω | u < |W (g p.2) ω|}) := fun ⟨k, i⟩ => by
    have hsgn : ∀ b : ℝ, b = 1 ∨ b = -1 → P (T (k, i) ∩ {ω | 0 < b * W (f k i) ω}) ≤ 2 * P (T (k, i) ∩ {ω | 0 < b * W (f k i) ω} ∩ {ω | u < |W (g i) ω|}) := fun b hb => by
      have hi := hW.indepFun_of_inner_eq_zero (fun q : {j // j ∈ S ∧ j ≤ k} × ℕ => f q.1 q.2) (fun _ : Unit => g i - f k i) fun q _ => horth k k.2 q.1 q.1.2.1 q.1.2.2 i q.2
      let k' : {j // j ∈ S ∧ j ≤ k} := ⟨k, k.2, le_rfl⟩
      let A : Set ({j // j ∈ S ∧ j ≤ k} × ℕ → ℝ) := {y | (∀ j : {j // j ∈ S ∧ j ≤ k}, (j : ι) < k → ∀ i', |y (j, i')| ≤ u) ∧ (∀ i' < i, |y (k', i')| ≤ u) ∧ u < |y (k', i)| ∧ 0 < b * y (k', i)}
      have hy : ∀ q, Measurable fun y : {j // j ∈ S ∧ j ≤ k} × ℕ → ℝ => |y q| := fun q => (measurable_pi_apply q).abs
      have hfin : Countable {j // j ∈ S ∧ j ≤ (k : ι)} := (S.countable_toSet.mono fun j (hj : j ∈ S ∧ j ≤ (k : ι)) => hj.1).to_subtype
      have hA : MeasurableSet A := by
        have hb1 : Measurable fun y : {j // j ∈ S ∧ j ≤ (k : ι)} × ℕ → ℝ => b * y (k', i) := measurable_const.mul (measurable_pi_apply _)
        refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter (measurableSet_lt (measurable_const (a := u)) (hy _)) (measurableSet_lt (measurable_const (a := (0 : ℝ))) hb1)))
        · exact (MeasurableSet.iInter fun j : {j // j ∈ S ∧ j ≤ (k : ι)} => MeasurableSet.iInter fun _ : (j : ι) < k => MeasurableSet.iInter fun i' : ℕ => measurableSet_le (hy (j, i')) (measurable_const (a := u))).congr (by
            ext ω; simp only [mem_iInter]; exact Iff.rfl)
        · exact (MeasurableSet.iInter fun i' : ℕ => MeasurableSet.iInter fun _ : i' < i => measurableSet_le (hy (k', i')) (measurable_const (a := u))).congr (by
            ext ω; simp only [mem_iInter]; exact Iff.rfl)
      have hb2 : Measurable fun y : Unit → ℝ => b * y () := measurable_const.mul (measurable_pi_apply _)
      have hB : MeasurableSet {y : Unit → ℝ | 0 ≤ b * y ()} := measurableSet_le (measurable_const (a := (0 : ℝ))) hb2
      have h := hi.measure_inter_preimage_eq_mul _ _ hA hB
      have e1 : (fun ω (q : {j // j ∈ S ∧ j ≤ k} × ℕ) => W (f q.1 q.2) ω) ⁻¹' A = T (k, i) ∩ {ω | 0 < b * W (f k i) ω} := by
        ext ω
        constructor
        · rintro ⟨h1, h2, h3, h4⟩
          exact ⟨⟨fun j hj hlt i' => h1 ⟨j, hj, hlt.le⟩ hlt i', h2, h3⟩, h4⟩
        · rintro ⟨⟨h1, h2, h3⟩, h4⟩
          exact ⟨fun j hlt i' => h1 j j.2.1 hlt i', h2, h3, h4⟩
      rw [e1] at h
      calc P (T (k, i) ∩ {ω | 0 < b * W (f k i) ω}) = P (T (k, i) ∩ {ω | 0 < b * W (f k i) ω}) * 1 := (mul_one _).symm
        _ ≤ P (T (k, i) ∩ {ω | 0 < b * W (f k i) ω}) * (2 * P {ω | 0 ≤ b * W (g i - f k i) ω}) := by gcongr; exact noise_nonneg_ge hW _ hb
        _ = 2 * P (T (k, i) ∩ {ω | 0 < b * W (f k i) ω} ∩ {ω | 0 ≤ b * W (g i - f k i) ω}) := by rw [mul_left_comm]; exact congrArg _ h.symm
        _ ≤ _ := by
          refine mul_le_mul_right (measure_mono_ae ?_) 2
          filter_upwards [hW.sub_ae (g i) (f k i)] with ω hω
          rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨⟨h1, h2⟩, ?_⟩
          have h1' : u < |W (f k i) ω| := h1.2.2
          have h2' : 0 < b * W (f k i) ω := h2
          have h3' : 0 ≤ b * W (g i - f k i) ω := h3
          rw [hω] at h3'
          change u < |W (g i) ω|
          rcases hb with rfl | rfl
          · rw [abs_of_pos (by linarith)] at h1'
            exact (by linarith : u < W (g i) ω).trans_le (le_abs_self _)
          · rw [abs_of_neg (by linarith)] at h1'
            exact (by linarith : u < -W (g i) ω).trans_le (neg_le_abs _)
    by_cases hu : 0 ≤ u
    · have hsplit : T (k, i) = T (k, i) ∩ {ω | 0 < 1 * W (f k i) ω} ∪ T (k, i) ∩ {ω | 0 < -1 * W (f k i) ω} := by
        rw [← inter_union_distrib_left]
        refine (inter_eq_left.2 fun ω h => ?_).symm
        have : 0 < |W (f k i) ω| := hu.trans_lt h.2.2
        rcases lt_or_gt_of_ne (abs_pos.1 this) with h0 | h0
        · exact Or.inr (show 0 < -1 * W (f k i) ω by linarith)
        · exact Or.inl (show 0 < 1 * W (f k i) ω by linarith)
      have hdis : Disjoint (T (k, i) ∩ {ω | 0 < 1 * W (f k i) ω} ∩ {ω | u < |W (g i) ω|}) (T (k, i) ∩ {ω | 0 < -1 * W (f k i) ω} ∩ {ω | u < |W (g i) ω|}) :=
        disjoint_left.2 fun ω h h' => by
          have h1 : 0 < 1 * W (f k i) ω := h.1.2
          have h2 : 0 < -1 * W (f k i) ω := h'.1.2
          linarith
      have hm2 : MeasurableSet (T (k, i) ∩ {ω | 0 < -1 * W (f k i) ω} ∩ {ω | u < |W (g i) ω|}) :=
        ((hTm _).inter (measurableSet_lt (measurable_const (a := (0 : ℝ))) ((hW.measurable _).const_mul _))).inter (measurableSet_lt (measurable_const (a := u)) (habs _))
      calc P (T (k, i)) ≤ P (T (k, i) ∩ {ω | 0 < 1 * W (f k i) ω}) + P (T (k, i) ∩ {ω | 0 < -1 * W (f k i) ω}) := (congrArg P hsplit).trans_le (measure_union_le _ _)
        _ ≤ _ := add_le_add (hsgn 1 (Or.inl rfl)) (hsgn (-1) (Or.inr rfl))
        _ = 2 * P (T (k, i) ∩ {ω | u < |W (g i) ω|}) := by
            rw [← mul_add, ← measure_union hdis hm2, ← union_inter_distrib_right, ← hsplit]
    · have : T (k, i) ∩ {ω | u < |W (g i) ω|} = T (k, i) := inter_eq_left.2 fun ω _ => (not_le.1 hu).trans_le (abs_nonneg _)
      rw [this, two_mul]; exact le_self_add
  calc P {ω | ∃ k ∈ S, ∃ i, u < |W (f k i) ω|} ≤ P (⋃ p, T p) := measure_mono hcov
    _ ≤ ∑' p, P (T p) := measure_iUnion_le _
    _ ≤ ∑' p : S × ℕ, 2 * P (T p ∩ {ω | u < |W (g p.2) ω|}) := ENNReal.tsum_le_tsum hhalf
    _ = 2 * P (⋃ p : S × ℕ, T p ∩ {ω | u < |W (g p.2) ω|}) := by
        rw [ENNReal.tsum_mul_left, measure_iUnion (fun p p' h => (hdisj h).mono inter_subset_left inter_subset_left)
          fun p => (hTm p).inter (measurableSet_lt (measurable_const (a := u)) (habs _))]
    _ ≤ _ := mul_le_mul_right (measure_mono (iUnion_subset fun p ω (h : ω ∈ T p ∩ {ω | u < |W (g p.2) ω|}) => (⟨p.2, h.2⟩ : ∃ i, u < |W (g i) ω|))) 2

end SubcriticalLimit.Mx
