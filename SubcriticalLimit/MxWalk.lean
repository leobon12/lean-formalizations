import SubcriticalLimit.MxWn

/-! # For Lemma 2.2: a Gaussian walk stays below a level (first passage and symmetry)

The walk is `k ↦ W(s_k)`, `W` a white noise, `⟪s_j, s_k⟫ = min j k` for `j, k ≤ m`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge NonposCharge.Proofs
open scoped ENNReal NNReal RealInnerProductSpace

namespace SubcriticalLimit.Mx

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}

/-- `(s_k)_{k ≤ m}` has the covariance of a standard walk -/
def IsWalk (s : ℕ → WhiteNoiseIndex d) (m : ℕ) : Prop := ∀ j ≤ m, ∀ k ≤ m, ⟪s j, s k⟫ = ((min j k : ℕ) : ℝ)

theorem real_le_of_ae {A B : Set Ω} [IsFiniteMeasure P] (h : ∀ᵐ ω ∂P, ω ∈ A → ω ∈ B) : P.real A ≤ P.real B :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

theorem noise_half (hW : IsWhiteNoise P W) (f : WhiteNoiseIndex d) (a : ℝ) : P.real {ω | a < W f ω} = P.real {ω | W f ω < -a} := by
  have h1 := hW.hasLaw_single f
  have h2 := hW.hasLaw_single (-f)
  rw [norm_neg] at h2
  have h3 : P {ω | a < W f ω} = P {ω | a < W (-f) ω} := by
    change P (W f ⁻¹' Ioi a) = P (W (-f) ⁻¹' Ioi a)
    rw [← Measure.map_apply (hW.measurable f) measurableSet_Ioi, ← Measure.map_apply (hW.measurable _) measurableSet_Ioi, h1.map_eq, h2.map_eq]
  rw [measureReal_def, h3, measureReal_def]
  congr 1
  refine measure_congr ?_
  filter_upwards [hW.smul_ae (-1) f] with ω hω
  rw [neg_one_smul] at hω
  refine propext ?_
  rw [hω]; constructor <;> intro h <;> linarith

theorem noise_pos_le (hW : IsWhiteNoise P W) (f : WhiteNoiseIndex d) : P.real {ω | 0 < W f ω} ≤ 1 / 2 := by
  have := hW.isProbabilityMeasure
  have h1 := noise_half hW f 0
  rw [neg_zero] at h1
  have h2 : P.real ({ω | 0 < W f ω} ∪ {ω | W f ω < 0}) ≤ 1 := measureReal_le_one
  have h3 : Disjoint {ω | 0 < W f ω} {ω | W f ω < 0} := disjoint_left.2 fun ω (h : 0 < W f ω) (h' : W f ω < 0) => lt_asymm h h'
  rw [measureReal_union h3 (measurableSet_lt (hW.measurable f) measurable_const), ← h1] at h2
  linarith

theorem noise_gt_eq (hW : IsWhiteNoise P W) (f : WhiteNoiseIndex d) {a : ℝ} (ha : 0 ≤ a) :
    2 * P.real {ω | a < W f ω} = 1 - P.real {ω | |W f ω| ≤ a} := by
  have := hW.isProbabilityMeasure
  have hm : MeasurableSet {ω | |W f ω| ≤ a} := measurableSet_le (hW.measurable f).abs measurable_const
  rw [← probReal_compl_eq_one_sub hm, show {ω | |W f ω| ≤ a}ᶜ = {ω | a < W f ω} ∪ {ω | W f ω < -a} by
    ext ω
    change ¬ |W f ω| ≤ a ↔ a < W f ω ∨ W f ω < -a
    rw [not_le, lt_abs]; constructor <;> rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by linarith)
    · exact Or.inl h
    · exact Or.inr (by linarith)]
  have h3 : Disjoint {ω | a < W f ω} {ω | W f ω < -a} := disjoint_left.2 fun ω (h : a < W f ω) (h' : W f ω < -a) => by linarith
  rw [measureReal_union h3 (measurableSet_lt (hW.measurable f) measurable_const), ← noise_half hW f a]
  ring

theorem noise_abs_le (hW : IsWhiteNoise P W) (f : WhiteNoiseIndex d) {v a : ℝ} (hv : 0 < v) (hf : ‖f‖ ^ 2 = v) (ha : 0 ≤ a) :
    P.real {ω | |W f ω| ≤ a} ≤ 2 * a / √v := by
  have h1 := hW.hasLaw_single f
  rw [hf] at h1
  have h2 : {ω | |W f ω| ≤ a} = W f ⁻¹' Icc (-a) a := by ext ω; exact abs_le (a := W f ω) (b := a)
  rw [measureReal_def, h2, ← Measure.map_apply (hW.measurable f) measurableSet_Icc, h1.map_eq]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((gauss_Icc_le' hv (by linarith)).trans_eq ?_)
  congr 2; ring

variable {s : ℕ → WhiteNoiseIndex d} {m : ℕ}

theorem IsWalk.norm_sq (hs : IsWalk s m) {k : ℕ} (hk : k ≤ m) : ‖s k‖ ^ 2 = k := by
  rw [← real_inner_self_eq_norm_sq, hs k hk k hk, min_self]

theorem IsWalk.norm_step (hs : IsWalk s m) {k : ℕ} (hk : k < m) : ‖s (k + 1) - s k‖ = 1 := by
  have : ‖s (k + 1) - s k‖ ^ 2 = 1 := by
    rw [norm_sub_sq_real, hs.norm_sq hk, hs.norm_sq hk.le, hs _ hk _ hk.le, min_eq_right (Nat.le_succ k)]
    push_cast; ring
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this

/-- **A walk stays below `L`**: `P[S_k ≤ L for all k ≤ m] ≤ 2(L+M)/√m + 4 m e^{-M²/2}`. -/
theorem walk_below (hW : IsWhiteNoise P W) (hs : IsWalk s m) (hm : 1 ≤ m) {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) :
    P.real {ω | ∀ k ≤ m, W (s k) ω ≤ L} ≤ 2 * (L + M) / √m + 4 * m * Real.exp (-M ^ 2 / 2) := by
  have := hW.isProbabilityMeasure
  set T : ℕ → Set Ω := fun k => {ω | (∀ j < k, W (s j) ω ≤ L) ∧ L < W (s k) ω} with hT
  have hTm : ∀ k, MeasurableSet (T k) := fun k =>
    ((MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ : j < k => measurableSet_le (hW.measurable (s j)) (measurable_const (a := L))).inter
      (measurableSet_lt (measurable_const (a := L)) (hW.measurable (s k)))).congr (by ext ω; simp [hT])
  have hEm : MeasurableSet {ω | ∀ k ≤ m, W (s k) ω ≤ L} :=
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ : j ≤ m => measurableSet_le (hW.measurable (s j)) (measurable_const (a := L))).congr (by ext ω; simp)
  have hdisj : Pairwise fun i j => Disjoint (T i) (T j) := by
    have h : ∀ i j, i < j → Disjoint (T i) (T j) := fun i j hij => disjoint_left.2 fun ω h1 h2 => (h2.1 i hij).not_gt h1.2
    intro i j hij
    rcases lt_or_gt_of_ne hij with h1 | h1
    · exact h i j h1
    · exact (h j i h1).symm
  -- the sum over the first passage
  have hsum : ∑ k ∈ Finset.range (m + 1), P.real (T k) ≤ 1 - P.real {ω | ∀ k ≤ m, W (s k) ω ≤ L} := by
    rw [← probReal_compl_eq_one_sub hEm, ← measureReal_biUnion_finset (fun i _ j _ h => hdisj h) fun k _ => hTm k]
    refine measureReal_mono (iUnion₂_subset fun k hk ω hω h => ?_)
    exact (h k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))).not_gt hω.2
  -- reflection
  have hrefl : ∀ k ∈ Finset.range (m + 1), P.real (T k ∩ {ω | 0 < W (s m - s k) ω}) ≤ P.real (T k) * (1 / 2) := fun k hk => by
    have hk' : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hi := hW.indepFun_of_inner_eq_zero (fun j : {j // j ≤ k} => s j) (fun _ : Unit => s m - s k) fun j _ => by
      rw [inner_sub_right, hs j (j.2.trans hk') m le_rfl, hs j (j.2.trans hk') k hk', min_eq_left j.2, min_eq_left (j.2.trans hk'), sub_self]
    have hA : MeasurableSet {y : {j // j ≤ k} → ℝ | (∀ j : {j // j ≤ k}, (j : ℕ) < k → y j ≤ L) ∧ L < y ⟨k, le_rfl⟩} := by
      refine MeasurableSet.inter ?_ (measurableSet_lt measurable_const (measurable_pi_apply _))
      exact (MeasurableSet.iInter fun j : {j // j ≤ k} => MeasurableSet.iInter fun _ : (j : ℕ) < k => measurableSet_le (measurable_pi_apply j) (measurable_const (a := L))).congr (by ext ω; simp only [mem_iInter]; exact Iff.rfl)
    have hB : MeasurableSet {y : Unit → ℝ | 0 < y ()} := measurableSet_lt measurable_const (measurable_pi_apply _)
    have h := hi.measure_inter_preimage_eq_mul _ _ hA hB
    have e1 : (fun ω (j : {j // j ≤ k}) => W (s j) ω) ⁻¹' {y | (∀ j : {j // j ≤ k}, (j : ℕ) < k → y j ≤ L) ∧ L < y ⟨k, le_rfl⟩} = T k := by
      ext ω
      exact and_congr_left fun _ => ⟨fun h j hj => h ⟨j, hj.le⟩ hj, fun h j hj => h j hj⟩
    rw [e1] at h
    have h' : P.real (T k ∩ {ω | 0 < W (s m - s k) ω}) = P.real (T k) * P.real {ω | 0 < W (s m - s k) ω} := by
      rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul]; exact congrArg _ h
    rw [h']
    exact mul_le_mul_of_nonneg_left (noise_pos_le hW _) measureReal_nonneg
  -- large steps
  have hstep : ∀ k ∈ Finset.range m, P.real {ω | M < |W (s (k + 1) - s k) ω|} ≤ 2 * Real.exp (-M ^ 2 / 2) := fun k hk => by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    have := noise_tail hW one_pos (hs.norm_step (Finset.mem_range.1 hk)).le hM
    rwa [one_pow, mul_one] at this
  have hsub : ∀ᵐ ω ∂P, ω ∈ {ω | L + M < W (s m) ω} →
      ω ∈ (⋃ k ∈ Finset.range m, {ω | M < |W (s (k + 1) - s k) ω|}) ∪ ⋃ k ∈ Finset.range (m + 1), (T k ∩ {ω | 0 < W (s m - s k) ω}) := by
    have h0 : ∀ᵐ ω ∂P, W (s 0) ω = 0 := by
      have h := hW.ae_eq_zero_of_norm_eq_zero (fun _ : Unit => s 0) (fun _ => 1) (by
        have : ‖s 0‖ ^ 2 = 0 := by rw [hs.norm_sq (Nat.zero_le _), Nat.cast_zero]
        simpa using this)
      filter_upwards [h] with ω hω
      simpa using hω
    filter_upwards [h0, ae_all_iff.2 fun k => hW.sub_ae (s (k + 1)) (s k), ae_all_iff.2 fun k => hW.sub_ae (s m) (s k)] with ω h0 h1 h2 hω
    change L + M < W (s m) ω at hω
    by_contra hn
    simp only [mem_union, mem_iUnion, not_or, not_exists] at hn
    obtain ⟨hn1, hn2⟩ := hn
    classical
    have hex : ∃ k, L < W (s k) ω := ⟨m, by linarith⟩
    have hkm : Nat.find hex ≤ m := Nat.find_min' hex (by linarith)
    have hk1 := Nat.find_spec hex
    have hk2 : ∀ j < Nat.find hex, W (s j) ω ≤ L := fun j hj => not_lt.1 (Nat.find_min hex hj)
    set k := Nat.find hex
    refine hn2 k (Finset.mem_range.2 (Nat.lt_succ_iff.2 hkm)) ⟨⟨hk2, hk1⟩, ?_⟩
    change 0 < W (s m - s k) ω
    rw [h2 k]
    have hk0 : k ≠ 0 := fun h => by rw [h, h0] at hk1; linarith
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have h3 := hn1 j (Finset.mem_range.2 (by omega))
    have h4 : |W (s (j + 1) - s j) ω| ≤ M := not_lt.1 h3
    rw [h1 j] at h4
    have h5 := (abs_le.1 h4).2
    have h6 := hk2 j (by omega)
    have h7 : W (s k) ω = W (s (j + 1)) ω := by rw [hj]
    linarith
  have hmain := (real_le_of_ae hsub).trans (measureReal_union_le _ _)
  have h1 := (measureReal_biUnion_finset_le (μ := P) (Finset.range m) fun k => {ω | M < |W (s (k + 1) - s k) ω|}).trans (Finset.sum_le_sum hstep)
  have h2 := (measureReal_biUnion_finset_le (μ := P) (Finset.range (m + 1)) fun k => T k ∩ {ω | 0 < W (s m - s k) ω}).trans (Finset.sum_le_sum hrefl)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  rw [← Finset.sum_mul] at h2
  have h3 := noise_gt_eq hW (s m) (add_nonneg hL hM)
  have h4 := noise_abs_le hW (s m) (Nat.cast_pos.2 hm) (hs.norm_sq le_rfl) (add_nonneg hL hM)
  linarith

/-- the same with one parameter -/
theorem walk_below' (hW : IsWhiteNoise P W) (hs : IsWalk s m) (hm : 1 ≤ m) {L A : ℝ} (hL : 0 ≤ L) (hA : 2 ≤ A) (hAm : 2 * Real.log m ≤ A) :
    P.real {ω | ∀ k ≤ m, W (s k) ω ≤ L} ≤ (2 * L + 4 * A) / √m := by
  refine (walk_below hW hs hm hL (by linarith : 0 ≤ A)).trans ?_
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have hs0 : 0 < √(m : ℝ) := Real.sqrt_pos.2 hm0
  have h1 : Real.exp (-A ^ 2 / 2) ≤ 1 / (m : ℝ) ^ 2 := by
    rw [one_div, ← Real.exp_log (pow_pos hm0 2), ← Real.exp_neg, Real.log_pow]
    refine Real.exp_le_exp.2 ?_
    push_cast; nlinarith
  have h2 : 4 * m * Real.exp (-A ^ 2 / 2) ≤ 4 / √m := by
    calc 4 * m * Real.exp (-A ^ 2 / 2) ≤ 4 * m * (1 / (m : ℝ) ^ 2) := by gcongr
      _ = 4 / m := by field_simp
      _ ≤ 4 / √m := div_le_div_of_nonneg_left (by norm_num) hs0 (Real.sqrt_le_iff.2 ⟨hm0.le, by nlinarith⟩)
  calc _ ≤ 2 * (L + A) / √m + 4 / √m := by linarith
    _ = (2 * (L + A) + 4) / √m := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hs0.le

end SubcriticalLimit.Mx
