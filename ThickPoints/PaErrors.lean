import ThickPoints.SkelRT4

/-!
# Step P1: errors `o(n)` and displacements

`small_iff`: `e` is small if and only if for every `ε > 0` there is `C` with `|e n| ≤ ε n + C` for all `n`. Everything about errors follows from it.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology Set
open ThickPoints.RT4 (disp)

namespace ThickPoints.Pa

/-! ### Small errors -/

theorem small_iff {e : ℕ → ℝ} : RT4.Small e ↔ ∀ ε > 0, ∃ C, 0 ≤ C ∧ ∀ n : ℕ, |e n| ≤ ε * n + C := by
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 h) ε hε
    refine ⟨∑ m ∈ Finset.range (N + 1), |e m|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun n => ?_⟩
    have hS : 0 ≤ ∑ m ∈ Finset.range (N + 1), |e m| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    rcases Nat.lt_or_ge n (N + 1) with hn | hn
    · have := Finset.single_le_sum (f := fun m => |e m|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 hn)
      have h2 : 0 ≤ ε * n := by positivity
      linarith
    · have h1 := hN n (by omega)
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hn0, div_lt_iff₀ hn0] at h1
      linarith
  · intro h
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨C, hC, hb⟩ := h (ε / 2) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * C / ε)
    refine ⟨N + 1, fun n hn => ?_⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast (by omega : N ≤ n)
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hn0, div_lt_iff₀ hn0]
    have h1 : 2 * C < n * ε := (div_lt_iff₀ hε).1 (hN.trans_le hNn)
    linarith [hb n]

theorem small_of_abs_le {e f : ℕ → ℝ} (hf : RT4.Small f) (h : ∀ n, |e n| ≤ f n) : RT4.Small e :=
  small_iff.2 fun ε hε => by
    obtain ⟨C, hC, hb⟩ := small_iff.1 hf ε hε
    exact ⟨C, hC, fun n => (h n).trans ((le_abs_self _).trans (hb n))⟩

theorem small_const (c : ℝ) : RT4.Small fun _ => c :=
  small_iff.2 fun ε hε => ⟨|c|, abs_nonneg c, fun n => le_add_of_nonneg_left (by positivity)⟩

theorem small_add {e f : ℕ → ℝ} (he : RT4.Small e) (hf : RT4.Small f) : RT4.Small fun n => e n + f n := by
  have := Tendsto.add he hf
  simpa [RT4.Small, add_div] using this

theorem small_const_mul {e : ℕ → ℝ} (c : ℝ) (he : RT4.Small e) : RT4.Small fun n => c * e n := by
  have := Tendsto.const_mul c he
  simpa [RT4.Small, mul_div_assoc] using this

theorem small_abs {e : ℕ → ℝ} (he : RT4.Small e) : RT4.Small fun n => |e n| :=
  small_iff.2 fun ε hε => by simpa only [abs_abs] using small_iff.1 he ε hε

/-- If `e` is small, then so is `n ↦ e (c n)`. -/
theorem small_comp_mul {e : ℕ → ℝ} (he : RT4.Small e) (c : ℕ) : RT4.Small fun n => e (c * n) :=
  small_iff.2 fun ε hε => by
    obtain ⟨C, hC, hb⟩ := small_iff.1 he (ε / (c + 1)) (by positivity)
    refine ⟨C, hC, fun n => (hb _).trans ?_⟩
    have : ε / (c + 1) * ((c * n : ℕ) : ℝ) ≤ ε * n := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      push_cast
      nlinarith [show 0 ≤ ε * (n : ℝ) by positivity]
    linarith

/-- **(a)** with the bound for `|e n|`. -/
theorem exists_monotone_majorant {e : ℕ → ℝ} (he : RT4.Small e) : ∃ e', RT4.Small e' ∧ Monotone e' ∧ ∀ n, 0 ≤ e' n ∧ |e n| ≤ e' n := by
  have hle : ∀ n, |e n| ≤ partialSups (fun m => |e m|) n := le_partialSups fun m => |e m|
  have h0 : ∀ n, 0 ≤ partialSups (fun m => |e m|) n := fun n => (abs_nonneg _).trans (hle n)
  refine ⟨partialSups fun m => |e m|, small_iff.2 fun ε hε => ?_, (partialSups _).monotone, fun n => ⟨h0 n, hle n⟩⟩
  obtain ⟨C, hC, hb⟩ := small_iff.1 he ε hε
  refine ⟨C, hC, fun n => ?_⟩
  rw [abs_of_nonneg (h0 n)]
  refine partialSups_le _ _ _ fun m hm => (hb m).trans ?_
  have : (m : ℝ) ≤ n := by exact_mod_cast hm
  nlinarith

theorem small_log : RT4.Small fun n => (Nat.log 2 n : ℝ) := by
  have h : Tendsto (fun n : ℕ => (Real.log 2)⁻¹ * (Real.log n / n)) atTop (𝓝 ((Real.log 2)⁻¹ * 0)) :=
    ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop).const_mul _
  rw [mul_zero] at h
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) h
  have h1 := Real.natLog_le_logb n 2
  rw [Real.logb] at h1
  calc (Nat.log 2 n : ℝ) / n ≤ (Real.log n / Real.log 2) / n := by gcongr; exact_mod_cast h1
    _ = _ := by ring

/-- **(b)**, with a monotone `e' ≥ 0` and `|e|` in the sum. -/
theorem exists_doubling_majorant {e : ℕ → ℝ} (he : RT4.Small e) : ∃ e', RT4.Small e' ∧ (∀ n, 0 ≤ e' n) ∧
    ∀ n i j : ℕ, 1 ≤ n → 2 ^ i * n ≤ j → ∑ h ∈ Finset.range (i + 1), |e (2 ^ h * n)| ≤ e' j := by
  obtain ⟨f, hf, hm, hfe⟩ := exists_monotone_majorant he
  refine ⟨fun j => ∑ h ∈ Finset.range (Nat.log 2 j + 1), f (j / 2 ^ h), small_iff.2 fun ε hε => ?_,
    fun n => Finset.sum_nonneg fun _ _ => (hfe _).1, fun n i j hn hij => ?_⟩
  · obtain ⟨C, hC, hb⟩ := small_iff.1 hf (ε / 4) (by positivity)
    obtain ⟨D, hD, hl⟩ := small_iff.1 small_log (ε / (4 * (C + 1))) (by positivity)
    refine ⟨C * (D + 1), by positivity, fun j => ?_⟩
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => (hfe _).1)]
    have hterm : ∀ h : ℕ, f (j / 2 ^ h) ≤ ε / 4 * j * (1 / 2) ^ h + C := fun h => by
      refine ((le_abs_self _).trans (hb _)).trans ?_
      have : ((j / 2 ^ h : ℕ) : ℝ) ≤ j / 2 ^ h := by exact_mod_cast Nat.cast_div_le (α := ℝ) (m := j) (n := 2 ^ h)
      have h2 : ε / 4 * ((j / 2 ^ h : ℕ) : ℝ) ≤ ε / 4 * (j / 2 ^ h) := by gcongr
      have h3 : ε / 4 * ((j : ℝ) / 2 ^ h) = ε / 4 * j * (1 / 2) ^ h := by rw [one_div, inv_pow]; ring
      linarith
    have hgeo : ∑ h ∈ Finset.range (Nat.log 2 j + 1), ((1 : ℝ) / 2) ^ h ≤ 2 := sum_geometric_two_le _
    have hlog : (Nat.log 2 j : ℝ) ≤ ε / (4 * (C + 1)) * j + D := (le_abs_self _).trans (hl j)
    have hCl : C * (ε / (4 * (C + 1)) * j) ≤ ε / 4 * j := by
      have : C * (ε / (4 * (C + 1)) * j) = (C / (C + 1)) * (ε / 4 * j) := by field_simp
      rw [this]
      exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    calc ∑ h ∈ Finset.range (Nat.log 2 j + 1), f (j / 2 ^ h)
        ≤ ∑ h ∈ Finset.range (Nat.log 2 j + 1), (ε / 4 * j * (1 / 2) ^ h + C) := Finset.sum_le_sum fun h _ => hterm h
      _ = ε / 4 * j * ∑ h ∈ Finset.range (Nat.log 2 j + 1), ((1 : ℝ) / 2) ^ h + (Nat.log 2 j + 1) * C := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]; simp
      _ ≤ ε / 4 * j * 2 + (Nat.log 2 j + 1) * C := by gcongr
      _ ≤ ε * j + C * (D + 1) := by nlinarith [mul_le_mul_of_nonneg_left hlog hC, show 0 ≤ ε * (j : ℝ) by positivity]
  · have hj : j ≠ 0 := by rintro rfl; have := Nat.mul_pos (pow_pos two_pos i) hn; omega
    have hil : i ≤ Nat.log 2 j := (Nat.le_log_iff_pow_le one_lt_two hj).2 ((Nat.le_mul_of_pos_right _ hn).trans hij)
    rw [← Finset.sum_range_reflect]
    calc _ ≤ ∑ h ∈ Finset.range (i + 1), f (j / 2 ^ h) := by
          refine Finset.sum_le_sum fun h hh => (hfe _).2.trans (hm ?_)
          have hh' : h ≤ i := by have := Finset.mem_range.1 hh; omega
          rw [Nat.le_div_iff_mul_le (by positivity)]
          have : 2 ^ (i + 1 - 1 - h) * n * 2 ^ h = 2 ^ i * n := by
            rw [mul_right_comm, ← pow_add]; congr 2; omega
          omega
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => (hfe _).1

/-! ### Displacements -/

theorem disp_eq (K : ℝ) (q n : ℕ) : disp K q n = K * disp 1 q n := by simp only [disp]; ring

theorem disp_nonneg {K : ℝ} (hK : 0 ≤ K) (q n : ℕ) : 0 ≤ disp K q n := by unfold disp; positivity

theorem disp_pos {K : ℝ} (hK : 0 < K) (q n : ℕ) : 0 < disp K q n := by unfold disp; positivity

theorem disp_mono {K K' : ℝ} (hK : 0 ≤ K') (h : K ≤ K') {q q' : ℕ} (hq : q ≤ q') (n : ℕ) : disp K q n ≤ disp K' q' n := by
  unfold disp
  have : (1 : ℝ) ≤ (n : ℝ) + 2 := by have : (0 : ℝ) ≤ n := n.cast_nonneg
                                     linarith
  gcongr

/-- **(e)** -/
theorem tendsto_disp (K : ℝ) (q : ℕ) : Tendsto (disp K q) atTop (𝓝 0) := by
  have h := ((tendsto_pow_const_div_const_pow_of_one_lt q (one_lt_two : (1 : ℝ) < 2)).comp (tendsto_add_atTop_nat 2)).const_mul (K * 4)
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  simp only [Function.comp, disp, inv_pow]
  push_cast
  field_simp
  ring

/-- `disp` at the double level is at most one half, from some level on. -/
theorem disp_two_mul_le (q : ℕ) : ∀ n ≥ q + 1, disp 1 q (2 * n) ≤ disp 1 q n / 2 := by
  intro n hn
  have h1 : (((2 * n : ℕ) : ℝ) + 2) ^ q ≤ 2 ^ q * ((n : ℝ) + 2) ^ q := by
    rw [← mul_pow]; push_cast; gcongr; linarith
  have h2 : (2 : ℝ) ^ q * (2 : ℝ)⁻¹ ^ n ≤ 1 / 2 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have : (2 : ℝ) ^ q * (2 : ℝ)⁻¹ ^ (q + 1 + m) = 1 / 2 * (2 : ℝ)⁻¹ ^ m := by
      rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc, ← mul_pow]; norm_num
    rw [this]
    have : (2 : ℝ)⁻¹ ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  unfold disp
  rw [one_mul, one_mul, two_mul n, pow_add]
  rw [two_mul] at h1
  calc _ ≤ 2 ^ q * ((n : ℝ) + 2) ^ q * ((2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ n) := by gcongr
    _ = (2 ^ q * (2 : ℝ)⁻¹ ^ n) * (((n : ℝ) + 2) ^ q * (2 : ℝ)⁻¹ ^ n) := by ring
    _ ≤ 1 / 2 * (((n : ℝ) + 2) ^ q * (2 : ℝ)⁻¹ ^ n) := by gcongr
    _ = _ := by ring

/-- `disp 1 q (2^h n) ≤ 2^{-h} disp 1 q n`. -/
theorem disp_two_pow_mul_le (q : ℕ) {n : ℕ} (hn : q + 1 ≤ n) (h : ℕ) : disp 1 q (2 ^ h * n) ≤ (1 / 2) ^ h * disp 1 q n := by
  induction h with
  | zero => simp
  | succ h ih =>
    have := disp_two_mul_le q (2 ^ h * n) (hn.trans (Nat.le_mul_of_pos_left _ (by positivity)))
    rw [pow_succ', mul_assoc]
    calc _ ≤ _ := this
      _ ≤ (1 / 2) ^ h * disp 1 q n / 2 := by gcongr
      _ = _ := by ring

/-- **(c)** for every `K ≥ 0`, with the explicit `n₁ = q + 1`. -/
theorem sum_disp_le {K : ℝ} (hK : 0 ≤ K) (q : ℕ) {n : ℕ} (hn : q + 1 ≤ n) (i : ℕ) :
    ∑ h ∈ Finset.range i, disp K q (2 ^ h * n) ≤ 2 * disp K q n := by
  have h0 := disp_nonneg zero_le_one q n
  calc ∑ h ∈ Finset.range i, disp K q (2 ^ h * n) = K * ∑ h ∈ Finset.range i, disp 1 q (2 ^ h * n) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => disp_eq ..
    _ ≤ K * ∑ h ∈ Finset.range i, (1 / 2) ^ h * disp 1 q n := by gcongr; exact disp_two_pow_mul_le q hn _
    _ = K * ((∑ h ∈ Finset.range i, ((1 : ℝ) / 2) ^ h) * disp 1 q n) := by rw [Finset.sum_mul]
    _ ≤ K * (2 * disp 1 q n) := by gcongr; exact sum_geometric_two_le i
    _ = _ := by rw [disp_eq K]; ring

/-- **(d)** for all `K ≥ 0` with one constant. -/
theorem exists_disp_le (q : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ K : ℝ, 0 ≤ K → ∀ j k : ℕ, j ≤ k → disp K q k ≤ C * disp K q j := by
  obtain ⟨B, hB⟩ := (tendsto_disp 1 q).bddAbove_range
  refine ⟨max 1 B, le_max_left _ _, fun K hK j k hjk => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk
  have hBm : disp 1 q m ≤ max 1 B := (hB ⟨m, rfl⟩).trans (le_max_right _ _)
  have h1 : (((j + m : ℕ) : ℝ) + 2) ^ q ≤ ((m : ℝ) + 2) ^ q * ((j : ℝ) + 2) ^ q := by
    rw [← mul_pow]; push_cast; gcongr
    nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j), (m.cast_nonneg : (0 : ℝ) ≤ m), mul_nonneg (j.cast_nonneg : (0 : ℝ) ≤ j) (m.cast_nonneg : (0 : ℝ) ≤ m)]
  calc disp K q (j + m) ≤ K * (((m : ℝ) + 2) ^ q * ((j : ℝ) + 2) ^ q) * (2 : ℝ)⁻¹ ^ (j + m) := by unfold disp; gcongr
    _ = disp 1 q m * disp K q j := by unfold disp; rw [pow_add]; ring
    _ ≤ _ := by gcongr; exact disp_nonneg hK q j

/-- **Step P1.** -/
theorem main_P1 : RT4.StP1 := by
  refine ⟨fun e he => ?_, fun e he => ?_, fun q => ⟨q + 1, fun n hn i => sum_disp_le zero_le_one q hn i⟩, fun q => ?_, tendsto_disp⟩
  · obtain ⟨e', h1, h2, h3⟩ := exists_monotone_majorant he
    exact ⟨e', h1, h2, fun n => ⟨(h3 n).1, (le_abs_self _).trans (h3 n).2⟩⟩
  · obtain ⟨e', h1, -, h3⟩ := exists_doubling_majorant he
    exact ⟨e', h1, fun n i j hn hij => (Finset.sum_le_sum fun _ _ => le_abs_self _).trans (h3 n i j hn hij)⟩
  · obtain ⟨C, hC, h⟩ := exists_disp_le q
    exact ⟨C, hC, h 1 zero_le_one⟩

end ThickPoints.Pa
