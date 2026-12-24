import Mathlib

/-!
# The deterministic end of Corollary 4.3

If a sequence of deficits `V` is above `a log k` and is below `B log N` at no more than `(log N) ^ 4` of the times in `[N, 2 N]`,
for all dyadic `N` from some scale on, then `∑_{n ≥ m} exp (-η V n) ≤ C m ^ (-θ)`.
-/

open Real Finset

namespace SubcriticalLimit.Br

/-- `t ^ 4 exp (-c t)` is bounded on `t ≥ 0`. -/
theorem exists_pow_four_bound {c : ℝ} (hc : 0 < c) : ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 0 ≤ t → t ^ 4 * exp (-(c * t)) ≤ K := by
  refine ⟨24 / c ^ 4, by positivity, fun t ht => ?_⟩
  have h := Real.pow_div_factorial_le_exp (c * t) (by positivity) 4
  have h4 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [h4, mul_pow] at h
  rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) (by positivity)]
  linarith [(div_le_iff₀ (by norm_num : (0 : ℝ) < 24)).1 h]

/-- One dyadic block. -/
theorem block_le {η a B θ : ℝ} (hη : 0 < η) (hθ : 0 < θ) (ha : θ < η * a) (hB : 1 + θ < η * B) :
    ∃ K : ℝ, 0 < K ∧ ∀ (V : ℕ → ℝ) (j : ℕ), (∀ k : ℕ, k ∈ Icc (2 ^ j) (2 * 2 ^ j) → a * log k ≤ V k) →
      (#{k ∈ Icc (2 ^ j) (2 * 2 ^ j) | V k ≤ B * log ((2 : ℝ) ^ j)} : ℝ) ≤ log ((2 : ℝ) ^ j) ^ 4 →
      ∑ k ∈ Ico (2 ^ j) (2 ^ (j + 1)), exp (-(η * V k)) ≤ K * exp (-(θ * log 2)) ^ j := by
  obtain ⟨K, hK, hKb⟩ := exists_pow_four_bound (sub_pos.2 ha)
  refine ⟨K + 1, by positivity, fun V j hlow hcount => ?_⟩
  have ha0 : 0 < a := by by_contra h; nlinarith
  set l : ℝ := log ((2 : ℝ) ^ j) with hl
  have hlj : l = j * log 2 := by rw [hl, Real.log_pow]
  have hl0 : 0 ≤ l := by rw [hlj]; have := Real.log_pos one_lt_two; positivity
  have hexp : exp l = 2 ^ j := by rw [hl, exp_log (by positivity)]
  have hq : exp (-(θ * log 2)) ^ j = exp (-(θ * l)) := by rw [← Real.exp_nat_mul, hlj]; congr 1; ring
  have hsub : Ico (2 ^ j) (2 ^ (j + 1)) ⊆ Icc (2 ^ j) (2 * 2 ^ j) := fun k hk => by
    rw [mem_Ico, pow_succ] at hk; rw [mem_Icc]; omega
  rw [hq, ← sum_filter_add_sum_filter_not _ (fun k => V k ≤ B * l)]
  have h1 : ∑ k ∈ Ico (2 ^ j) (2 ^ (j + 1)) with V k ≤ B * l, exp (-(η * V k)) ≤ K * exp (-(θ * l)) := by
    calc _ ≤ ∑ k ∈ Ico (2 ^ j) (2 ^ (j + 1)) with V k ≤ B * l, exp (-(η * (a * l))) := by
          refine sum_le_sum fun k hk => exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hη.le))
          have hk' := hsub (mem_filter.1 hk).1
          refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) ha0.le) (hlow k hk')
          exact_mod_cast (mem_Icc.1 hk').1
      _ = (#{k ∈ Ico (2 ^ j) (2 ^ (j + 1)) | V k ≤ B * l} : ℝ) * exp (-(η * (a * l))) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ l ^ 4 * exp (-(η * (a * l))) := by
          refine mul_le_mul_of_nonneg_right (le_trans ?_ hcount) (exp_pos _).le
          exact_mod_cast card_le_card (filter_subset_filter _ hsub)
      _ = (l ^ 4 * exp (-((η * a - θ) * l))) * exp (-(θ * l)) := by rw [mul_assoc, ← exp_add]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hKb l hl0) (exp_pos _).le
  have h2 : ∑ k ∈ Ico (2 ^ j) (2 ^ (j + 1)) with ¬ V k ≤ B * l, exp (-(η * V k)) ≤ 1 * exp (-(θ * l)) := by
    calc _ ≤ ∑ k ∈ Ico (2 ^ j) (2 ^ (j + 1)) with ¬ V k ≤ B * l, exp (-(η * (B * l))) :=
          sum_le_sum fun k hk => exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (not_le.1 (mem_filter.1 hk).2).le hη.le))
      _ = (#{k ∈ Ico (2 ^ j) (2 ^ (j + 1)) | ¬ V k ≤ B * l} : ℝ) * exp (-(η * (B * l))) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ exp l * exp (-(η * (B * l))) := by
          refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
          rw [hexp]
          have := card_filter_le (Ico (2 ^ j) (2 ^ (j + 1))) (fun k => ¬ V k ≤ B * l)
          rw [Nat.card_Ico, pow_succ] at this
          have h' : #{k ∈ Ico (2 ^ j) (2 ^ (j + 1)) | ¬ V k ≤ B * l} ≤ 2 ^ j := by rw [pow_succ]; omega
          exact_mod_cast h'
      _ ≤ 1 * exp (-(θ * l)) := by rw [← exp_add, one_mul]; exact exp_le_exp.2 (by nlinarith)
  linarith

/-- **The deterministic end of Corollary 4.3.** The constants `C` and `m₀` depend only on `η, a, B, θ` and on the scale `M` from which
the two hypotheses hold, not on the sequence `V`. The count is asked for only at the dyadic scales `N = 2 ^ j`. -/
theorem tail_sum_le {η a B θ : ℝ} (hη : 0 < η) (hθ : 0 < θ) (ha : θ < η * a) (hB : 1 + θ < η * B) (M : ℕ) :
    ∃ (C : ℝ) (m₀ : ℕ), 0 < C ∧ ∀ V : ℕ → ℝ, (∀ k, M ≤ k → a * log k ≤ V k) →
      (∀ j : ℕ, M ≤ 2 ^ j → (#{k ∈ Icc (2 ^ j) (2 * 2 ^ j) | V k ≤ B * log ((2 : ℝ) ^ j)} : ℝ) ≤ log ((2 : ℝ) ^ j) ^ 4) →
      ∀ m : ℕ, m₀ ≤ m → Summable (fun n => exp (-(η * V (m + n)))) ∧
        ∑' n, exp (-(η * V (m + n))) ≤ C * (m : ℝ) ^ (-θ) := by
  obtain ⟨K, hK, hb⟩ := block_le hη hθ ha hB
  set q : ℝ := exp (-(θ * log 2)) with hq
  have hlog2 := Real.log_pos one_lt_two
  have hq0 : 0 < q := exp_pos _
  have hq1 : q < 1 := by rw [hq, exp_lt_one_iff]; nlinarith
  refine ⟨K / (1 - q) * 2 ^ θ, 2 * M + 1, by have := sub_pos.2 hq1; positivity, fun V hlow hcount m hm => ?_⟩
  set i := Nat.log 2 m with hi
  have hm0 : m ≠ 0 := by omega
  have hi1 : 2 ^ i ≤ m := Nat.pow_log_le_self 2 hm0
  have hi2 : m < 2 ^ (i + 1) := Nat.lt_pow_succ_log_self one_lt_two m
  have hMi : M ≤ 2 ^ i := by rw [pow_succ] at hi2; omega
  have hblocks : ∀ r : ℕ, ∑ k ∈ Ico (2 ^ i) (2 ^ (i + r)), exp (-(η * V k)) ≤ ∑ t ∈ range r, K * q ^ (i + t) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sum_range_succ, ← sum_Ico_consecutive _ (Nat.pow_le_pow_right two_pos (Nat.le_add_right i r))
        (Nat.pow_le_pow_right two_pos (by omega : i + r ≤ i + (r + 1)))]
      have hM' : M ≤ 2 ^ (i + r) := hMi.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_right i r))
      exact add_le_add ih (hb V (i + r) (fun k hk => hlow k (hM'.trans (mem_Icc.1 hk).1)) (hcount _ hM'))
  have hgeo : ∀ r : ℕ, ∑ t ∈ range r, K * q ^ (i + t) ≤ K / (1 - q) * 2 ^ θ * (m : ℝ) ^ (-θ) := by
    intro r
    have h1 : ∑ t ∈ range r, q ^ t ≤ (1 - q)⁻¹ := by
      rw [← tsum_geometric_of_lt_one hq0.le hq1]
      exact (summable_geometric_of_lt_one hq0.le hq1).sum_le_tsum _ fun t _ => by positivity
    have h2 : q ^ i ≤ 2 ^ θ * (m : ℝ) ^ (-θ) := by
      have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
      have hlt : (m : ℝ) ≤ 2 * 2 ^ i := by rw [pow_succ] at hi2; exact_mod_cast (by omega : m ≤ 2 * 2 ^ i)
      have hqi : q ^ i = ((2 : ℝ) ^ i) ^ (-θ) := by
        rw [Real.rpow_def_of_pos (by positivity), Real.log_pow, hq, ← Real.exp_nat_mul]; congr 1; ring
      rw [hqi, Real.rpow_neg (by positivity), Real.rpow_neg hmpos.le, ← div_eq_mul_inv, inv_eq_one_div,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← Real.mul_rpow (by norm_num) (by positivity)]
      exact Real.rpow_le_rpow hmpos.le hlt hθ.le
    calc ∑ t ∈ range r, K * q ^ (i + t) = K * q ^ i * ∑ t ∈ range r, q ^ t := by
          rw [mul_sum]; exact sum_congr rfl fun t _ => by rw [pow_add]; ring
      _ ≤ K * (2 ^ θ * (m : ℝ) ^ (-θ)) * (1 - q)⁻¹ :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 hK.le) h1 (sum_nonneg fun t _ => by positivity) (by positivity)
      _ = _ := by rw [div_eq_mul_inv]; ring
  have hfin : ∀ n : ℕ, ∑ k ∈ range n, exp (-(η * V (m + k))) ≤ K / (1 - q) * 2 ^ θ * (m : ℝ) ^ (-θ) := by
    intro n
    refine le_trans ?_ ((hblocks (m + n)).trans (hgeo _))
    have hr : ∑ k ∈ range n, exp (-(η * V (m + k))) = ∑ k ∈ Ico m (m + n), exp (-(η * V k)) := by
      rw [sum_Ico_eq_sum_range]; simp
    rw [hr]
    refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun _ _ _ => (exp_pos _).le
    rw [mem_Ico] at hk ⊢
    refine ⟨hi1.trans hk.1, hk.2.trans (lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right two_pos (by omega)))⟩
  exact ⟨summable_of_sum_range_le (fun _ => (exp_pos _).le) hfin, Real.tsum_le_of_sum_range_le (fun _ => (exp_pos _).le) hfin⟩

end SubcriticalLimit.Br
