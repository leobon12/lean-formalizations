import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! # Finite logarithmic balance

SV-14.3, the numerical part of paper Lemma 13.3, text lines 2860–2877.
The sequences are the positive inner and outer exit times, ordered from the
outermost annulus to the innermost. No metric or probability assumptions enter
this numerical argument.
-/

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace PositiveQMetric.S14

/-- The deterministic logarithmic growth coefficient in SV-14.3. -/
def balanceSlope (a : ℝ) : ℝ := 2 * Real.log 2 / a

/-- The exact deterministic balance constant of SV-14.3. -/
def balanceTheta (κ a : ℝ) : ℝ :=
  Real.exp (-12 * (balanceSlope a + 1) / κ)

theorem balanceSlope_pos {a : ℝ} (ha : 0 < a) : 0 < balanceSlope a := by
  exact div_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num))) ha

theorem balanceTheta_mem_Ioo {κ a : ℝ} (hκ : 0 < κ) (ha : 0 < a) :
    0 < balanceTheta κ a ∧ balanceTheta κ a < 1 := by
  refine ⟨Real.exp_pos _, ?_⟩
  apply Real.exp_lt_one_iff.mpr
  exact div_neg_of_neg_of_pos (by have := balanceSlope_pos ha; linarith) hκ

/-- Nested positive exit intervals have a telescoping logarithmic budget. -/
theorem sum_log_exit_ratios_le {a b : ℕ → ℝ} (N : ℕ) (hN : 0 < N)
    (ha : ∀ i < N, 0 < a i) (hb : ∀ i < N, 0 < b i)
    (hnest : ∀ i, i + 1 < N → a (i + 1) ≤ b i) :
    ∑ i ∈ Finset.range N, Real.log (a i / b i) ≤
      Real.log (a 0) - Real.log (b (N - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  have aux : ∀ m, (∀ i ≤ m, 0 < a i) → (∀ i ≤ m, 0 < b i) →
      (∀ i < m, a (i + 1) ≤ b i) →
      ∑ i ∈ Finset.range (m + 1), Real.log (a i / b i) ≤
        Real.log (a 0) - Real.log (b m) := by
    intro m
    induction m with
    | zero =>
      intro ha hb _
      simp [Real.log_div (ne_of_gt (ha 0 (by omega))) (ne_of_gt (hb 0 (by omega)))]
    | succ m ih =>
      intro ha hb hnest
      have hprev := ih (fun i hi => ha i (by omega))
        (fun i hi => hb i (by omega)) (fun i hi => hnest i (by omega))
      have hstep := Real.log_le_log (ha (m + 1) (by omega)) (hnest m (by omega))
      rw [Finset.sum_range_succ,
        Real.log_div (ne_of_gt (ha (m + 1) (by omega)))
          (ne_of_gt (hb (m + 1) (by omega)))]
      linarith
  exact aux m (fun i hi => ha i (by omega)) (fun i hi => hb i (by omega))
    (fun i hi => hnest i (by omega))

/-- The explicit lower bound for the innermost exit gives the affine budget. -/
theorem log_exit_budget {a b : ℕ → ℝ} {α c C T : ℝ} {n N : ℕ}
    (_hα : 0 < α) (hc : 0 < c) (hC : 0 < C) (_hT : 0 < T) (hN : 0 < N)
    (ha : ∀ i < N, 0 < a i) (hb : ∀ i < N, 0 < b i)
    (hTbound : a 0 ≤ T) (hnest : ∀ i, i + 1 < N → a (i + 1) ≤ b i)
    (hlower : (c * (2 : ℝ) ^ (-2 * (n : ℝ)) / C) ^ (1 / α) ≤ b (N - 1)) :
    ∑ i ∈ Finset.range N, Real.log (a i / b i) ≤
      balanceSlope α * n + Real.log T + (Real.log C - Real.log c) / α := by
  have hbase : 0 < c * (2 : ℝ) ^ (-2 * (n : ℝ)) / C := by positivity
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hbase _) hlower
  rw [Real.log_rpow hbase, Real.log_div (by positivity) (ne_of_gt hC),
    Real.log_mul (ne_of_gt hc) (by positivity), Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
  have htop := Real.log_le_log (ha 0 hN) hTbound
  have hsum := sum_log_exit_ratios_le N hN ha hb hnest
  unfold balanceSlope
  calc
    _ ≤ Real.log T - (1 / α) *
        (Real.log c + (-2 * (n : ℝ)) * Real.log 2 - Real.log C) := by linarith
    _ = _ := by ring

/-- A failed balance costs more than the fixed logarithmic threshold. -/
theorem log_ratio_gt_of_failed_balance {κ α u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hfail : v < balanceTheta κ α * u) :
    12 * (balanceSlope α + 1) / κ < Real.log (u / v) := by
  have hlog := Real.log_lt_log hv hfail
  dsimp [balanceTheta] at hlog
  rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hu), Real.log_exp] at hlog
  rw [Real.log_div (ne_of_gt hu) (ne_of_gt hv)]
  have hneg : -12 * (balanceSlope α + 1) / κ =
      -(12 * (balanceSlope α + 1) / κ) := by ring
  rw [hneg] at hlog
  linarith

/-- Fewer than `κ n / 12` indices fail one metric's balance, with strict real
cardinality bounds, so no natural-number division or rounding is involved. -/
theorem card_failed_balance_lt {a b : ℕ → ℝ} {κ α : ℝ} {n N : ℕ}
    (hκ : 0 < κ) (hα : 0 < α) (hn : 0 < n)
    (ha : ∀ i < N, 0 < a i) (hb : ∀ i < N, 0 < b i)
    (hba : ∀ i < N, b i ≤ a i)
    (hbudget : ∑ i ∈ Finset.range N, Real.log (a i / b i) ≤
      (balanceSlope α + 1) * n) :
    (((Finset.range N).filter fun i => b i < balanceTheta κ α * a i).card : ℝ) <
      κ * n / 12 := by
  classical
  let s := (Finset.range N).filter fun i => b i < balanceTheta κ α * a i
  have hBn : 0 < balanceSlope α + 1 := by have := balanceSlope_pos hα; linarith
  have hkn : 0 < κ * (n : ℝ) / 12 := by positivity
  by_cases hs : s.Nonempty
  · have hcost : (s.card : ℝ) * (12 * (balanceSlope α + 1) / κ) <
        ∑ i ∈ s, Real.log (a i / b i) := by
      have h := Finset.sum_lt_sum_of_nonempty hs (fun i hi =>
        log_ratio_gt_of_failed_balance (ha i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1))
          (hb i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1))
          (Finset.mem_filter.mp hi).2)
      simpa only [Finset.sum_const, nsmul_eq_mul] using h
    have hsub : ∑ i ∈ s, Real.log (a i / b i) ≤
        ∑ i ∈ Finset.range N, Real.log (a i / b i) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro i hi _
      rw [Real.log_div (ne_of_gt (ha i (Finset.mem_range.mp hi)))
        (ne_of_gt (hb i (Finset.mem_range.mp hi)))]
      exact sub_nonneg.mpr (Real.log_le_log (hb i (Finset.mem_range.mp hi))
        (hba i (Finset.mem_range.mp hi)))
    have hprod := hcost.trans_le (hsub.trans hbudget)
    have hmul : (s.card : ℝ) * (12 * (balanceSlope α + 1)) <
        (balanceSlope α + 1) * n * κ := by
      rw [← mul_div_assoc] at hprod
      have := (div_lt_iff₀ hκ).mp hprod
      exact this
    change (s.card : ℝ) < κ * n / 12
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 12)).mpr
    nlinarith
  · have hs0 : s.card = 0 := Finset.not_nonempty_iff_eq_empty.mp hs ▸ rfl
    change (s.card : ℝ) < κ * n / 12
    simpa only [hs0, Nat.cast_zero] using hkn

/-- The two sets of failed indices cannot cover `N ≥ κ n` indices. -/
theorem exists_common_balanced_index_of_budgets
    {aD bD aE bE : ℕ → ℝ} {κ αD αE : ℝ} {n N : ℕ}
    (hκ : 0 < κ) (hαD : 0 < αD) (hαE : 0 < αE) (hn : 0 < n)
    (hN : κ * n ≤ N)
    (haD : ∀ i < N, 0 < aD i) (hbD : ∀ i < N, 0 < bD i)
    (hbaD : ∀ i < N, bD i ≤ aD i)
    (haE : ∀ i < N, 0 < aE i) (hbE : ∀ i < N, 0 < bE i)
    (hbaE : ∀ i < N, bE i ≤ aE i)
    (hbudgetD : ∑ i ∈ Finset.range N, Real.log (aD i / bD i) ≤
      (balanceSlope αD + 1) * n)
    (hbudgetE : ∑ i ∈ Finset.range N, Real.log (aE i / bE i) ≤
      (balanceSlope αE + 1) * n) :
    ∃ i : Fin N, balanceTheta κ αD * aD i ≤ bD i ∧
      balanceTheta κ αE * aE i ≤ bE i := by
  classical
  have hcountD := card_failed_balance_lt hκ hαD hn haD hbD hbaD hbudgetD
  have hcountE := card_failed_balance_lt hκ hαE hn haE hbE hbaE hbudgetE
  by_contra hex
  have hcover : Finset.range N ⊆
      ((Finset.range N).filter fun i => bD i < balanceTheta κ αD * aD i) ∪
      ((Finset.range N).filter fun i => bE i < balanceTheta κ αE * aE i) := by
    intro i hi
    by_cases hD : balanceTheta κ αD * aD i ≤ bD i
    · have hE : bE i < balanceTheta κ αE * aE i := by
        apply lt_of_not_ge
        intro hE
        exact hex ⟨⟨i, Finset.mem_range.mp hi⟩, hD, hE⟩
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, hE⟩)
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hi, lt_of_not_ge hD⟩)
  have hcards := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at hcards
  have hcardsR : (N : ℝ) ≤
      (((Finset.range N).filter fun i => bD i < balanceTheta κ αD * aD i).card : ℝ) +
      (((Finset.range N).filter fun i => bE i < balanceTheta κ αE * aE i).card : ℝ) := by
    exact_mod_cast hcards
  have hpos : 0 < κ * (n : ℝ) := mul_pos hκ (by exact_mod_cast hn)
  linarith

/-- SV-14.3 in full: fixed positive local constants determine a sufficiently
large block size, while the two balance constants depend only on `κ, αD, αE`.
All input inequalities are exactly the numerical exit-time hypotheses of the
blueprint; in particular no metric comparison is assumed. -/
theorem exists_common_balanced_index
    (κ αD αE cD cE CD CE TD TE : ℝ)
    (hκ : 0 < κ) (hαD : 0 < αD) (hαE : 0 < αE)
    (hcD : 0 < cD) (hcE : 0 < cE) (hCD : 0 < CD) (hCE : 0 < CE)
    (hTD : 0 < TD) (hTE : 0 < TE) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (N : ℕ) (aD bD aE bE : ℕ → ℝ),
      κ * n ≤ N →
      (∀ i < N, 0 < bD i ∧ bD i ≤ aD i ∧ aD i ≤ TD) →
      (∀ i < N, 0 < bE i ∧ bE i ≤ aE i ∧ aE i ≤ TE) →
      (∀ i, i + 1 < N → aD (i + 1) ≤ bD i) →
      (∀ i, i + 1 < N → aE (i + 1) ≤ bE i) →
      (cD * (2 : ℝ) ^ (-2 * (n : ℝ)) / CD) ^ (1 / αD) ≤ bD (N - 1) →
      (cE * (2 : ℝ) ^ (-2 * (n : ℝ)) / CE) ^ (1 / αE) ≤ bE (N - 1) →
      ∃ i : Fin N, balanceTheta κ αD * aD i ≤ bD i ∧
        balanceTheta κ αE * aE i ≤ bE i := by
  let KD := Real.log TD + (Real.log CD - Real.log cD) / αD
  let KE := Real.log TE + (Real.log CE - Real.log cE) / αE
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (max 0 (max KD KE))
  refine ⟨n₀, ?_⟩
  intro n hn N aD bD aE bE hN hD hE hnestD hnestE hlowerD hlowerE
  have hnR : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
  have hnposR : 0 < (n : ℝ) := (lt_of_le_of_lt (le_max_left _ _) hn₀).trans_le hnR
  have hnpos : 0 < n := by exact_mod_cast hnposR
  have hNposR : 0 < (N : ℝ) := (mul_pos hκ hnposR).trans_le hN
  have hNpos : 0 < N := by exact_mod_cast hNposR
  have hKD : KD ≤ n := (le_max_left KD KE).trans
    ((le_max_right 0 (max KD KE)).trans (hn₀.le.trans hnR))
  have hKE : KE ≤ n := (le_max_right KD KE).trans
    ((le_max_right 0 (max KD KE)).trans (hn₀.le.trans hnR))
  have haD : ∀ i < N, 0 < aD i := fun i hi => (hD i hi).1.trans_le (hD i hi).2.1
  have haE : ∀ i < N, 0 < aE i := fun i hi => (hE i hi).1.trans_le (hE i hi).2.1
  apply exists_common_balanced_index_of_budgets hκ hαD hαE hnpos hN
    haD (fun i hi => (hD i hi).1) (fun i hi => (hD i hi).2.1)
    haE (fun i hi => (hE i hi).1) (fun i hi => (hE i hi).2.1)
  · have hbudget := log_exit_budget hαD hcD hCD hTD hNpos haD
      (fun i hi => (hD i hi).1) (hD 0 hNpos).2.2 hnestD hlowerD
    dsimp [KD] at hKD
    linarith
  · have hbudget := log_exit_budget hαE hcE hCE hTE hNpos haE
      (fun i hi => (hE i hi).1) (hE 0 hNpos).2.2 hnestE hlowerE
    dsimp [KE] at hKE
    linarith

#print axioms sum_log_exit_ratios_le
#print axioms log_exit_budget
#print axioms card_failed_balance_lt
#print axioms exists_common_balanced_index

end PositiveQMetric.S14
