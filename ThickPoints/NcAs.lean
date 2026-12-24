import ThickPoints.NcTools

/-!
# Step F8, part 4: the almost sure form `StF8as` (Lemma 2.1 (iv)) from `StF8`

Borel–Cantelli over `N = n`; the finitely many remaining bands are bounded by continuity.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric
open scoped ENNReal NNReal

namespace ThickPoints.Nc
open RT1

variable {d : ℕ}

/-- Finitely many continuous functions are bounded near a ball. -/
theorem finite_bound (f : ℕ → Space d → ℝ) (hf : ∀ n, Continuous (f n)) (r : ℕ → ℝ) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n < m, ∀ x, ‖x‖ ≤ r n → |f n x| ≤ C := by
  have h : ∀ n, ∃ B, ∀ x ∈ Metric.closedBall (0 : Space d) (r n), ‖f n x‖ ≤ B := fun n =>
    (isCompact_closedBall _ _).exists_bound_of_continuousOn (hf n).continuousOn
  choose B hB using h
  refine ⟨∑ n ∈ Finset.range m, |B n|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun n hn x hx => ?_⟩
  exact ((hB n x (mem_closedBall_zero_iff.2 hx)).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun n => |B n|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 hn))

theorem quarter_le_sqrt (n : ℕ) : 1 ≤ 2 * √(((n : ℝ) + 1) * Real.log (n + 2)) := by
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have h1 : Real.log 2 ≤ Real.log (n + 2) := Real.log_le_log two_pos (by linarith)
  have h2 : (1 / 4 : ℝ) ≤ ((n : ℝ) + 1) * Real.log (n + 2) := by nlinarith [Real.log_two_gt_d9]
  have h3 := Real.sqrt_le_sqrt h2
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h3
  linarith

theorem F8as_of_F8 (h8 : StF8) : StF8as := by
  intro d K hK Ω _ P W H hM
  refine ae_all_iff.2 fun R => ae_all_iff.2 fun κ => ?_
  obtain ⟨C, hC⟩ := h8 K hK (2 * κ + 2) 1
  set q : ℕ := 2 * κ + 2 with hq
  let A : ℕ → Set Ω := fun N => {ω | ∃ k ≤ N, ∃ x ∈ cube ((N : ℝ) ^ q), ∃ y ∈ cube ((N : ℝ) ^ q), (∀ i, |x i - y i| ≤ (N : ℝ) ^ q * (2 : ℝ)⁻¹ ^ k) ∧
    C * errE N < |H k x ω - H k y ω|}
  let B : ℕ → Set Ω := fun N => {ω | ∃ x ∈ cube ((N : ℝ) ^ q), C * √(N * (1 + (N : ℝ) - 0)) < |H N x ω|}
  have hP : ∀ n : ℕ, P (A (n + 1) ∪ B (n + 1)) ≤ ENNReal.ofReal (2 * |C| * Real.exp (-((n + 1 : ℕ) : ℝ))) := by
    intro n
    obtain ⟨e1, e2, -⟩ := hC P W H hM (n + 1) (Nat.le_add_left 1 n)
    have e3 := e2 0 ((n + 1 : ℕ) : ℝ) (H (n + 1)) (neg_nonpos.2 (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (by rw [hq]; push_cast; linarith [(κ.cast_nonneg : (0 : ℝ) ≤ κ)])) (hM.bands (n + 1))
    refine (measure_union_le _ _).trans ((add_le_add e1 e3).trans ?_)
    have e4 : ENNReal.ofReal (C * Real.exp (-(((1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)))) ≤ ENNReal.ofReal (|C| * Real.exp (-((n + 1 : ℕ) : ℝ))) := by
      rw [Nat.cast_one, one_mul]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
    refine (add_le_add e4 e4).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  have hsum : Summable fun n : ℕ => 2 * |C| * Real.exp (-((n + 1 : ℕ) : ℝ)) :=
    ((summable_nat_add_iff 1).2 Real.summable_exp_neg_nat).mul_left _
  have hfin : ∑' n, P (A (n + 1) ∪ B (n + 1)) ≠ ∞ :=
    ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hP)
  filter_upwards [ae_eventually_notMem hfin] with ω hω
  obtain ⟨m, hm⟩ := eventually_atTop.1 hω
  have hcont : ∀ n, Continuous fun x => H n x ω := fun n => (hM.bands n).continuous ω
  obtain ⟨C₀, hC₀, h₀⟩ := finite_bound (fun n x => H n x ω) hcont (fun n => R + ((n : ℝ) + 2) ^ κ) (m + R + 2)
  refine ⟨|C| + 4 * C₀, fun n x hx => ?_⟩
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hR0 : (0 : ℝ) ≤ R := R.cast_nonneg
  have hpow : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ κ := one_le_pow₀ (by linarith)
  have h2n : (2 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hy : ∀ y : Space d, ‖x - y‖ ≤ ((n : ℝ) + 2) ^ κ * (2 : ℝ)⁻¹ ^ n → ‖y‖ ≤ R + ((n : ℝ) + 2) ^ κ := by
    intro y hxy
    have e1 : ‖x - y‖ ≤ ((n : ℝ) + 2) ^ κ := hxy.trans (mul_le_of_le_one_right (by positivity) h2n)
    have e2 : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by simpa using norm_sub_le x (x - y)
    linarith
  have hsq := quarter_le_sqrt n
  have hs0 := Real.sqrt_nonneg (((n : ℝ) + 1) * Real.log (n + 2))
  rcases lt_or_ge n (m + R + 2) with hn | hn
  · have e0 := h₀ n hn x (by linarith)
    refine ⟨?_, fun y hxy => ?_⟩
    · nlinarith [abs_nonneg C, mul_nonneg hC₀ hn0, mul_nonneg (abs_nonneg C) hn0]
    · have e1 := h₀ n hn y (hy y hxy)
      have e2 := abs_sub (H n x ω) (H n y ω)
      have e3 := mul_le_mul_of_nonneg_left hsq hC₀
      have e4 := mul_nonneg (abs_nonneg C) hs0
      nlinarith
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hgood := hm k (by omega)
    simp only [A, B, mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hgood
    obtain ⟨g1, g2⟩ := hgood
    generalize hN : k + 1 = n at *
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    have hnR : (R : ℝ) ≤ n := by exact_mod_cast (by omega : R ≤ n)
    have p1 : ((n : ℝ) + 2) ^ κ ≤ (n : ℝ) ^ (2 * κ) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
    have p0 : (1 : ℝ) ≤ (n : ℝ) ^ (2 * κ) := one_le_pow₀ (by linarith)
    have p2 : (R : ℝ) + ((n : ℝ) + 2) ^ κ ≤ (n : ℝ) ^ q := by
      have : (n : ℝ) ^ q = (n : ℝ) ^ (2 * κ) * (n * n) := by rw [hq]; ring
      rw [this]
      have e1 : (n : ℝ) + n ≤ n * n := by nlinarith
      calc (R : ℝ) + ((n : ℝ) + 2) ^ κ ≤ n * (n : ℝ) ^ (2 * κ) + n * (n : ℝ) ^ (2 * κ) := by nlinarith
        _ = (n : ℝ) ^ (2 * κ) * (n + n) := by ring
        _ ≤ _ := by gcongr
    have hco : ∀ (z : Space d) (i : Fin d), |z i| ≤ ‖z‖ := fun z i => by simpa using PiLp.norm_apply_le z i
    have hxc : x ∈ cube ((n : ℝ) ^ q) := fun i => (hco x i).trans (by linarith)
    refine ⟨?_, fun y hxy => ?_⟩
    · have e1 := g2 x hxc
      have e2 : √((n : ℝ) * (1 + n - 0)) ≤ n + 1 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
      calc |H n x ω| ≤ C * √((n : ℝ) * (1 + n - 0)) := e1
        _ ≤ |C| * √((n : ℝ) * (1 + n - 0)) := by gcongr; exact le_abs_self C
        _ ≤ (|C| + 4 * C₀) * (n + 1) := by gcongr; linarith
    · have hyc : y ∈ cube ((n : ℝ) ^ q) := fun i => (hco y i).trans ((hy y hxy).trans p2)
      have e1 := g1 n le_rfl x hxc y hyc fun i => by
        have := hco (x - y) i
        refine (this.trans hxy).trans ?_
        gcongr
        linarith
      have e2 : errE n ≤ √(((n : ℝ) + 1) * Real.log (n + 2)) := by
        refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg (by linarith)))
      have e3 : 0 ≤ errE n := Real.sqrt_nonneg _
      calc |H n x ω - H n y ω| ≤ C * errE n := e1
        _ ≤ |C| * errE n := by gcongr; exact le_abs_self C
        _ ≤ (|C| + 4 * C₀) * √(((n : ℝ) + 1) * Real.log (n + 2)) := by gcongr; linarith

end ThickPoints.Nc
