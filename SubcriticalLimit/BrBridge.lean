import SubcriticalLimit.BrWalk

/-!
# Lemma 4.1: visits of a bridge near the barrier
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace SubcriticalLimit.Br

universe u

/-- The jump estimate: after `L ≥ (log N)²` steps a visit is above the upper barrier with probability bounded below. -/
theorem jump_le {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {B : ℕ → Ω → ℝ} {n : ℕ} (hB : IsBridge μ n B)
    {a b l v : ℝ} (ha : 0 < a) (hab : a < b) (hl : 0 < l) (hv : a * l ≤ v) (hv' : v ≤ b * l) {k L : ℕ} (hL : 1 ≤ L) (hlL : l ^ 2 ≤ L)
    (hk : k + 2 * L ≤ n) {x : ℝ} (hx : (k * v / n - b * l) / ((n : ℝ) - k) ≤ x) :
    μ {ω | x + (doob n B (k + L) ω - doob n B k ω) ≤ ((k + L : ℕ) * v / n - a * l) / ((n : ℝ) - (k + L : ℕ))} ≤
      gaussianReal 0 1 (Set.Iic (3 * b)) := by
  have hn : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hkR : (k : ℝ) + 2 * L ≤ n := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hb : 0 < b := ha.trans hab
  have hv0 : 0 ≤ v := le_trans (by positivity) hv
  have hK : 0 < (n : ℝ) - k := by linarith
  have hK' : 0 < (n : ℝ) - (k + L) := by linarith
  have hvar : doobVar n (k + L) - doobVar n k = L / ((n - k) * (n - (k + L))) := by
    unfold doobVar
    rw [show min (k + L) (n - 1) = k + L by omega, show min k (n - 1) = k by omega]
    push_cast
    field_simp
    ring
  have hm := (memLp_of_gauss (doob_gauss hB))
  have hvpos : 0 < doobVar n (k + L) - doobVar n k := by rw [hvar]; positivity
  refine le_trans (measure_mono fun ω hω => ?_) (gauss_le ((hm (k + L)).sub (hm k)).aestronglyMeasurable.aemeasurable
    (doob_diff_law hB hn (Nat.le_add_right k L)) hvpos (D := 2 * b * l / (n - (k + L))) ?_)
  · simp only [Set.mem_ofPred_eq, Nat.cast_add, Pi.sub_apply] at hω ⊢
    have h1 : ((k + L) * v / n - a * l) / ((n : ℝ) - (k + L)) ≤ (b - a) * l / (n - (k + L)) := by
      refine div_le_div_of_nonneg_right ?_ hK'.le
      have : ((k : ℝ) + L) * v / n ≤ v := by rw [div_le_iff₀ hn0]; nlinarith
      linarith
    have h2 : -(b * l / (n - (k + L))) ≤ x := by
      refine le_trans ?_ hx
      have h3 : b * l / ((n : ℝ) - k) ≤ b * l / (n - (k + L)) := div_le_div_of_nonneg_left (by positivity) hK' (by linarith)
      have h4 : 0 ≤ (k * v / n) / ((n : ℝ) - k) := by positivity
      rw [sub_div]; linarith
    have h5 : (b - a) * l / ((n : ℝ) - (k + L)) + b * l / (n - (k + L)) ≤ 2 * b * l / (n - (k + L)) := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by nlinarith) hK'.le
    linarith
  · rw [hvar]
    have h1 : 2 * l / (n - (k + L)) ≤ √(L / ((n - k) * (n - (k + L)))) * 3 := by
      have h2 : 2 * l / (3 * (n - (k + L))) ≤ √(L / ((n - k) * (n - (k + L)))) := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have h3 : (n : ℝ) - k ≤ 2 * (n - (k + L)) := by linarith
        have h4 : (2 * l) ^ 2 * ((n : ℝ) - k) ≤ L * 9 * (n - (k + L)) := by
          calc (2 * l) ^ 2 * ((n : ℝ) - k) ≤ 4 * L * (2 * (n - (k + L))) := by
                refine mul_le_mul (by nlinarith) h3 hK.le (by positivity)
            _ ≤ _ := by nlinarith [mul_pos hL0 hK']
        have h5 := mul_le_mul_of_nonneg_right h4 hK'.le
        calc (2 * l) ^ 2 * (((n : ℝ) - k) * ((n : ℝ) - (k + L))) = ((2 * l) ^ 2 * ((n : ℝ) - k)) * ((n : ℝ) - (k + L)) := by ring
          _ ≤ (L * 9 * ((n : ℝ) - (k + L))) * ((n : ℝ) - (k + L)) := h5
          _ = L * (3 * ((n : ℝ) - (k + L))) ^ 2 := by ring
      calc 2 * l / (n - (k + L)) = 2 * l / (3 * (n - (k + L))) * 3 := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by norm_num)
    calc 2 * b * l / ((n : ℝ) - (k + L)) = b * (2 * l / (n - (k + L))) := by ring
      _ ≤ b * (√(L / ((n - k) * (n - (k + L)))) * 3) := mul_le_mul_of_nonneg_left h1 hb.le
      _ = _ := by ring

/-- The count of the visits in `[N, n]`, up to the time `n`. -/
theorem count_le {n N : ℕ} (hn : 1 ≤ n) (P : ℕ → Prop) [DecidablePred P] :
    (#{k ∈ Icc N n | P k} : ℝ) ≤ 1 + ∑ j ∈ range (n - 1 + 1), if N ≤ j ∧ P j then 1 else 0 := by
  have h1 : {k ∈ Icc N n | P k} ⊆ insert n {k ∈ range (n - 1 + 1) | N ≤ k ∧ P k} := fun k hk => by
    rw [mem_filter, mem_Icc] at hk
    rw [mem_insert, mem_filter, mem_range]
    rcases eq_or_ne k n with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by omega, hk.1.1, hk.2⟩
  have h2 := (card_le_card h1).trans (card_insert_le _ _)
  rw [sum_boole]
  have h3 : (#{k ∈ Icc N n | P k} : ℝ) ≤ (#{k ∈ range (n - 1 + 1) | N ≤ k ∧ P k} + 1 : ℕ) := by exact_mod_cast h2
  push_cast at h3
  linarith

/-- **Lemma 4.1.** The constants depend only on `a, b`; one can take `N₀ = 2`, and `n ≤ 2 N` is not needed. -/
theorem bridge_visits {a b : ℝ} (ha : 0 < a) (hab : a < b) : ∃ c₁ C : ℝ, 0 < c₁ ∧ 0 < C ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {B : ℕ → Ω → ℝ} {N n : ℕ}, 2 ≤ N → N ≤ n → IsBridge μ n B →
      ∀ v : ℝ, a * Real.log N ≤ v → v ≤ b * Real.log N → ∀ s : ℝ,
        μ {ω | (∀ k ∈ Icc N n, B k ω ≤ k * v / n - a * Real.log N) ∧ s ≤ #{k ∈ Icc N n | k * v / n - b * Real.log N ≤ B k ω}} ≤
          ENNReal.ofReal (C * Real.exp (-(c₁ * (s / Real.log N ^ 2)))) := by
  obtain ⟨δ, hδ, hδb⟩ := exists_delta (3 * b)
  refine ⟨δ / 4, Real.exp (3 * δ), by positivity, Real.exp_pos _, ?_⟩
  intro Ω _ μ _ B N n hN hNn hB v hv hv' s
  set l := Real.log N with hl
  have hl2 : Real.log 2 ≤ l := Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hl0 : 0.69 < l := by have := Real.log_two_gt_d9; linarith
  have hlpos : 0 < l := by linarith
  have hn : 1 ≤ n := by omega
  have hsq : 0.47 < l ^ 2 := by nlinarith
  rcases le_or_gt s 1 with hs | hs
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
    have : s / l ^ 2 ≤ 3 := by rw [div_le_iff₀ (by positivity)]; linarith
    nlinarith
  set L := ⌈l ^ 2⌉₊ with hL
  have hlL : l ^ 2 ≤ L := Nat.le_ceil _
  have hL1 : 1 ≤ L := Nat.ceil_pos.2 (by positivity)
  have hL4 : (L : ℝ) ≤ 4 * l ^ 2 := by have := Nat.ceil_lt_add_one (show 0 ≤ l ^ 2 by positivity); nlinarith
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL1
  classical
  let A : ℕ → Set ℝ := fun j => if N ≤ j then Set.Iic ((j * v / n - a * l) / ((n : ℝ) - j)) else Set.univ
  let J : ℕ → Set ℝ := fun j => if N ≤ j then Set.Ici ((j * v / n - b * l) / ((n : ℝ) - j)) else ∅
  have hA : ∀ j, MeasurableSet (A j) := fun j => by dsimp only [A]; split_ifs; exacts [measurableSet_Iic, MeasurableSet.univ]
  have hJ : ∀ j, MeasurableSet (J j) := fun j => by dsimp only [J]; split_ifs; exacts [measurableSet_Ici, MeasurableSet.empty]
  have hm := memLp_of_gauss (doob_gauss hB)
  have main := visit_bound (W := doob n B) (fun k => (hm k).aestronglyMeasurable.aemeasurable) (doob_indep hB hn) hA hJ (T := n - 1) hL1 hδ.le
    (fun k hk x hx => by
      have hNk : N ≤ k := by by_contra h; simp [J, h] at hx
      simp only [J, ite_eq_left hNk, Set.mem_Ici] at hx
      simp only [A, ite_eq_left (hNk.trans (Nat.le_add_right k L)), Set.mem_Iic]
      exact (jump_le hB ha hab hlpos hv hv' hL1 hlL (by omega) hx).trans hδb) (n - 1) 0 (by omega) 0 (s - 1)
  have h0 : ∀ᵐ ω ∂μ, doob n B 0 ω = 0 := by
    have h1 : Var[doob n B 0; μ] = 0 := by
      rw [← covariance_self (hm 0).aestronglyMeasurable.aemeasurable, doob_cov hB hn le_rfl]; simp [doobVar]
    filter_upwards [ae_eq_integral_of_variance_eq_zero (hm 0) h1] with ω hω
    rw [hω, doob_mean hB]
  refine (measure_mono_ae ?_).trans (main.trans (ENNReal.ofReal_le_ofReal ?_))
  · filter_upwards [h0] with ω hω0 hω
    obtain ⟨h1, h2⟩ := hω
    have hd : ∀ j ≤ n - 1, doob n B j ω = B j ω / ((n : ℝ) - j) := fun j hj => by
      simp only [doob]; rw [min_eq_left hj, div_eq_inv_mul]
    have hpos : ∀ j ≤ n - 1, 0 < (n : ℝ) - j := fun j hj => sub_pos.2 (by exact_mod_cast (by omega : j < n))
    refine ⟨fun j hj => ?_, ?_⟩
    · simp only [zero_add, hω0, sub_zero, A]
      split_ifs with hNj
      · rw [Set.mem_Iic, hd j hj]
        exact div_le_div_of_nonneg_right (h1 j (mem_Icc.2 ⟨hNj, by omega⟩)) (hpos j hj).le
      · trivial
    · have h3 := h2.trans (count_le hn _)
      rw [sub_le_iff_le_add']
      refine h3.trans (add_le_add_right (sum_le_sum fun j hj => ?_) 1)
      have hj' : j ≤ n - 1 := by rw [mem_range] at hj; omega
      simp only [zero_add, hω0, sub_zero, J]
      split_ifs with h4 h5 h5
      · rw [Set.indicator_of_mem]
        rw [Set.mem_Ici, hd j hj']
        exact div_le_div_of_nonneg_right h4.2 (hpos j hj').le
      · exact absurd h4.1 h5
      · exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
      · simp
  · rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : (s - 1) / (4 * l ^ 2) ≤ (s - 1) / L := div_le_div_of_nonneg_left (by linarith) hL0 hL4
    have h2 : 1 / (4 * l ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h3 : (s - 1) / (4 * l ^ 2) = s / l ^ 2 / 4 - 1 / (4 * l ^ 2) := by field_simp
    nlinarith

end SubcriticalLimit.Br
