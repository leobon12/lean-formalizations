import NonposCharge.Defs.S16

/-!
# Lemma 16.22 (`lem:levels`): measures on a continuum

The uniform measure on `N = ⌈2^t⌉` points of the continuum whose `i`-th coordinates are equally spaced.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- A finite set of integers in an interval of length `L` has at most `L + 1` elements. -/
theorem card_le_of_diff {S : Finset ℕ} {L : ℝ} (hL : 0 ≤ L) (h : ∀ m ∈ S, ∀ n ∈ S, (m : ℝ) - n ≤ L) : (S.card : ℝ) ≤ L + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp only [Finset.card_empty, Nat.cast_zero]; linarith
  · have h1 : S ⊆ Finset.Icc (S.min' hS) (S.max' hS) := fun m hm => Finset.mem_Icc.2 ⟨S.min'_le m hm, S.le_max' m hm⟩
    have h2 := Finset.card_le_card h1
    rw [Nat.card_Icc] at h2
    have h3 : S.min' hS ≤ S.max' hS := S.min'_le _ (S.max'_mem hS)
    have h4 : S.card + S.min' hS ≤ S.max' hS + 1 := by omega
    have h5 : (S.card : ℝ) + (S.min' hS : ℝ) ≤ (S.max' hS : ℝ) + 1 := by exact_mod_cast h4
    have h6 := h _ (S.max'_mem hS) _ (S.min'_mem hS)
    linarith

/-- The uniform measure on the points `p 0, …, p (N-1)`, counted with multiplicity. -/
def unif (N : ℕ) (p : ℕ → Space d) : Measure (Space d) := (N : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range N, Measure.dirac (p l)

open Classical in
theorem unif_apply (N : ℕ) (p : ℕ → Space d) {T : Set (Space d)} (hT : MeasurableSet T) :
    unif N p T = (N : ℝ≥0∞)⁻¹ * (((Finset.range N).filter fun l => p l ∈ T).card : ℝ≥0∞) := by
  rw [unif, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul, Finset.card_filter, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Measure.dirac_apply' _ hT, indicator_apply]
  split_ifs <;> simp

theorem exists_unif_eq (N : ℕ) (p : ℕ → Space d) {T : Set (Space d)} (hT : MeasurableSet T) :
    ∃ S : Finset ℕ, (∀ l ∈ S, l < N ∧ p l ∈ T) ∧ unif N p T = (N : ℝ≥0∞)⁻¹ * (S.card : ℝ≥0∞) := by
  classical
  exact ⟨_, fun l hl => ⟨Finset.mem_range.1 (Finset.mem_filter.1 hl).1, (Finset.mem_filter.1 hl).2⟩, unif_apply N p hT⟩

theorem unif_zero (N : ℕ) (p : ℕ → Space d) {T : Set (Space d)} (hT : MeasurableSet T) (h : ∀ l < N, p l ∉ T) : unif N p T = 0 := by
  classical
  rw [unif_apply N p hT, Finset.filter_eq_empty_iff.2 fun l hl => h l (Finset.mem_range.1 hl)]
  simp

/-- **Lemma 16.22** (`lem:levels`), measures on a continuum. -/
theorem exists_spread_on_continuum {K₁ : Set (Space d)} (hK₁ : IsContinuum K₁) :
    ∃ (i : Fin d) (A : ℝ), 1 ≤ A ∧ ∀ t : ℝ≥0, ∃ ν : Measure (Space d), IsSpread {i} A t ν ∧ ν K₁ᶜ = 0 := by
  classical
  obtain ⟨x, hx, y, hy, i, hxy⟩ : ∃ x ∈ K₁, ∃ y ∈ K₁, ∃ i, x i < y i := by
    obtain ⟨x, hx, y, hy, hne⟩ := hK₁.nontrivial
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra h
      push Not at h
      exact hne (PiLp.ext h)
    rcases lt_or_gt_of_ne hi with h | h
    · exact ⟨x, hx, y, hy, i, h⟩
    · exact ⟨y, hy, x, hx, i, h⟩
  have hD : 0 < y i - x i := sub_pos.2 hxy
  have hiv : Icc (x i) (y i) ⊆ (fun z : Space d => z i) '' K₁ :=
    hK₁.connected.isPreconnected.intermediate_value (f := fun z : Space d => z i) hx hy (by fun_prop)
  refine ⟨i, 1 / (y i - x i) + 1, by have := one_div_pos.2 hD; linarith, fun t => ?_⟩
  set N : ℕ := ⌈(2 : ℝ) ^ (t : ℝ)⌉₊ with hN
  have hN1 : (2 : ℝ) ^ (t : ℝ) ≤ N := Nat.le_ceil _
  have hN0 : (0 : ℝ) < N := (Real.rpow_pos_of_pos two_pos _).trans_le hN1
  have hN0' : N ≠ 0 := fun h => by rw [h, Nat.cast_zero] at hN0; exact lt_irrefl _ hN0
  have key : ∀ l : ℕ, ∃ z ∈ K₁, l < N → z i = x i + (l : ℝ) / N * (y i - x i) := by
    intro l
    by_cases hl : l < N
    · have h1 : (l : ℝ) / N ≤ 1 := (div_le_one hN0).2 (by exact_mod_cast hl.le)
      have h0 : (0 : ℝ) ≤ (l : ℝ) / N := by positivity
      obtain ⟨z, hz, hzi⟩ := hiv (show x i + (l : ℝ) / N * (y i - x i) ∈ Icc (x i) (y i) from ⟨by nlinarith, by nlinarith⟩)
      exact ⟨z, hz, fun _ => hzi⟩
    · exact ⟨x, hx, fun h => absurd h hl⟩
  choose p hpK hp using key
  refine ⟨unif N p, ⟨⟨?_⟩, ⟨(Finset.range N).image p, ?_⟩, fun a ϱ hϱ => ?_⟩, ?_⟩
  · rw [unif_apply N p MeasurableSet.univ]
    simp only [mem_univ, Finset.filter_true, Finset.card_range]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast hN0') (ENNReal.natCast_ne_top N)
  · exact unif_zero N p (Finset.measurableSet _).compl fun l hl h => h (Finset.mem_coe.2 (Finset.mem_image_of_mem p (Finset.mem_range.2 hl)))
  · have hϱ0 : 0 < ϱ := (Real.rpow_pos_of_pos two_pos _).trans_le hϱ
    have hT : {x : Space d | ∀ j ∈ ({i} : Finset (Fin d)), a j ≤ x j ∧ x j ≤ a j + ϱ} = {x : Space d | a i ≤ x i ∧ x i ≤ a i + ϱ} := by
      ext z; simp
    have hTm : MeasurableSet {x : Space d | a i ≤ x i ∧ x i ≤ a i + ϱ} :=
      ((isClosed_le (f := fun _ : Space d => a i) (g := fun z : Space d => z i) continuous_const (by fun_prop)).inter
        (isClosed_le (f := fun z : Space d => z i) (g := fun _ : Space d => a i + ϱ) (by fun_prop) continuous_const)).measurableSet
    obtain ⟨S, hS, hSν⟩ := exists_unif_eq N p hTm
    rw [hT, hSν, Finset.card_singleton, pow_one]
    have hcard : (S.card : ℝ) ≤ N * ϱ / (y i - x i) + 1 := by
      refine card_le_of_diff (by positivity) fun m hm n hn => ?_
      obtain ⟨hm1, -, hm2⟩ := hS m hm
      obtain ⟨hn1, hn2, -⟩ := hS n hn
      rw [hp m hm1] at hm2
      rw [hp n hn1] at hn2
      have h1 : ((m : ℝ) - n) / N * (y i - x i) ≤ ϱ := by
        have : ((m : ℝ) - n) / N * (y i - x i) = (m : ℝ) / N * (y i - x i) - (n : ℝ) / N * (y i - x i) := by ring
        linarith
      rw [le_div_iff₀ hD]
      calc ((m : ℝ) - n) * (y i - x i) = N * (((m : ℝ) - n) / N * (y i - x i)) := by field_simp
        _ ≤ N * ϱ := mul_le_mul_of_nonneg_left h1 hN0.le
    have h2 : (N : ℝ)⁻¹ ≤ ϱ := by
      refine le_trans ?_ hϱ
      rw [Real.rpow_neg zero_le_two]
      exact inv_anti₀ (Real.rpow_pos_of_pos two_pos _) hN1
    have h3 : (N : ℝ)⁻¹ * S.card ≤ (1 / (y i - x i) + 1) * ϱ :=
      calc (N : ℝ)⁻¹ * S.card ≤ (N : ℝ)⁻¹ * (N * ϱ / (y i - x i) + 1) := mul_le_mul_of_nonneg_left hcard (by positivity)
        _ = 1 / (y i - x i) * ϱ + (N : ℝ)⁻¹ := by field_simp
        _ ≤ _ := by linarith
    have h4 : (N : ℝ≥0∞)⁻¹ * (S.card : ℝ≥0∞) = ENNReal.ofReal ((N : ℝ)⁻¹ * S.card) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hN0, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    rw [h4]
    exact ENNReal.ofReal_le_ofReal h3
  · exact unif_zero N p hK₁.compact.isClosed.measurableSet.compl fun l _ h => h (hpK l)

end NonposCharge.Proofs
