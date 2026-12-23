import NonposCharge.Proofs.S11FinD
import NonposCharge.Proofs.S11BindBasic

/-!
# Proposition 10.6 (`prop:onesided`), second part: exit times

`exists_exit_times`: times `T j` at which a path has distance `2^{4-j}` from its starting point, nonincreasing in `j`.
`ncard_ratio_le`: few of the ratios `T j / T (j+4)`, `J ≤ j ≤ 2J`, are large if `T (2J+4)` is not too small.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.One

variable {d : ℕ}

/-- First times at which a function `g` with `g 0 = 0` takes the values `2^{4-j}`. -/
theorem exists_exit_times {g : ℝ → ℝ} {a₀ : ℝ} (hg : ContinuousOn g (Icc 0 a₀)) (h0 : g 0 = 0) {s₁ : ℝ} (hs₁ : s₁ ∈ Icc 0 a₀)
    (h1 : 0 < g s₁) : ∃ (J₁ : ℕ) (T : ℕ → ℝ), ∀ j, J₁ ≤ j → T j ∈ Ioc 0 a₀ ∧ g (T j) = (2 : ℝ) ^ (4 - (j : ℝ)) ∧
      ∀ j', j ≤ j' → T j' ≤ T j := by
  have hlim : Tendsto (fun j : ℕ => (2 : ℝ) ^ (4 - (j : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_atBot_of_base_gt_one 2 (by norm_num)).comp
      (tendsto_atBot_add_const_left _ 4 (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
  obtain ⟨J₁, hJ₁⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds h1))
  have key : ∀ j : ℕ, J₁ ≤ j → ∃ s, IsLeast (Icc 0 a₀ ∩ g ⁻¹' Ici ((2 : ℝ) ^ (4 - (j : ℝ)))) s := fun j hj =>
    (isCompact_Icc.of_isClosed_subset (hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left).exists_isLeast
      ⟨s₁, hs₁, (hJ₁ j hj).le⟩
  choose! T hT using key
  refine ⟨J₁, T, fun j hj => ?_⟩
  obtain ⟨⟨h2, h3⟩, h4⟩ := hT j hj
  have hp : (0 : ℝ) < (2 : ℝ) ^ (4 - (j : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have h3' : (2 : ℝ) ^ (4 - (j : ℝ)) ≤ g (T j) := h3
  refine ⟨⟨lt_of_le_of_ne h2.1 fun h => ?_, h2.2⟩, le_antisymm ?_ h3', fun j' hj' => ?_⟩
  · rw [← h, h0] at h3'; linarith
  · obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc h2.1 (hg.mono (Icc_subset_Icc_right h2.2)) (show (2 : ℝ) ^ (4 - (j : ℝ)) ∈ Icc (g 0) (g (T j)) from
      ⟨by rw [h0]; exact hp.le, h3'⟩)
    have h5 := h4 ⟨⟨hs.1, hs.2.trans h2.2⟩, (hs'.ge : (2 : ℝ) ^ (4 - (j : ℝ)) ≤ g s)⟩
    rw [le_antisymm h5 hs.2, hs']
  · refine (hT j' (hj.trans hj')).2 ⟨h2, le_trans ?_ h3'⟩
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by have : (j : ℝ) ≤ j' := by exact_mod_cast hj'
                                                             linarith)

/-- A nonincreasing sequence with values in `(0,1]` has few large ratios. -/
theorem ncard_ratio_le {T : ℕ → ℝ} {J : ℕ} (h0 : ∀ j, J ≤ j → 0 < T j ∧ T j ≤ 1) (hT : ∀ j, J ≤ j → ∀ j', j ≤ j' → T j' ≤ T j)
    {A m : ℝ} (hA : (2 : ℝ) ^ (-A) ≤ T (2 * J + 4)) :
    (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ (2 : ℝ) ^ m * T (j + 4) < T j} : ℝ) * m ≤ 4 * A := by
  classical
  set F : ℕ → ℝ := fun j => -Real.logb 2 (T j) with hF
  have hF0 : ∀ j, J ≤ j → 0 ≤ F j := fun j hj => neg_nonneg.2 (Real.logb_nonpos (by norm_num) (h0 j hj).1.le (h0 j hj).2)
  have hFm : ∀ j, J ≤ j → ∀ j', j ≤ j' → F j ≤ F j' := fun j hj j' hj' =>
    neg_le_neg (Real.logb_le_logb_of_le (by norm_num) (h0 j' (hj.trans hj')).1 (hT j hj j' hj'))
  have hFA : F (2 * J + 4) ≤ A := by
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _) hA
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at h1
    simp only [hF]; linarith
  set B : Finset ℕ := (Finset.range (J + 1)).filter fun i => (2 : ℝ) ^ m * T (J + i + 4) < T (J + i) with hB
  have hset : {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ (2 : ℝ) ^ m * T (j + 4) < T j} = (B.image fun i => J + i : Finset ℕ) := by
    ext j
    simp only [mem_ofPred_eq, Finset.coe_image, hB, mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨j - J, ⟨by omega, by rwa [Nat.add_sub_cancel' h1]⟩, Nat.add_sub_cancel' h1⟩
    · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
      exact ⟨by omega, by omega, h2⟩
  have hcard : Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ (2 : ℝ) ^ m * T (j + 4) < T j} = B.card := by
    rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ (add_right_injective J)]
  rw [hcard, ← nsmul_eq_mul, ← Finset.sum_const]
  calc ∑ _i ∈ B, m ≤ ∑ i ∈ B, (F (J + i + 4) - F (J + i)) := Finset.sum_le_sum fun i hi => by
        have h1 := (Finset.mem_filter.1 hi).2
        have h2 := (h0 (J + i + 4) (by omega)).1
        have h3 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h1.le
        rw [Real.logb_mul (by positivity) h2.ne', Real.logb_rpow (by norm_num) (by norm_num)] at h3
        simp only [hF]; linarith
    _ ≤ ∑ i ∈ Finset.range (J + 1), (F (J + i + 4) - F (J + i)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ =>
          sub_nonneg.2 (hFm _ (by omega) _ (by omega))
    _ = ∑ k ∈ Finset.range 4, ∑ i ∈ Finset.range (J + 1), (F (J + (i + 1) + k) - F (J + i + k)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 := Finset.sum_range_sub (fun k => F (J + i + k)) 4
        simp only [add_zero] at h1
        rw [← h1]
        exact Finset.sum_congr rfl fun k _ => by rw [show J + (i + 1) + k = J + i + (k + 1) by ring]
    _ ≤ ∑ _k ∈ Finset.range 4, A := Finset.sum_le_sum fun k hk => by
        have h1 := Finset.sum_range_sub (fun i => F (J + i + k)) (J + 1)
        rw [h1]
        have h2 := hFm (J + (J + 1) + k) (by omega) (2 * J + 4) (by have := Finset.mem_range.1 hk; omega)
        have h3 := hF0 (J + 0 + k) (by omega)
        linarith
    _ = 4 * A := by simp

/-- The exit times of a path, for the distance `|·|_∞`. -/
theorem exists_path_times {P : ℝ → Space d} {a₀ : ℝ} (hP : ContinuousOn P (Icc 0 a₀)) (hd : 0 < d) {s₁ : ℝ} (hs₁ : s₁ ∈ Icc 0 a₀)
    (h1 : P s₁ ≠ P 0) : ∃ (J₁ : ℕ) (T : ℕ → ℝ), ∀ j, J₁ ≤ j → T j ∈ Ioc 0 a₀ ∧ P (T j) ∈ cbox (P 0) ((2 : ℝ) ^ (4 - (j : ℝ))) ∧
      P (T j) ∉ obox (P 0) ((2 : ℝ) ^ (4 - (j : ℝ))) ∧ ∀ j', j ≤ j' → T j' ≤ T j := by
  obtain ⟨J₁, T, h⟩ := exists_exit_times (g := fun s => supD (P 0) (P s)) ((continuous_of_lip (supD_lip hd (P 0))).comp_continuousOn hP)
    (supD_self _) hs₁ (supD_pos h1)
  refine ⟨J₁, T, fun j hj => ?_⟩
  obtain ⟨h2, h3, h4⟩ := h j hj
  have hp : (0 : ℝ) < (2 : ℝ) ^ (4 - (j : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  exact ⟨h2, (supD_le_iff hp.le).1 h3.le, fun h5 => ((supD_lt_iff hp).2 h5).ne h3, h4⟩

end NonposCharge.Proofs.One
