import ChargeContinuity.SkelR2
import ChargeContinuity.A3Main

/-!
# The statements `StR7a` and `StR7b`: counting, (7.11) to (7.13)

`StR7a` is the counting inequality of the library (`PositiveQMetric.Lit.cameronMartin_completed_counting_of_bound`) for the shifts `-F_i`; `StR7b` is elementary.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup)
open HigherDimLQGMetric (IsCMBounded)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.SkelR
open ChargeContinuity.Skel

section Finite
open Finset
open scoped Classical in
/-- **`StR7b`** -/
theorem stR7b : StR7b := by
  intro ι 𝒩 𝒜 k m₀ u w hk hkN hu hw hw2 hwN h
  set N := #𝒩 with hN
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le hk hkN)
  set q : ℝ := w / (2 * k) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 := (div_le_one (by positivity)).2 hw2
  have hC : (0 : ℝ) < N.choose k := by exact_mod_cast Nat.choose_pos hkN
  set c : ℕ → ℕ := fun m => #{Z ∈ 𝒩.powersetCard m | 𝒜 Z} with hc
  -- the good `k`-sets are covered by the sets which contain one `Z`
  have h1 : #{S ∈ 𝒩.powersetCard k | ∃ Z ⊆ S, m₀ ≤ #Z ∧ 𝒜 Z} ≤ ∑ m ∈ Finset.Icc m₀ k, c m * (N - m).choose (k - m) := by
    have hsub : {S ∈ 𝒩.powersetCard k | ∃ Z ⊆ S, m₀ ≤ #Z ∧ 𝒜 Z} ⊆
        (Finset.Icc m₀ k).biUnion fun m => ({Z ∈ 𝒩.powersetCard m | 𝒜 Z}).biUnion fun Z => {S ∈ 𝒩.powersetCard k | Z ⊆ S} := by
      intro S hS
      obtain ⟨hS, Z, hZ, hm, hA⟩ := Finset.mem_filter.1 hS
      obtain ⟨hS1, hS2⟩ := Finset.mem_powersetCard.1 hS
      refine Finset.mem_biUnion.2 ⟨#Z, Finset.mem_Icc.2 ⟨hm, hS2 ▸ Finset.card_le_card hZ⟩, Finset.mem_biUnion.2 ⟨Z, Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨hZ.trans hS1, rfl⟩, hA⟩, Finset.mem_filter.2 ⟨hS, hZ⟩⟩⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun m hm => ?_))
    refine Finset.card_biUnion_le_card_mul _ _ _ fun Z hZ => ?_
    obtain ⟨hZ1, hZ2⟩ := Finset.mem_powersetCard.1 (Finset.mem_filter.1 hZ).1
    rw [show N - m = #(𝒩 \ Z) by rw [Finset.card_sdiff_of_subset hZ1, hZ2], ← Finset.card_powersetCard]
    refine Finset.card_le_card_of_injOn (fun S => S \ Z) (fun S hS => ?_) fun S hS S' hS' he => ?_
    · obtain ⟨hS1, hS2⟩ := Finset.mem_filter.1 hS
      obtain ⟨hS3, hS4⟩ := Finset.mem_powersetCard.1 hS1
      exact Finset.mem_coe.2 (Finset.mem_powersetCard.2 ⟨Finset.sdiff_subset_sdiff hS3 le_rfl, by rw [Finset.card_sdiff_of_subset hS2, hS4, hZ2]⟩)
    · have h2 := (Finset.mem_filter.1 hS).2
      have h3 := (Finset.mem_filter.1 hS').2
      rw [← Finset.sdiff_union_of_subset h2, ← Finset.sdiff_union_of_subset h3]
      exact congrArg (· ∪ Z) he
  -- `C(N-m,k-m) ≤ (k/N)^m C(N,k)`
  have h2 : ∀ m ≤ k, ((N - m).choose (k - m) : ℝ) ≤ (k / N) ^ m * N.choose k := fun m => by
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hm' : m < k := hm
      have hmN : m < N := lt_of_lt_of_le hm' hkN
      have h3 := ih hm'.le
      -- `(N-m) C(N-m-1,k-m-1) = (k-m) C(N-m,k-m)`
      have h4 : (N - m) * (N - (m + 1)).choose (k - (m + 1)) = (N - m).choose (k - m) * (k - m) := by
        have := Nat.add_one_mul_choose_eq (N - (m + 1)) (k - (m + 1))
        rwa [show N - (m + 1) + 1 = N - m by omega, show k - (m + 1) + 1 = k - m by omega] at this
      have h5 : ((N : ℝ) - m) * ((N - (m + 1)).choose (k - (m + 1)) : ℝ) = ((N - m).choose (k - m) : ℝ) * ((k : ℝ) - m) := by
        rw [← Nat.cast_sub hmN.le, ← Nat.cast_sub hm'.le]; exact_mod_cast h4
      have h6 : (0 : ℝ) < (N : ℝ) - m := by rw [sub_pos]; exact_mod_cast hmN
      have h7 : ((k : ℝ) - m) * N ≤ k * ((N : ℝ) - m) := by
        have : (k : ℝ) ≤ N := by exact_mod_cast hkN
        nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      have h8 : ((N - (m + 1)).choose (k - (m + 1)) : ℝ) ≤ k / N * ((N - m).choose (k - m) : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hN0]
        refine le_of_mul_le_mul_left ?_ h6
        calc ((N : ℝ) - m) * (((N - (m + 1)).choose (k - (m + 1)) : ℝ) * N) = ((N - m).choose (k - m) : ℝ) * (((k : ℝ) - m) * N) := by rw [← mul_assoc, h5]; ring
          _ ≤ ((N - m).choose (k - m) : ℝ) * (k * ((N : ℝ) - m)) := by gcongr
          _ = _ := by ring
      calc ((N - (m + 1)).choose (k - (m + 1)) : ℝ) ≤ k / N * ((N - m).choose (k - m) : ℝ) := h8
        _ ≤ k / N * ((k / N) ^ m * N.choose k) := by gcongr
        _ = _ := by ring
  -- `q^k (k/N)^m ≤ u^m`
  have h3 : ∀ m ≤ k, q ^ k * (k / N : ℝ) ^ m ≤ u ^ m := fun m hm => by
    have h4 : q * (k / N : ℝ) ≤ u := by
      rw [hq, div_mul_div_comm, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hwN hk0.le, mul_nonneg (mul_nonneg hN0.le hu) hk0.le]
    calc q ^ k * (k / N : ℝ) ^ m ≤ q ^ m * (k / N : ℝ) ^ m := by gcongr ?_ * _; exact pow_le_pow_of_le_one hq0.le hq1 hm
      _ = (q * (k / N)) ^ m := (mul_pow _ _ _).symm
      _ ≤ u ^ m := by gcongr
  have h4 : (N.choose k : ℝ) ≤ 2 * ∑ m ∈ Finset.Icc m₀ k, (c m : ℝ) * ((k / N) ^ m * N.choose k) := by
    calc (N.choose k : ℝ) ≤ 2 * (#{S ∈ 𝒩.powersetCard k | ∃ Z ⊆ S, m₀ ≤ #Z ∧ 𝒜 Z} : ℝ) := by exact_mod_cast h
      _ ≤ 2 * ((∑ m ∈ Finset.Icc m₀ k, c m * (N - m).choose (k - m) : ℕ) : ℝ) := by gcongr
      _ ≤ _ := by
        push_cast
        gcongr with m hm
        exact h2 m (Finset.mem_Icc.1 hm).2
  have h5 : (1 : ℝ) ≤ 2 * ∑ m ∈ Finset.Icc m₀ k, (c m : ℝ) * (k / N) ^ m := by
    refine le_of_mul_le_mul_right ?_ hC
    rw [one_mul, mul_assoc, Finset.sum_mul]
    simpa only [mul_assoc] using h4
  calc q ^ k / 2 ≤ q ^ k / 2 * (2 * ∑ m ∈ Finset.Icc m₀ k, (c m : ℝ) * (k / N) ^ m) := le_mul_of_one_le_right (by positivity) h5
    _ = ∑ m ∈ Finset.Icc m₀ k, (c m : ℝ) * (q ^ k * (k / N) ^ m) := by rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
    _ ≤ ∑ m ∈ Finset.Icc m₀ k, u ^ m * (c m : ℝ) := Finset.sum_le_sum fun m hm => by
        rw [mul_comm (u ^ m)]; gcongr; exact h3 m (Finset.mem_Icc.1 hm).2

end Finite

variable {d : ℕ} [NeZero d]

open scoped Classical in
/-- **`StR7a`**. Outside `𝒵` the sets and the shifts are replaced by `∅` and `0`. -/
theorem stR7a (hd : 2 ≤ d) : StR7a d := by
  intro K Ω _ μ S ι 𝒵 A F M B ζ hA hF hM h0 h1 hB hc
  have := S.isProbabilityMeasure
  have hh := ST.isSpherePinnedField_iff.1 (A2.isSpherePinnedField_h hd S)
  have hs : ∀ (f : C(Space d, ℝ)) (g : Distr d), (∀ x, ‖x‖ = 1 → f x = 0) → HigherDimLQGMetric.shiftNorm g (-f) = addF g (-f : C(Space d, ℝ)) := fun f g hf => by
    have h2 : ∫ u, (-f) u ∂(HigherDimLQGMetric.unitSphereProb d) = 0 := by
      refine (integral_congr_ae ?_).trans (integral_zero _ _)
      filter_upwards [HigherDimLQGMetric.ae_unitSphereProb_norm_eq_one d] with u hu
      simp [hf u hu]
    rw [HigherDimLQGMetric.shiftNorm, h2, neg_zero, HigherDimLQGMetric.addConst_zero]; rfl
  rcases 𝒵.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp only [Finset.sum_empty]; positivity
  have hM0 : IsCMBounded (d := d) (0 : C(Space d, ℝ)) M := fun φ => by
    have h2 := (abs_nonneg _).trans (hM i₀ hi₀ φ)
    simpa using h2
  let A' : ι → Set (Distr d) := fun i => if i ∈ 𝒵 then A i else ∅
  let F' : ι → C(Space d, ℝ) := fun i => if i ∈ 𝒵 then -F i else 0
  have eA : ∀ i ∈ 𝒵, A' i = A i := fun i hi => ite_eq_left hi
  have eF : ∀ i ∈ 𝒵, F' i = -F i := fun i hi => ite_eq_left hi
  have key := Lit.cameronMartin_completed_counting_of_bound hd hh 𝒵 A' (fun i => ?_) F' (C := M) (fun i => ?_) h0 h1 hB ?_
  · rwa [Finset.sum_congr rfl fun i hi => by rw [eA i hi]] at key
  · by_cases hi : i ∈ 𝒵
    · rw [eA i hi]; exact hA i hi
    · simp only [A', ite_eq_right hi]; exact MeasurableSet.empty.nullMeasurableSet
  · by_cases hi : i ∈ 𝒵
    · rw [eF i hi]; exact A3.isCMBounded_neg' (hM i hi)
    · simp only [F', ite_eq_right hi]; exact hM0
  · filter_upwards [hc] with ω hω
    rwa [Finset.filter_congr fun i hi => by rw [eA i hi, eF i hi, hs (F i) _ (hF i hi)]]

end ChargeContinuity.SkelR
