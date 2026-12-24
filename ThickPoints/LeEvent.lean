import ThickPoints.LeDefs
import ThickPoints.LcMain
import NonposCharge.Proofs.S03Rat
import PositiveQMetric.S03.DistanceLaws

/-!
# L3, the events: all edges at one point at all depths, and the sum of two bands
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge
open scoped NNReal ENNReal

namespace ThickPoints.Le

variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

/-- `H_n = H_k + H_{k,n}` at all points, for all integers `k ≤ n` on one event. -/
theorem ae_split.{w} {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) : ∀ᵐ ω ∂P, ∀ k n : ℕ, k ≤ n → ∀ z, S.H 0 n z ω = S.H 0 k z ω + S.H k n z ω := by
  refine ae_all_iff.2 fun k => ae_all_iff.2 fun n => ?_
  by_cases h : k ≤ n
  · filter_upwards [Proofs.ae_band_add S k.cast_nonneg (Nat.cast_le.2 h)] with ω h1 _ using h1
  · exact ae_of_all _ fun ω h1 => absurd h1 h

/-- **All edges `z + r_k u → z + r_k v`, `k ≤ n`, for all large `n`** (Borel–Cantelli with `Lc.edge_tail`, the general form of L3a). -/
theorem ae_edges.{w} (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hQ : 0 < charge K ξ) {V₀ : Set (Space d)} (ho : IsOpen V₀) (hb : Bornology.IsBounded V₀)
    (hc : Convex ℝ V₀) {u v : Space d} (hu : u ∈ V₀) (hv : v ∈ V₀) (z : Space d) {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) :
    ∀ᵐ ω ∂P, ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ k ≤ n,
      weightedDistanceIn ξ (fun w => S.H k n w ω) ((fun w => z + (2 : ℝ) ^ (-(k : ℝ)) • w) '' V₀) (z + (2 : ℝ) ^ (-(k : ℝ)) • u) (z + (2 : ℝ) ^ (-(k : ℝ)) • v) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) + ξ * charge K ξ * ((n : ℝ) - k) + δ * n)) := by
  rcases eq_or_ne u v with rfl | huv
  · refine ae_of_all _ fun ω δ _ => Eventually.of_forall fun n k _ => ?_
    rw [weightedDistanceIn_self ξ _ (mem_image_of_mem _ hu)]; exact zero_le
  obtain ⟨p, hp, hpQ⟩ : ∃ p : ℝ, 0 < p ∧ p < 2 * charge K ξ / ξ := exists_between (by positivity)
  have key : ∀ δ : ℝ, 0 < δ → ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ k ≤ n,
      weightedDistanceIn ξ (fun w => S.H k n w ω) ((fun w => z + (2 : ℝ) ^ (-(k : ℝ)) • w) '' V₀) (z + (2 : ℝ) ^ (-(k : ℝ)) • u) (z + (2 : ℝ) ^ (-(k : ℝ)) • v) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) + ξ * charge K ξ * ((n : ℝ) - k) + δ * n)) := by
    intro δ hδ
    obtain ⟨C, hC, H1⟩ := Lc.edge_tail.{w} hd K hξ hQ ho hb hc hu hv huv hp hpQ (half_pos hδ)
    let B : ℕ → ℕ → Set Ω := fun n k => {ω | ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) + ξ * charge K ξ * ((n : ℝ) - k) + δ * n)) <
      weightedDistanceIn ξ (fun w => S.H k n w ω) ((fun w => z + (2 : ℝ) ^ (-(k : ℝ)) • w) '' V₀) (z + (2 : ℝ) ^ (-(k : ℝ)) • u) (z + (2 : ℝ) ^ (-(k : ℝ)) • v)}
    set r : ℝ := (2 : ℝ) ^ (-p * (δ / 2)) with hr
    have hr0 : 0 < r := Real.rpow_pos_of_pos two_pos _
    have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by have := mul_pos hp (half_pos hδ); linarith)
    have hB : ∀ n k, k ≤ n → P (B n k) ≤ ENNReal.ofReal (C * r ^ n) := fun n k hk => by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      have h0 := H1 S k j z (δ * (k + j : ℕ))
      have h2 : B (k + j) k = {ω | ENNReal.ofReal ((2 : ℝ) ^ (-((k : ℝ) + j) + ξ * charge K ξ * j + δ * (k + j : ℕ))) <
          weightedDistanceIn ξ (fun x => S.H k ((k : ℝ) + j) x ω) ((fun w => z + (2 : ℝ) ^ (-(k : ℝ)) • w) '' V₀)
            (z + (2 : ℝ) ^ (-(k : ℝ)) • u) (z + (2 : ℝ) ^ (-(k : ℝ)) • v)} := by
        simp only [B, Nat.cast_add, add_sub_cancel_left]
      rw [h2]
      refine h0.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC.le))
      rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have h1 : 0 ≤ p * (δ / 2 * k) := by positivity
      push_cast
      linarith
    have hS : ∀ n, P (⋃ k ∈ Finset.range (n + 1), B n k) ≤ ENNReal.ofReal (((n : ℝ) + 1) * (C * r ^ n)) := fun n => by
      refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k hk => hB n k (by have := Finset.mem_range.1 hk; omega)).trans ?_)
      rw [Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      push_cast; exact le_rfl
    have hsum : Summable fun n : ℕ => ((n : ℝ) + 1) * (C * r ^ n) := by
      have hn : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0.le]
      have h1 := (summable_pow_mul_geometric_of_norm_lt_one 1 hn).mul_left C
      have h2 := (summable_geometric_of_norm_lt_one hn).mul_left C
      refine (h1.add h2).congr fun n => ?_
      simp only [pow_one]; ring
    have h2 := ae_eventually_notMem (ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hS))
    filter_upwards [h2] with ω h3
    filter_upwards [h3] with n h4 k hk
    by_contra h5
    exact h4 (mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le hk))) (not_le.1 h5))
  have h1 : ∀ᵐ ω ∂P, ∀ m : ℕ, _ := ae_all_iff.2 fun m : ℕ => key (1 / ((m : ℝ) + 1)) (by positivity)
  filter_upwards [h1] with ω h2 δ hδ
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  filter_upwards [h2 m] with n h3 k hk
  refine (h3 k hk).trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le one_le_two ?_))
  have := mul_le_mul_of_nonneg_right hm.le (n.cast_nonneg : (0 : ℝ) ≤ n)
  linarith

end ThickPoints.Le
