import PositiveQMetric.S21.BinFields
import PositiveQMetric.S21.CoreChain

/-!
# SV-21.9: the full bin count

Bins = dyadic unit × radius class (window level) × spatial color (`k mod M`):
at most `C_B (log ε⁻¹)²` of them — SV-21.18's `hbins` with exponent `2`.
-/

set_option autoImplicit false
noncomputable section
open Set

namespace PositiveQMetric

/-- The spatial colors `{0,…,M−1}^d`. -/
def s21Colors (d M : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) M

/-- **The full bin count.** -/
theorem s21_full_bin_count {B₀ θ₀ : ℝ} (hB₀ : 0 ≤ B₀) (d M : ℕ) :
    ∃ εMax CB : ℝ, 0 < εMax ∧ 0 ≤ CB ∧ ∀ ε ∈ Ioo 0 εMax,
      ∀ hWfin : (HigherDimLQGMetric.scaleWin ε 1).Finite,
      ((s21DyadicBins B₀ θ₀ ε ×ˢ hWfin.toFinset ×ˢ s21Colors d M).card : ℝ) ≤
        CB * (Real.log ε⁻¹) ^ (2 : ℕ) := by
  obtain ⟨ε₁, CB₁, hε₁, hCB₁, hdy⟩ := s21_dyadic_bin_fields (θ₀ := θ₀) hB₀
  have hl64 : 0 < Real.log 64 := Real.log_pos (by norm_num)
  refine ⟨min ε₁ (Real.exp (-1)), CB₁ * (1 / Real.log 64 + 1) * (M : ℝ) ^ d,
    lt_min hε₁ (Real.exp_pos _), by positivity, fun ε hε hWfin => ?_⟩
  have hε0 : 0 < ε := hε.1
  have hεe : ε < Real.exp (-1) := hε.2.trans_le (min_le_right _ _)
  have hε1 : ε ≤ 1 := hεe.le.trans (by
    have := Real.exp_le_exp.mpr (show (-1 : ℝ) ≤ 0 by norm_num); rwa [Real.exp_zero] at this)
  have hL1 : 1 ≤ Real.log ε⁻¹ := by
    rw [Real.log_inv, le_neg]
    have := Real.log_lt_log hε0 hεe
    rw [Real.log_exp] at this
    linarith
  have hA := (hdy ε ⟨hε0, hε.2.trans_le (min_le_left _ _)⟩).1
  rw [pow_one] at hA
  have hW : (hWfin.toFinset.card : ℝ) ≤ (1 / Real.log 64 + 1) * Real.log ε⁻¹ := by
    have h1 := s21_scaleWin_ncard_le hε0 hε1 one_pos
    rw [Set.ncard_eq_toFinset_card _ hWfin] at h1
    have h2 : Real.logb 64 ε⁻¹ = Real.log ε⁻¹ / Real.log 64 := rfl
    rw [h2] at h1
    have : Real.log ε⁻¹ / Real.log 64 = 1 / Real.log 64 * Real.log ε⁻¹ := by ring
    nlinarith
  have hC : ((s21Colors d M).card : ℝ) = (M : ℝ) ^ d := by
    rw [s21Colors, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Int.card_Ico, sub_zero, Int.toNat_natCast]
    push_cast; ring
  rw [Finset.card_product, Finset.card_product]
  push_cast
  rw [hC]
  have hA0 : (0 : ℝ) ≤ (s21DyadicBins B₀ θ₀ ε).card := Nat.cast_nonneg _
  have hW0 : (0 : ℝ) ≤ hWfin.toFinset.card := Nat.cast_nonneg _
  calc ((s21DyadicBins B₀ θ₀ ε).card : ℝ) * ((hWfin.toFinset.card : ℝ) * (M : ℝ) ^ d)
      ≤ (CB₁ * Real.log ε⁻¹) * (((1 / Real.log 64 + 1) * Real.log ε⁻¹) * (M : ℝ) ^ d) := by
        apply mul_le_mul hA _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hW (by positivity)
    _ = CB₁ * (1 / Real.log 64 + 1) * (M : ℝ) ^ d * Real.log ε⁻¹ ^ (2 : ℕ) := by ring

end PositiveQMetric

#print axioms PositiveQMetric.s21_full_bin_count

namespace PositiveQMetric

/-- **`hq` and `hU` for bins with a radius class** (radius `1`): for `(n, j)` in
`s21DyadicBins × Win(ε,1)`, `q = 2^{-n}` satisfies `0 < q ≤ 1`, `q ≤ ε^{θ₀}`, and the universe of
the class, the grid of mesh `64^j/4` in `‖·‖_∞ ≤ 4`, has `≤ 37^d ε^{-2d}` sites. -/
theorem s21_class_bin_fields {d : ℕ} {B₀ θ₀ ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hWfin : (HigherDimLQGMetric.scaleWin ε 1).Finite) :
    ∀ b ∈ s21DyadicBins B₀ θ₀ ε ×ˢ hWfin.toFinset,
      (0 < (2 : ℝ)⁻¹ ^ b.1 ∧ (2 : ℝ)⁻¹ ^ b.1 ≤ 1 ∧ (2 : ℝ)⁻¹ ^ b.1 ≤ ε ^ θ₀) ∧
      ((((gridIndex d (⌈4 / ((64 : ℝ) ^ b.2 / 4)⌉₊ + 1)).image
        (gridPoint ((64 : ℝ) ^ b.2 / 4))).card : ℕ) : ℝ) ≤ 37 ^ d * ε ^ (-2 * (d : ℝ)) := by
  intro b hb
  obtain ⟨hn, hj⟩ := Finset.mem_product.mp hb
  refine ⟨⟨pow_pos (by norm_num) _, pow_le_one₀ (by norm_num) (by norm_num),
    (Finset.mem_filter.mp hn).2⟩, ?_⟩
  exact s21_label_universe_hU hε hε1 ((Set.Finite.mem_toFinset hWfin).mp hj)

end PositiveQMetric

#print axioms PositiveQMetric.s21_class_bin_fields

namespace PositiveQMetric

/-- **The visited bin with a radius class**: labels `(j, x)` at levels in `W` with unit ratios in
`[ε^{B₀}, ε^{θ₀}]` and unit mass `≥ T` have a bin `(n, j)` of `s21DyadicBins × W` carrying
`≥ T/(2S·#bins)` of mass in the form `N q`, all of whose labels have `qS ≤ s_i ≤ 2qS` and level `j`. -/
theorem s21_visited_class_bin {X : Type*} (F : Finset (ℤ × X)) (sLoc : ℤ × X → ℝ)
    {S T ε B₀ θ₀ : ℝ} (hS : 0 < S) (hT : 0 < T) (hε : 0 < ε) (hε1 : ε < 1) (hB₀ : 0 ≤ B₀)
    (hθ₀ : 0 ≤ θ₀) (W : Finset ℤ) (hW : ∀ i ∈ F, i.1 ∈ W)
    (hrange : ∀ i ∈ F, ε ^ B₀ * S ≤ sLoc i ∧ sLoc i ≤ ε ^ θ₀ * S)
    (hmass : T ≤ ∑ i ∈ F, sLoc i) :
    ∃ b ∈ s21DyadicBins B₀ θ₀ ε ×ˢ W,
      T / (2 * S * ((s21DyadicBins B₀ θ₀ ε ×ˢ W).card : ℝ)) ≤
        ((F.filter (fun i => ((⌈Real.logb 2 (sLoc i / S)⁻¹⌉₊, i.1) : ℕ × ℤ) = b)).card : ℝ) *
          (2 : ℝ)⁻¹ ^ b.1 ∧
      ∀ i ∈ F, ((⌈Real.logb 2 (sLoc i / S)⁻¹⌉₊, i.1) : ℕ × ℤ) = b →
        (2 : ℝ)⁻¹ ^ b.1 * S ≤ sLoc i ∧ sLoc i ≤ 2 * (2 : ℝ)⁻¹ ^ b.1 * S := by
  classical
  let cls : ℤ × X → ℕ × ℤ := fun i => (⌈Real.logb 2 (sLoc i / S)⁻¹⌉₊, i.1)
  have hdy (i : ℤ × X) (hi : i ∈ F) := s18b2_dyadic_index (x := sLoc i / S) hε hε1 hB₀
    ((le_div_iff₀ hS).mpr (hrange i hi).1) ((div_le_iff₀ hS).mpr (hrange i hi).2) hθ₀
  have hbin : ∀ i ∈ F, cls i ∈ s21DyadicBins B₀ θ₀ ε ×ˢ W := by
    intro i hi
    refine Finset.mem_product.mpr ⟨?_, hW i hi⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hdy i hi).2.2.1, (hdy i hi).2.2.2.2⟩
  have hs : ∀ i ∈ F, sLoc i ≤ 2 * (fun b : ℕ × ℤ => (2 : ℝ)⁻¹ ^ b.1) (cls i) * S := by
    intro i hi
    have h := (hdy i hi).2.1
    rwa [div_le_iff₀ hS] at h
  have hFne : F.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    rw [he, Finset.sum_empty] at hmass
    linarith
  obtain ⟨i₀, hi₀⟩ := hFne
  have hne : (s21DyadicBins B₀ θ₀ ε ×ˢ W).Nonempty := ⟨cls i₀, hbin i₀ hi₀⟩
  obtain ⟨b, hb, hineq⟩ := s21_bin_pigeonhole (s21DyadicBins B₀ θ₀ ε ×ˢ W) F cls hbin sLoc
    (fun b : ℕ × ℤ => (2 : ℝ)⁻¹ ^ b.1) hS hne hs hmass
  refine ⟨b, hb, hineq, fun i hi hib => ?_⟩
  have hdi := hdy i hi
  have hn : ⌈Real.logb 2 (sLoc i / S)⁻¹⌉₊ = b.1 := by rw [← hib]
  rw [show ⌈Real.logb 2 (sLoc i / S)⁻¹⌉₊ = b.1 from hn] at hdi
  exact ⟨by have := hdi.1; rwa [le_div_iff₀ hS] at this,
    by have := hdi.2.1; rwa [div_le_iff₀ hS] at this⟩

end PositiveQMetric

#print axioms PositiveQMetric.s21_visited_class_bin

namespace PositiveQMetric

/-- **The class-bin count** (dyadic unit × radius class): `≤ C_B (log ε⁻¹)²`. -/
theorem s21_class_bin_count {B₀ θ₀ : ℝ} (hB₀ : 0 ≤ B₀) (d : ℕ) :
    ∃ εMax CB : ℝ, 0 < εMax ∧ 0 ≤ CB ∧ ∀ ε ∈ Ioo 0 εMax,
      ∀ hWfin : (HigherDimLQGMetric.scaleWin ε 1).Finite,
      ((s21DyadicBins B₀ θ₀ ε ×ˢ hWfin.toFinset).card : ℝ) ≤ CB * (Real.log ε⁻¹) ^ (2 : ℕ) := by
  obtain ⟨εMax, CB, hε, hCB, h⟩ := s21_full_bin_count (θ₀ := θ₀) hB₀ d 1
  refine ⟨εMax, CB, hε, hCB, fun ε hε' hWfin => ?_⟩
  have h1 := h ε hε' hWfin
  have hC1 : (s21Colors d 1).card = 1 := by
    rw [s21Colors, Fintype.card_piFinset, Finset.prod_eq_one]
    intro i _
    simp
  rw [Finset.card_product, Finset.card_product, hC1, mul_one] at h1
  rw [Finset.card_product]
  exact h1

end PositiveQMetric

#print axioms PositiveQMetric.s21_class_bin_count

namespace PositiveQMetric

/-- **Sites of one class bin**: labels of one radius class are determined by their sites, so the
site set `V` of a class bin (SV-21.18's `V ⊆ U ε e (n, j)`) has as many elements as its labels. -/
theorem s21_class_sites_card {X : Type*} [DecidableEq X] (F : Finset (ℤ × X)) (cls : ℤ × X → ℕ × ℤ)
    (hcls : ∀ i, (cls i).2 = i.1) (b : ℕ × ℤ) :
    ((F.filter (fun i => cls i = b)).image Prod.snd).card = (F.filter (fun i => cls i = b)).card := by
  classical
  apply Finset.card_image_of_injOn
  intro i hi i' hi' heq
  have h1 := (Finset.mem_filter.mp hi).2
  have h2 := (Finset.mem_filter.mp hi').2
  have hj : i.1 = i'.1 := by rw [← hcls i, ← hcls i', h1, h2]
  exact Prod.ext hj heq

end PositiveQMetric

#print axioms PositiveQMetric.s21_class_sites_card

namespace PositiveQMetric

/-- **`hout`'s first conjunct for class bins**: from `T/(2S·#bins) ≤ N q` and
`#bins ≤ C_B (log ε⁻¹)²`, `v₀ (log ε⁻¹)^{-2} ≤ N q` with `v₀ = T/(2 S C_B)`. -/
theorem s21_class_v_bound {T S CB ε : ℝ} {nb : ℕ} {Nq : ℝ} (hT : 0 ≤ T) (hS : 0 < S)
    (hCB : 0 < CB) (hε : 0 < ε) (hε1 : ε < 1) (hnb : 0 < nb)
    (hcount : (nb : ℝ) ≤ CB * (Real.log ε⁻¹) ^ (2 : ℕ))
    (hv : T / (2 * S * (nb : ℝ)) ≤ Nq) :
    T / (2 * S * CB) / (Real.log ε⁻¹) ^ 2 ≤ Nq := by
  have hL : 0 < Real.log ε⁻¹ := Real.log_pos ((one_lt_inv₀ hε).mpr hε1)
  have hnb0 : (0 : ℝ) < nb := by exact_mod_cast hnb
  refine le_trans ?_ hv
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have : 2 * S * (nb : ℝ) ≤ 2 * S * CB * Real.log ε⁻¹ ^ 2 := by
    calc 2 * S * (nb : ℝ) ≤ 2 * S * (CB * Real.log ε⁻¹ ^ (2 : ℕ)) :=
          mul_le_mul_of_nonneg_left hcount (by positivity)
      _ = 2 * S * CB * Real.log ε⁻¹ ^ 2 := by ring
  nlinarith

end PositiveQMetric

#print axioms PositiveQMetric.s21_class_v_bound

namespace PositiveQMetric

/-- **`hout`'s count conjuncts for class bins**: for `v₀, θ₀ > 0` and `k`, for all small `ε`, every
class bin `b ∈ s21DyadicBins B₀ θ₀ ε ×ˢ W` with `v₀ (log ε⁻¹)^{-2} ≤ N 2^{-b.1}` has `2k ≤ N`. -/
theorem s21_class_bin_two_k {v₀ θ₀ B₀ : ℝ} (hv₀ : 0 < v₀) (hθ₀ : 0 < θ₀) (k : ℕ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ (W : Finset ℤ) (b : ℕ × ℤ),
      b ∈ s21DyadicBins B₀ θ₀ ε ×ˢ W → ∀ N : ℕ,
      v₀ / (Real.log ε⁻¹) ^ 2 ≤ (N : ℝ) * (2 : ℝ)⁻¹ ^ b.1 → 2 * k ≤ N := by
  obtain ⟨ε₀, hε₀, h⟩ := s21_bin_two_k hv₀ hθ₀ k
  refine ⟨ε₀, hε₀, fun ε hε hεε W b hb N hv => ?_⟩
  have hq := (Finset.mem_filter.mp (Finset.mem_product.mp hb).1).2
  exact h ε hε hεε N b.1 hv hq

end PositiveQMetric

#print axioms PositiveQMetric.s21_class_bin_two_k
