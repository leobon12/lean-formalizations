import ConformalDimension.Radial.AnchorsXi

/-!
# Adaptive radial anchors (blueprint B, §B7): the pathwise decomposition of `Σ_n Ξ_{S_n}`

Deterministic part of Lemma B7.1. For anchors `s_0, …, s_{N−1}` with `s_{m+1} ≥ s_m + 1`, a path `w` and paths `v_m`
agreeing with `w` on `[s_m, s_{m+1}]` (on `[s_{N−1}, ∞)` for the last one),

  `Σ_{n<N} Ξ_{s_n}(w) ≤ C_dec Σ_{m<N} Ξ_{s_m}(v_m)`   (`sum_xiE_le_decomp`, in `ℝ≥0∞`),

`C_dec = e(1 + e)(1 − e^{−1})^{−2}`. In the application `v_m` is the forward path stopped at `S_{m+1}`, so the `m`-th
term is `𝔊_{S_{m+1}}`-measurable and is dominated by `Ξ_{S_m}(w)`, a functional of the increments after `S_m`.

Proof: every window `[s_n + l, s_n + l + 1]` is cut at the anchors it contains (`clampSeq`, `oscR_le_sum_chain`); the
piece in `[s_m, s_{m+1}]` lies in the two consecutive `s_m`-aligned windows `j, j+1` with `j = ⌊c_m − s_m⌋₊`, and
`j + (s_m − s_n) − 1 < l` (`ofReal_exp_mul_oscR_piece_le`); summing the weights `e^{−l}` over `l` with this constraint
gives `≤ e (1 − e^{−1})^{−1} e^{−j} e^{−(s_m − s_n)}` (`tsum_ite_exp_le`), and `Σ_{n≤m} e^{−(s_m − s_n)} ≤ (1 − e^{−1})^{−1}`
by the separation.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace ConformalDimension.Radial

/-- Chain inequality for oscillations along a monotone sequence of points. -/
theorem oscR_le_sum_chain (w : C(ℝ, ℝ)) {c : ℕ → ℝ} (hc : Monotone c) (n : ℕ) :
    ∀ k : ℕ, oscR w (c n) (c (n + k)) ≤ ∑ m ∈ Finset.Ico n (n + k), oscR w (c m) (c (m + 1))
  | 0 => by simp [oscR_of_le le_rfl]
  | k + 1 => by
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega)]
    exact (oscR_le_add w (hc (by omega)) (hc (by omega))).trans
      (add_le_add (oscR_le_sum_chain w hc n k) le_rfl)

/-- `r = e^{−1}` in `ℝ≥0∞`; `(1 − r)⁻¹ < ∞`. -/
theorem inv_one_sub_exp_neg_one_lt_top : (1 - ENNReal.ofReal (Real.exp (-1)))⁻¹ < ∞ := by
  refine ENNReal.inv_lt_top.2 (tsub_pos_of_lt ?_)
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (Real.exp_lt_one_iff.2 (by norm_num))

/-- **Geometric tail**: `Σ_{l ∈ ℕ, l > y} e^{−l} ≤ e^{−y} (1 − e^{−1})^{−1}` for every real `y`. -/
theorem tsum_ite_exp_le (y : ℝ) :
    ∑' l : ℕ, (if y < l then ENNReal.ofReal (Real.exp (-(l : ℝ))) else 0) ≤
      ENNReal.ofReal (Real.exp (-y)) * (1 - ENNReal.ofReal (Real.exp (-1)))⁻¹ := by
  classical
  set r := ENNReal.ofReal (Real.exp (-1))
  set L := ⌈y⌉₊
  have hpow : ∀ l : ℕ, ENNReal.ofReal (Real.exp (-(l : ℝ))) = r ^ l := fun l => by
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]; ring_nf
  set g : ℕ → ℝ≥0∞ := fun l => if L ≤ l then r ^ l else 0
  have h1 : ∀ l : ℕ, (if y < l then ENNReal.ofReal (Real.exp (-(l : ℝ))) else 0) ≤ g l := fun l => by
    by_cases hl : y < l
    · have hL : L ≤ l := Nat.ceil_le.2 hl.le
      simp only [g, hl, hL, ↓reduceIte, hpow, le_refl]
    · simp only [hl, ↓reduceIte]; exact bot_le
  have h2 : ∑' l : ℕ, g l = r ^ L * (1 - r)⁻¹ := by
    have hinj : Function.Injective fun k : ℕ => L + k := fun a b h => by simpa using h
    have hsupp : Function.support g ⊆ Set.range fun k : ℕ => L + k := fun l hl => by
      have : L ≤ l := by
        by_contra h
        exact hl (by simp only [g, h, ↓reduceIte])
      exact ⟨l - L, by simp only; omega⟩
    rw [← hinj.tsum_eq hsupp]
    simp only [g, le_add_iff_nonneg_right, zero_le, ↓reduceIte, pow_add]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have h3 : r ^ L ≤ ENNReal.ofReal (Real.exp (-y)) := by
    rw [← hpow]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg (Nat.le_ceil y)))
  calc ∑' l : ℕ, (if y < l then ENNReal.ofReal (Real.exp (-(l : ℝ))) else 0) ≤ ∑' l : ℕ, g l :=
        ENNReal.tsum_le_tsum h1
    _ = r ^ L * (1 - r)⁻¹ := h2
    _ ≤ _ := mul_le_mul' h3 le_rfl

/-- The clamped anchors: `c_m = min(max(s_m, x), x + 1)` for `m < N`, `c_m = x + 1` for `m ≥ N`. -/
noncomputable def clampSeq (s : ℕ → ℝ) (N : ℕ) (x : ℝ) (m : ℕ) : ℝ :=
  if m < N then min (max (s m) x) (x + 1) else x + 1

theorem clampSeq_le (s : ℕ → ℝ) (N : ℕ) (x : ℝ) (m : ℕ) : clampSeq s N x m ≤ x + 1 := by
  unfold clampSeq; split_ifs
  · exact min_le_right _ _
  · exact le_rfl

theorem monotone_clampSeq {s : ℕ → ℝ} {N : ℕ} (hs : ∀ m, m + 1 < N → s m ≤ s (m + 1)) (x : ℝ) :
    Monotone (clampSeq s N x) := by
  refine monotone_nat_of_le_succ fun m => ?_
  unfold clampSeq
  by_cases h1 : m + 1 < N
  · have hm : m < N := by omega
    simp only [hm, h1, ↓reduceIte]
    exact min_le_min_right _ (max_le_max_right _ (hs m h1))
  · simp only [h1, ↓reduceIte]
    split_ifs
    · exact min_le_right _ _
    · exact le_rfl

/-- Separation gives `s_n + (m − n) ≤ s_m` for `n ≤ m < N`. -/
theorem le_of_sep {s : ℕ → ℝ} {N : ℕ} (hsep : ∀ m, m + 1 < N → s m + 1 ≤ s (m + 1)) {n m : ℕ} (hnm : n ≤ m)
    (hm : m < N) : s n + ((m : ℝ) - n) ≤ s m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction k with
  | zero => simp
  | succ k ih =>
    have h := hsep (n + k) (by omega)
    have h2 := ih (by omega) (by omega)
    have e : n + (k + 1) = n + k + 1 := by omega
    rw [e]
    push_cast at h2 ⊢
    linarith

/-- **One piece of a window** (Step B): the piece of `[s_n + l, s_n + l + 1]` in `[c_m, c_{m+1}]` is covered by the
two `s_m`-aligned windows `j, j+1`, `j = ⌊c_m − s_m⌋₊`, and then `j + (s_m − s_n) − 1 < l`. -/
theorem ofReal_exp_mul_oscR_piece_le {s : ℕ → ℝ} {N : ℕ} (hsep : ∀ m, m + 1 < N → s m + 1 ≤ s (m + 1))
    (w v : C(ℝ, ℝ)) {n m : ℕ} (hnm : n ≤ m) (hmN : m < N) (l : ℕ)
    (hv : ∀ x, s m ≤ x → (m + 1 < N → x ≤ s (m + 1)) → v x = w x) :
    ENNReal.ofReal (Real.exp (-(l : ℝ)) *
        oscR w (clampSeq s N (s n + l) m) (clampSeq s N (s n + l) (m + 1))) ≤
      ∑' j : ℕ, if (j : ℝ) + (s m - s n) - 1 < l then
        ENNReal.ofReal (Real.exp (-(l : ℝ))) *
          ENNReal.ofReal (oscR v (s m + j) (s m + j + 1) + oscR v (s m + j + 1) (s m + j + 2)) else 0 := by
  set x := s n + l
  set c := clampSeq s N x
  have hsnm : s n ≤ s m := by
    have h1 := le_of_sep hsep hnm hmN
    have h2 : (0 : ℝ) ≤ (m : ℝ) - n := by rw [sub_nonneg]; exact_mod_cast hnm
    linarith
  have hcm : c m = min (max (s m) x) (x + 1) := by simp only [c, clampSeq, hmN, ↓reduceIte]
  have hc1 : c (m + 1) ≤ x + 1 := clampSeq_le s N x (m + 1)
  by_cases hnd : c m < c (m + 1)
  · have hcm' : c m = max (s m) x := by
      rw [hcm]
      refine min_eq_left ?_
      by_contra h
      push Not at h
      have : c m = x + 1 := by rw [hcm, min_eq_right h.le]
      linarith
    have hcsm : s m ≤ c m := by rw [hcm']; exact le_max_left _ _
    have hcx : x ≤ c m := by rw [hcm']; exact le_max_right _ _
    have hc1s : m + 1 < N → c (m + 1) ≤ s (m + 1) := fun h => by
      have e : c (m + 1) = min (max (s (m + 1)) x) (x + 1) := by simp only [c, clampSeq, h, ↓reduceIte]
      rcases le_total x (s (m + 1)) with h' | h'
      · rw [e, max_eq_left h']; exact min_le_left _ _
      · exfalso
        rw [e, max_eq_right h', min_eq_left (by linarith)] at hnd
        linarith
    set j := ⌊c m - s m⌋₊
    have hj1 : (j : ℝ) ≤ c m - s m := Nat.floor_le (sub_nonneg.2 hcsm)
    have hj2 : c m - s m < j + 1 := Nat.lt_floor_add_one _
    have hcond : (j : ℝ) + (s m - s n) - 1 < l := by
      have : c m - s n - 1 < l := by simp only [x] at hc1; linarith
      linarith
    have hosc : oscR w (c m) (c (m + 1)) ≤
        oscR v (s m + j) (s m + j + 1) + oscR v (s m + j + 1) (s m + j + 2) := by
      have e : oscR w (c m) (c (m + 1)) = oscR v (c m) (c (m + 1)) :=
        (oscR_congr fun y hy => hv y (hcsm.trans hy.1) fun h => hy.2.trans (hc1s h)).symm
      rw [e]
      refine (oscR_mono v (α := s m + j) (β := s m + j + 2) (by linarith) (by linarith)).trans ?_
      have h2 : s m + j + 2 = s m + j + 1 + 1 := by ring
      rw [h2]
      exact oscR_le_add v (by linarith) (by linarith)
    refine le_trans ?_ (ENNReal.le_tsum j)
    simp only [hcond, ↓reduceIte]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hosc (Real.exp_pos _).le)
  · push Not at hnd
    rw [oscR_of_le hnd, mul_zero, ENNReal.ofReal_zero]
    exact bot_le

/-- **Summation over `l`** (Step C): `Σ_l Σ_j 1[j + δ − 1 < l] e^{−l} G_j ≤ e e^{−δ} (1 − e^{−1})^{−1} Σ_j e^{−j} G_j`. -/
theorem tsum_tsum_ite_le (δ : ℝ) (G : ℕ → ℝ≥0∞) :
    ∑' l : ℕ, ∑' j : ℕ, (if (j : ℝ) + δ - 1 < l then ENNReal.ofReal (Real.exp (-(l : ℝ))) * G j else 0) ≤
      ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal (Real.exp (-δ)) * (1 - ENNReal.ofReal (Real.exp (-1)))⁻¹ *
        ∑' j : ℕ, ENNReal.ofReal (Real.exp (-(j : ℝ))) * G j := by
  rw [ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun j => ?_
  have e : ∀ l : ℕ, (if (j : ℝ) + δ - 1 < l then ENNReal.ofReal (Real.exp (-(l : ℝ))) * G j else 0) =
      (if (j : ℝ) + δ - 1 < l then ENNReal.ofReal (Real.exp (-(l : ℝ))) else 0) * G j := fun l => by
    split_ifs <;> simp
  rw [tsum_congr e, ENNReal.tsum_mul_right]
  refine (mul_le_mul' (tsum_ite_exp_le _) le_rfl).trans (le_of_eq ?_)
  have e2 : ENNReal.ofReal (Real.exp (-((j : ℝ) + δ - 1))) =
      ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal (Real.exp (-δ)) * ENNReal.ofReal (Real.exp (-(j : ℝ))) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add,
      ← Real.exp_add]
    congr 2; ring
  rw [e2]
  ring

/-- `Σ_j e^{−j} (o_j + o_{j+1}) ≤ (1 + e) Ξ_t(v)`, `o_j = osc_{[t+j, t+j+1]} v`. -/
theorem tsum_exp_mul_oscR_pair_le (v : C(ℝ, ℝ)) (t : ℝ) :
    ∑' j : ℕ, ENNReal.ofReal (Real.exp (-(j : ℝ))) *
        ENNReal.ofReal (oscR v (t + j) (t + j + 1) + oscR v (t + j + 1) (t + j + 2)) ≤
      ENNReal.ofReal (1 + Real.exp 1) * xiE v t := by
  set f : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal (Real.exp (-(j : ℝ)) * oscR v (t + j) (t + j + 1))
  have e1 : ∀ j : ℕ, ENNReal.ofReal (Real.exp (-(j : ℝ))) *
      ENNReal.ofReal (oscR v (t + j) (t + j + 1) + oscR v (t + j + 1) (t + j + 2)) =
        f j + ENNReal.ofReal (Real.exp 1) * f (j + 1) := fun j => by
    have h1 : oscR v (t + ((j + 1 : ℕ) : ℝ)) (t + ((j + 1 : ℕ) : ℝ) + 1) = oscR v (t + j + 1) (t + j + 2) := by
      congr 1 <;> push_cast <;> ring
    have h2 : Real.exp (-(j : ℝ)) = Real.exp 1 * Real.exp (-((j + 1 : ℕ) : ℝ)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have hA : ENNReal.ofReal (Real.exp (-(j : ℝ))) * ENNReal.ofReal (oscR v (t + j) (t + j + 1)) = f j := by
      simp only [f]; rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    have hB : ENNReal.ofReal (Real.exp (-(j : ℝ))) * ENNReal.ofReal (oscR v (t + j + 1) (t + j + 2)) =
        ENNReal.ofReal (Real.exp 1) * f (j + 1) := by
      simp only [f]
      rw [h1, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc,
        ← h2]
    rw [ENNReal.ofReal_add (oscR_nonneg _ _ _) (oscR_nonneg _ _ _), mul_add, hA, hB]
  rw [tsum_congr e1, ENNReal.tsum_add, ENNReal.tsum_mul_left]
  have h3 : ∑' j : ℕ, f (j + 1) ≤ ∑' j : ℕ, f j :=
    ENNReal.tsum_comp_le_tsum_of_injective (fun a b h => Nat.succ_injective h) f
  have hx : ∑' j : ℕ, f j = xiE v t := rfl
  rw [hx] at h3 ⊢
  calc xiE v t + ENNReal.ofReal (Real.exp 1) * ∑' j : ℕ, f (j + 1)
      ≤ xiE v t + ENNReal.ofReal (Real.exp 1) * xiE v t := add_le_add le_rfl (mul_le_mul' le_rfl h3)
    _ = ENNReal.ofReal (1 + Real.exp 1) * xiE v t := by
        rw [ENNReal.ofReal_add zero_le_one (Real.exp_pos _).le, ENNReal.ofReal_one]; ring

/-- `Σ_{n ≤ m} e^{−(s_m − s_n)} ≤ (1 − e^{−1})^{−1}` under the separation. -/
theorem sum_exp_neg_sub_le {s : ℕ → ℝ} {N : ℕ} (hsep : ∀ m, m + 1 < N → s m + 1 ≤ s (m + 1)) {m : ℕ}
    (hm : m < N) :
    ∑ n ∈ Finset.range (m + 1), ENNReal.ofReal (Real.exp (-(s m - s n))) ≤
      (1 - ENNReal.ofReal (Real.exp (-1)))⁻¹ := by
  set r := ENNReal.ofReal (Real.exp (-1))
  have h1 : ∀ n ∈ Finset.range (m + 1), ENNReal.ofReal (Real.exp (-(s m - s n))) ≤ r ^ (m - n) := by
    intro n hn
    have hnm : n ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
    have := le_of_sep hsep hnm hm
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    rw [Nat.cast_sub hnm]
    linarith
  calc ∑ n ∈ Finset.range (m + 1), ENNReal.ofReal (Real.exp (-(s m - s n)))
      ≤ ∑ n ∈ Finset.range (m + 1), r ^ (m - n) := Finset.sum_le_sum h1
    _ = ∑ k ∈ Finset.range (m + 1), r ^ k := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun k hk => ?_
        congr 1
        have := Finset.mem_range.1 hk
        omega
    _ ≤ ∑' k : ℕ, r ^ k := ENNReal.sum_le_tsum _
    _ = (1 - r)⁻¹ := ENNReal.tsum_geometric r

/-- The decomposition constant `C_dec = e(1 + e)(1 − e^{−1})^{−2}`. -/
noncomputable def decompC : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp 1) * (1 - ENNReal.ofReal (Real.exp (-1)))⁻¹ * ENNReal.ofReal (1 + Real.exp 1) *
    (1 - ENNReal.ofReal (Real.exp (-1)))⁻¹

theorem decompC_lt_top : decompC < ∞ := by
  unfold decompC
  have h := inv_one_sub_exp_neg_one_lt_top
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)
    ENNReal.ofReal_lt_top) h

/-- **Pathwise decomposition** (Lemma B7.1, deterministic part): with `s_{m+1} ≥ s_m + 1` and `v_m = w` on
`[s_m, s_{m+1}]` (on `[s_{N−1}, ∞)` for `m = N − 1`), `Σ_{n<N} Ξ_{s_n}(w) ≤ C_dec Σ_{m<N} Ξ_{s_m}(v_m)`. -/
theorem sum_xiE_le_decomp {s : ℕ → ℝ} {N : ℕ} (hsep : ∀ m, m + 1 < N → s m + 1 ≤ s (m + 1))
    (w : C(ℝ, ℝ)) (v : ℕ → C(ℝ, ℝ))
    (hv : ∀ m < N, ∀ x, s m ≤ x → (m + 1 < N → x ≤ s (m + 1)) → v m x = w x) :
    ∑ n ∈ Finset.range N, xiE w (s n) ≤ decompC * ∑ m ∈ Finset.range N, xiE (v m) (s m) := by
  set r := ENNReal.ofReal (Real.exp (-1))
  have hs : ∀ m, m + 1 < N → s m ≤ s (m + 1) := fun m h => by have := hsep m h; linarith
  set G : ℕ → ℕ → ℝ≥0∞ := fun m j =>
    ENNReal.ofReal (oscR (v m) (s m + j) (s m + j + 1) + oscR (v m) (s m + j + 1) (s m + j + 2))
  -- per anchor `n`
  have hn : ∀ n ∈ Finset.range N, xiE w (s n) ≤ ∑ m ∈ Finset.Ico n N,
      ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal (Real.exp (-(s m - s n))) * (1 - r)⁻¹ *
        (ENNReal.ofReal (1 + Real.exp 1) * xiE (v m) (s m)) := by
    intro n hnN
    have hnN' : n < N := Finset.mem_range.1 hnN
    -- each window is cut at the anchors
    have hwin : ∀ l : ℕ, ENNReal.ofReal (Real.exp (-(l : ℝ)) * oscR w (s n + l) (s n + l + 1)) ≤
        ∑ m ∈ Finset.Ico n N, ∑' j : ℕ, if (j : ℝ) + (s m - s n) - 1 < l then
          ENNReal.ofReal (Real.exp (-(l : ℝ))) * G m j else 0 := by
      intro l
      set c := clampSeq s N (s n + l)
      have hc : Monotone c := monotone_clampSeq hs _
      have hcn : c n = s n + l := by
        simp only [c, clampSeq, hnN', ↓reduceIte]
        rw [max_eq_right (by have : (0 : ℝ) ≤ l := Nat.cast_nonneg l; linarith), min_eq_left (by linarith)]
      have hcN : c N = s n + l + 1 := by simp only [c, clampSeq, lt_irrefl, ↓reduceIte]
      have hchain := oscR_le_sum_chain w hc n (N - n)
      rw [Nat.add_sub_cancel' hnN'.le, hcn, hcN] at hchain
      calc ENNReal.ofReal (Real.exp (-(l : ℝ)) * oscR w (s n + l) (s n + l + 1))
          ≤ ENNReal.ofReal (Real.exp (-(l : ℝ)) * ∑ m ∈ Finset.Ico n N, oscR w (c m) (c (m + 1))) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hchain (Real.exp_pos _).le)
        _ = ∑ m ∈ Finset.Ico n N, ENNReal.ofReal (Real.exp (-(l : ℝ)) * oscR w (c m) (c (m + 1))) := by
            rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun m _ =>
              mul_nonneg (Real.exp_pos _).le (oscR_nonneg _ _ _)]
        _ ≤ _ := Finset.sum_le_sum fun m hm => by
            have hm' := Finset.mem_Ico.1 hm
            exact ofReal_exp_mul_oscR_piece_le hsep w (v m) hm'.1 hm'.2 l (hv m hm'.2)
    calc xiE w (s n) = ∑' l : ℕ, ENNReal.ofReal (Real.exp (-(l : ℝ)) * oscR w (s n + l) (s n + l + 1)) := rfl
      _ ≤ ∑' l : ℕ, ∑ m ∈ Finset.Ico n N, ∑' j : ℕ, (if (j : ℝ) + (s m - s n) - 1 < l then
            ENNReal.ofReal (Real.exp (-(l : ℝ))) * G m j else 0) := ENNReal.tsum_le_tsum hwin
      _ = ∑ m ∈ Finset.Ico n N, ∑' l : ℕ, ∑' j : ℕ, (if (j : ℝ) + (s m - s n) - 1 < l then
            ENNReal.ofReal (Real.exp (-(l : ℝ))) * G m j else 0) :=
          Summable.tsum_finsetSum fun _ _ => ENNReal.summable
      _ ≤ ∑ m ∈ Finset.Ico n N, ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal (Real.exp (-(s m - s n))) *
            (1 - r)⁻¹ * (ENNReal.ofReal (1 + Real.exp 1) * xiE (v m) (s m)) := by
          refine Finset.sum_le_sum fun m _ => (tsum_tsum_ite_le _ _).trans ?_
          exact mul_le_mul' le_rfl (tsum_exp_mul_oscR_pair_le (v m) (s m))
  calc ∑ n ∈ Finset.range N, xiE w (s n)
      ≤ ∑ n ∈ Finset.range N, ∑ m ∈ Finset.Ico n N, ENNReal.ofReal (Real.exp 1) *
          ENNReal.ofReal (Real.exp (-(s m - s n))) * (1 - r)⁻¹ *
            (ENNReal.ofReal (1 + Real.exp 1) * xiE (v m) (s m)) := Finset.sum_le_sum hn
    _ = ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range (m + 1), ENNReal.ofReal (Real.exp 1) *
          ENNReal.ofReal (Real.exp (-(s m - s n))) * (1 - r)⁻¹ *
            (ENNReal.ofReal (1 + Real.exp 1) * xiE (v m) (s m)) := by
        rw [Finset.range_eq_Ico, Finset.sum_Ico_Ico_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.range_eq_Ico]
    _ = ∑ m ∈ Finset.range N, ENNReal.ofReal (Real.exp 1) * (1 - r)⁻¹ * ENNReal.ofReal (1 + Real.exp 1) *
          xiE (v m) (s m) * ∑ n ∈ Finset.range (m + 1), ENNReal.ofReal (Real.exp (-(s m - s n))) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        ring
    _ ≤ ∑ m ∈ Finset.range N, ENNReal.ofReal (Real.exp 1) * (1 - r)⁻¹ * ENNReal.ofReal (1 + Real.exp 1) *
          xiE (v m) (s m) * (1 - r)⁻¹ :=
        Finset.sum_le_sum fun m hm => mul_le_mul' le_rfl (sum_exp_neg_sub_le hsep (Finset.mem_range.1 hm))
    _ = decompC * ∑ m ∈ Finset.range N, xiE (v m) (s m) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [decompC, r]
        ring

end ConformalDimension.Radial
