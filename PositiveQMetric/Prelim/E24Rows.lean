import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic

/-! The geometric covariance row estimate used for separated annuli. -/

noncomputable section

open Classical Finset

namespace PositiveQMetric

private theorem e24_half_sum_le_two (s : Finset ℕ) :
    ∑ n ∈ s, (1 / 2 : ℝ) ^ n ≤ 2 := by
  have hs := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have h := hs.sum_le_tsum s (fun n _ => pow_nonneg (by norm_num) n)
  have he : ∑' n : ℕ, (1 / 2 : ℝ) ^ n = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
    norm_num
  exact h.trans_eq he

/-- The geometric covariance matrix has a row bound independent of the
number of labels. The harmless bound four includes both half rows. -/
theorem e24_half_distance_row (s : Finset ℕ) (i : ℕ) :
    ∑ j ∈ s, (1 / 2 : ℝ) ^ Nat.dist i j ≤ 4 := by
  let lo := s.filter (fun j => j ≤ i)
  let hi := s.filter (fun j => ¬ j ≤ i)
  have hlo : ∑ j ∈ lo, (1 / 2 : ℝ) ^ Nat.dist i j ≤ 2 := by
    have he : ∑ n ∈ lo.image (fun j => i-j), (1 / 2 : ℝ)^n =
        ∑ j ∈ lo, (1 / 2 : ℝ)^Nat.dist i j := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro j hj
        rw [Nat.dist_eq_sub_of_le_right (Finset.mem_filter.1 hj).2]
      · intro j hj k hk heq
        change i-j = i-k at heq
        have hj' := (Finset.mem_filter.1 hj).2
        have hk' := (Finset.mem_filter.1 hk).2
        omega
    rw [← he]
    exact e24_half_sum_le_two _
  have hhi : ∑ j ∈ hi, (1 / 2 : ℝ) ^ Nat.dist i j ≤ 2 := by
    have he : ∑ n ∈ hi.image (fun j => j-i), (1 / 2 : ℝ)^n =
        ∑ j ∈ hi, (1 / 2 : ℝ)^Nat.dist i j := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro j hj
        rw [Nat.dist_eq_sub_of_le (by have := (Finset.mem_filter.1 hj).2; omega)]
      · intro j hj k hk heq
        change j-i = k-i at heq
        have hj' := (Finset.mem_filter.1 hj).2
        have hk' := (Finset.mem_filter.1 hk).2
        omega
    rw [← he]
    exact e24_half_sum_le_two _
  have he := Finset.sum_filter_add_sum_filter_not s (fun j => j ≤ i)
    (fun j => (1 / 2 : ℝ)^Nat.dist i j)
  change (∑ j ∈ lo, _) + (∑ j ∈ hi, _) = _ at he
  linarith

/-- Finite-index version, ready for the Gaussian covariance matrix. -/
theorem e24_half_distance_fin_row {N : ℕ} (i : Fin N) {A : ℝ} (hA : 0 ≤ A) :
    ∑ j : Fin N, A * (1 / 2 : ℝ)^Nat.dist i.val j.val ≤ 4*A := by
  rw [← Finset.mul_sum]
  have he : (∑ j : Fin N, (1 / 2 : ℝ)^Nat.dist i.val j.val) =
      ∑ j ∈ Finset.range N, (1 / 2 : ℝ)^Nat.dist i.val j :=
    Fin.sum_univ_eq_sum_range (fun j : ℕ => (1 / 2 : ℝ)^Nat.dist i.val j) N
  rw [he]
  nlinarith [e24_half_distance_row (Finset.range N) i.val]

/-- Successive geometric separation implies decay across the index gap. -/
theorem e24_decay_of_step {N : ℕ} {q : ℝ} (hq : 0 ≤ q) (r : Fin N → ℝ)
    (hstep : ∀ (i : Fin N) (h : i.val+1<N), r ⟨i.val+1,h⟩ ≤ q*r i) :
    ∀ i j : Fin N, i<j → r j ≤ q^(j.val-i.val)*r i := by
  have hb : ∀ n (hn : n<N) (i : Fin N), i.val≤n → r ⟨n,hn⟩ ≤ q^(n-i.val)*r i := by
    intro n
    induction n with
    | zero =>
      intro hn i hi
      have he : i = ⟨0,hn⟩ := Fin.ext (by change i.val = 0; omega)
      subst i
      simp
    | succ n ih =>
      intro hn i hi
      by_cases he : i.val=n+1
      · have he' : i = ⟨n+1,hn⟩ := Fin.ext he
        subst i
        simp
      · have hi' : i.val≤n := by omega
        have hn' : n<N := by omega
        have ht := (hstep ⟨n,hn'⟩ hn).trans
          (mul_le_mul_of_nonneg_left (ih hn' i hi') hq)
        have hd : n+1-i.val = (n-i.val)+1 := by omega
        simpa only [hd, pow_succ, mul_assoc, mul_left_comm, mul_comm] using ht
  exact fun i j hij => hb j.val j.2 i hij.le

/-- Radius ratios become geometric covariance entries, uniformly in the
physical sizes of the radii. -/
theorem e24_radius_ratio {N : ℕ} (r : Fin N → ℝ) (hr : ∀ i, 0<r i)
    (hdecay : ∀ i j, i<j → r j ≤ (1/2:ℝ)^(j.val-i.val)*r i) (i j : Fin N) :
    min (r i) (r j) / max (r i) (r j) ≤ (1/2:ℝ)^Nat.dist i.val j.val := by
  have ho (i j : Fin N) (hij : i<j) :
      min (r i) (r j) / max (r i) (r j) ≤ (1/2:ℝ)^(j.val-i.val) := by
    have hpow : (1/2:ℝ)^(j.val-i.val) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hle : r j ≤ r i := (hdecay i j hij).trans
      ((mul_le_mul_of_nonneg_right hpow (hr i).le).trans_eq (one_mul _))
    rw [min_eq_right hle, max_eq_left hle, div_le_iff₀ (hr i)]
    exact hdecay i j hij
  rcases lt_trichotomy i j with hij | rfl | hji
  · simpa only [Nat.dist_eq_sub_of_le hij.le] using ho i j hij
  · simp [(hr i).ne']
  · simpa only [min_comm, max_comm, Nat.dist_eq_sub_of_le_right hji.le] using ho j i hji

/-- A fixed separation of at least one dyadic unit gives the covariance
index decay. This retains the stronger gap separately for footprint geometry. -/
theorem e24_decay_of_separation {N L : ℕ} (hL : 1≤L)
    (r : Fin N → ℝ) (hr : ∀ i, 0≤r i)
    (hgap : ∀ i j, i<j → r j ≤ (1/2:ℝ)^L*r i) :
    ∀ i j, i<j → r j ≤ (1/2:ℝ)^(j.val-i.val)*r i := by
  apply e24_decay_of_step (by norm_num)
  intro i hi
  have hij : i < (⟨i.val+1,hi⟩ : Fin N) := by change i.val < i.val + 1; omega
  refine (hgap i ⟨i.val+1,hi⟩ hij).trans ?_
  apply mul_le_mul_of_nonneg_right _ (hr i)
  simpa using pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/2)
    (by norm_num : (1/2:ℝ)≤1) hL

end PositiveQMetric
