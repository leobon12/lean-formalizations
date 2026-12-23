import NonposCharge.Proofs.S08MeanHyp
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Proposition 8.5 (`prop:conc`), part 16: the sum over the scales, numerics

`bsc` is the bound for the scale `i`, without the term with `dl`. `sum_bsc`: `Σ_{i<n} bsc i ≤ C (s+1)`, if `m ≤ s`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set

namespace NonposCharge.Proofs.Mean

/-- the first scale at which the logarithm helps -/
def k0 (d b m : ℕ) : ℕ := 4 * ((m + 3) * d + b) + 1

/-- the first scale at which Proposition 8.2 is used -/
def kT (d b j m : ℕ) (C s : ℝ) : ℕ := k0 d b m + 2 * j + ⌈4 * (C + 1) * Real.exp s⌉₊

/-- the bound for one scale -/
def bsc (d b j q m n : ℕ) (C₀ C v ρ s : ℝ) (i : ℕ) : ℝ :=
  (if i < k0 d b m then 2 * C₀ else 0) + 2 * v * (1 / 2) ^ i + (if i < kT d b j m C s then 12 * C₀ * (i : ℝ)⁻¹ else 0) + (if n ≤ i + q then 2 * C₀ else 0) +
    (if kT d b j m C s ≤ i then 24 * C₀ * C * Real.exp s * ((i : ℝ) ^ 2)⁻¹ else 0) + 36 * C₀ * C * (((i : ℝ) ^ 3 + 1) * ρ ^ i)

theorem sum_inv_le {T : ℕ} (hT : 1 ≤ T) : ∑ i ∈ Finset.range T, (i : ℝ)⁻¹ ≤ 1 + Real.log T := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hT
  rw [Finset.sum_range_succ']
  have h := harmonic_le_one_add_log t
  rw [harmonic] at h
  push_cast at h
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, inv_zero, add_zero]
  refine h.trans (add_le_add le_rfl ?_)
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · exact Real.log_le_log (by exact_mod_cast ht) (by linarith)

theorem sum_ite_le {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (T n : ℕ) : ∑ i ∈ Finset.range n, (if i < T then f i else 0) ≤ ∑ i ∈ Finset.range T, f i := by
  rw [← Finset.sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => Finset.mem_range.2 (Finset.mem_filter.1 hi).2) fun i _ _ => hf i

theorem sum_bsc (d b j q : ℕ) {C₀ C v ρ : ℝ} (hC₀ : 0 ≤ C₀) (hC : 0 ≤ C) (hv : 0 ≤ v) (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ (m n : ℕ) (s : ℝ), 1 ≤ s → (m : ℝ) ≤ s → ∑ i ∈ Finset.range n, bsc d b j q m n C₀ C v ρ s i ≤ A * (s + 1) := by
  have hsum : Summable fun i : ℕ => ((i : ℝ) ^ 3 + 1) * ρ ^ i := by
    have hρ : ‖ρ‖ < 1 := by rwa [Real.norm_of_nonneg h0]
    refine ((summable_pow_mul_geometric_of_norm_lt_one 3 hρ).add (summable_geometric_of_lt_one h0 h1)).congr fun i => ?_
    ring
  set Γ := ∑' i : ℕ, ((i : ℝ) ^ 3 + 1) * ρ ^ i with hΓ
  have hΓ0 : 0 ≤ Γ := tsum_nonneg fun i => by positivity
  set A₁ : ℝ := 4 * (4 * d + b) + 2 + 2 * j + 4 * (C + 1) with hA₁
  have hA₁1 : 1 ≤ A₁ := by
    have : (0 : ℝ) ≤ 4 * (4 * d + b) + 2 * j := by positivity
    linarith
  refine ⟨2 * C₀ * (4 * (4 * d + b) + 1) + 4 * v + 12 * C₀ * (1 + A₁) + 2 * C₀ * q + 48 * C₀ * C + 36 * C₀ * C * Γ + 1, by positivity, fun m n s hs hm => ?_⟩
  have hes : s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
  have hes1 : 1 ≤ Real.exp s := hs.trans hes
  have hd0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have hb0 : (0 : ℝ) ≤ b := b.cast_nonneg
  have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
  have hk0 : (k0 d b m : ℝ) ≤ (4 * (4 * d + b) + 1) * s := by
    rw [k0]; push_cast
    have e1 : (m : ℝ) * d ≤ s * d := mul_le_mul_of_nonneg_right hm hd0
    nlinarith
  set T := kT d b j m C s with hT
  have hT1 : 1 ≤ T := by rw [hT, kT, k0]; omega
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT1
  have hTe : Real.exp s ≤ T := by
    have e1 := Nat.le_ceil (4 * (C + 1) * Real.exp s)
    have e2 : (⌈4 * (C + 1) * Real.exp s⌉₊ : ℝ) ≤ T := by exact_mod_cast (by rw [hT, kT]; omega : ⌈4 * (C + 1) * Real.exp s⌉₊ ≤ T)
    nlinarith
  have hTA : (T : ℝ) ≤ A₁ * Real.exp s := by
    have e1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * (C + 1) * Real.exp s)).le
    have e2 : (T : ℝ) = k0 d b m + 2 * j + ⌈4 * (C + 1) * Real.exp s⌉₊ := by rw [hT, kT]; push_cast; ring
    have e3 : (4 * (4 * d + b) + 1) * s ≤ (4 * (4 * d + b) + 1) * Real.exp s := mul_le_mul_of_nonneg_left hes (by positivity)
    have e4 : 2 * (j : ℝ) ≤ 2 * j * Real.exp s := le_mul_of_one_le_right (by positivity) hes1
    rw [e2, hA₁]; nlinarith
  have hlogT : Real.log T ≤ A₁ + s := by
    have e1 := Real.log_le_log hT0 hTA
    rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at e1
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < A₁)]
  have t1 : ∑ i ∈ Finset.range n, (if i < k0 d b m then 2 * C₀ else 0) ≤ 2 * C₀ * ((4 * (4 * d + b) + 1) * s) := by
    refine (sum_ite_le (fun _ => by positivity) _ _).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hk0 (by positivity)
  have t2 : ∑ i ∈ Finset.range n, 2 * v * (1 / 2 : ℝ) ^ i ≤ 4 * v := by
    rw [← Finset.mul_sum]
    have := (summable_geometric_two).sum_le_tsum (Finset.range n) fun i _ => by positivity
    rw [tsum_geometric_two] at this
    nlinarith
  have t3 : ∑ i ∈ Finset.range n, (if i < T then 12 * C₀ * (i : ℝ)⁻¹ else 0) ≤ 12 * C₀ * (1 + (A₁ + s)) := by
    refine (sum_ite_le (fun _ => by positivity) _ _).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((sum_inv_le hT1).trans (by linarith)) (by positivity)
  have t4 : ∑ i ∈ Finset.range n, (if n ≤ i + q then 2 * C₀ else 0) ≤ 2 * C₀ * q := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : (Finset.range n).filter (fun i => n ≤ i + q) ⊆ Finset.Ico (n - q) n := fun i hi => by
      rw [Finset.mem_filter, Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega
    have h2 := Finset.card_le_card this
    rw [Nat.card_Ico] at h2
    exact_mod_cast h2.trans (by omega)
  have t5 : ∑ i ∈ Finset.range n, (if T ≤ i then 24 * C₀ * C * Real.exp s * ((i : ℝ) ^ 2)⁻¹ else 0) ≤ 48 * C₀ * C := by
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    have e1 : (Finset.range n).filter (fun i => T ≤ i) = Finset.Ioo (T - 1) n := by
      ext i; rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo]; omega
    have e2 := sum_Ioo_inv_sq_le (α := ℝ) (T - 1) n
    rw [e1]
    have e3 : ((T - 1 : ℕ) : ℝ) + 1 = T := by exact_mod_cast Nat.sub_add_cancel hT1
    rw [e3] at e2
    calc _ ≤ 24 * C₀ * C * Real.exp s * (2 / T) := mul_le_mul_of_nonneg_left e2 (by positivity)
      _ = 48 * C₀ * C * (Real.exp s / T) := by ring
      _ ≤ 48 * C₀ * C * 1 := mul_le_mul_of_nonneg_left ((div_le_one hT0).2 hTe) (by positivity)
      _ = _ := mul_one _
  have t6 : ∑ i ∈ Finset.range n, 36 * C₀ * C * (((i : ℝ) ^ 3 + 1) * ρ ^ i) ≤ 36 * C₀ * C * Γ := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ fun i _ => by positivity) (by positivity)
  simp only [bsc, Finset.sum_add_distrib, ← hT]
  set U := 4 * v + 12 * C₀ * (1 + A₁) + 2 * C₀ * q + 48 * C₀ * C + 36 * C₀ * C * Γ with hU
  have u2 : 12 * C₀ ≤ U := by
    have : 0 ≤ 4 * v + 12 * C₀ * A₁ + 2 * C₀ * q + 48 * C₀ * C + 36 * C₀ * C * Γ := by positivity
    rw [hU]; linarith
  have u3 : 0 ≤ 2 * C₀ * (4 * (4 * d + b) + 1) := by positivity
  have u4 := mul_le_mul_of_nonneg_right u2 (by linarith : 0 ≤ s)
  have u5 : (2 * C₀ * (4 * (4 * d + b) + 1) + 4 * v + 12 * C₀ * (1 + A₁) + 2 * C₀ * q + 48 * C₀ * C + 36 * C₀ * C * Γ + 1) * (s + 1) =
      2 * C₀ * ((4 * (4 * d + b) + 1) * s) + 2 * C₀ * (4 * (4 * d + b) + 1) + U * s + U + s + 1 := by rw [hU]; ring
  rw [u5]
  linarith

theorem bsc_nonneg (d b j q m n : ℕ) {C₀ C v ρ : ℝ} (hC₀ : 0 ≤ C₀) (hC : 0 ≤ C) (hv : 0 ≤ v) (h0 : 0 ≤ ρ) (s : ℝ) (i : ℕ) : 0 ≤ bsc d b j q m n C₀ C v ρ s i := by
  unfold bsc; split_ifs <;> positivity

end NonposCharge.Proofs.Mean
