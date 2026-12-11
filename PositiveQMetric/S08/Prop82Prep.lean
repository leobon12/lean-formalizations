import PositiveQMetric.S08.GoodBranchMain
import PositiveQMetric.S08.FallbackBranchFull
import PositiveQMetric.S08.BudgetAssembly
import PositiveQMetric.S08.SupMoments
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Preparations for the assembly of Proposition 8.2 (SV-08.13)

* `exists_small_depth`: `A (1+m)² 2^{-m} ≤ ε` for all large `m` (with `m ≥ 2`);
* `good_mass_normalize`: by (7.3) and the quantile comparison, the good-core mass bound of
  `s08_good_branch` is at most `B_N exp(A(m+1) + ξσ)` where `σ` is the coarse supremum — the
  normalized good-depth envelope `Z_{N,m}` of SV-08.7, uniformly in `N ≥ m`;
* `s08Success_measurable`: the success events are measurable at all large depths.
-/

noncomputable section
open Set MeasureTheory Filter Topology HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

theorem rscale_eq_inv_pow (n : ℕ) : rscale n = ((2 : ℝ) ^ n)⁻¹ := by
  unfold rscale; rw [inv_pow]

/-- Polynomial times `2^{-m}` is eventually small, and from `m = 2` on it is nonincreasing. -/
theorem exists_small_depth {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ L : ℕ, 2 ≤ L ∧ ∀ m, L ≤ m → A * (1 + (m : ℝ)) ^ 2 * rscale m ≤ ε := by
  have ht : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 2 / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    have h1 := tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1 : ℝ) < 2)
    have h2 : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ)) ^ 2 / (2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
      h1.comp (tendsto_add_atTop_nat 1)
    have h3 := h2.const_mul 2
    simp only [mul_zero] at h3
    refine h3.congr (fun n => ?_)
    push_cast
    rw [pow_succ]
    field_simp
    ring
  obtain ⟨L₁, hL₁⟩ := (ht.eventually (gt_mem_nhds (show (0 : ℝ) < ε / (A + 1) by positivity))).exists_forall_of_atTop
  refine ⟨max L₁ 2, le_max_right _ _, fun m hm => ?_⟩
  have h1 := hL₁ (max L₁ 2) (le_max_left _ _)
  have hanti := poly_rscale_anti (le_max_right L₁ 2) hm
  have hrs : (1 + ((max L₁ 2 : ℕ) : ℝ)) ^ 2 * rscale (max L₁ 2) < ε / (A + 1) := by
    rw [rscale_eq_inv_pow]
    have : (1 + ((max L₁ 2 : ℕ) : ℝ)) ^ 2 * ((2 : ℝ) ^ (max L₁ 2))⁻¹ =
        (((max L₁ 2 : ℕ) : ℝ) + 1) ^ 2 / (2 : ℝ) ^ (max L₁ 2) := by ring
    rw [this]; exact h1
  have hpos : 0 ≤ (1 + (m : ℝ)) ^ 2 * rscale m := by have := rscale_pos m; positivity
  calc A * (1 + (m : ℝ)) ^ 2 * rscale m = A * ((1 + (m : ℝ)) ^ 2 * rscale m) := by ring
    _ ≤ (A + 1) * ((1 + (m : ℝ)) ^ 2 * rscale m) := by nlinarith
    _ ≤ (A + 1) * (ε / (A + 1)) := by gcongr; linarith
    _ = ε := by field_simp

/-- `rscale J₀` can be made as small as wanted. -/
theorem exists_rscale_le {ε : ℝ} (hε : 0 < ε) : ∃ J₀ : ℕ, rscale J₀ ≤ ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
  exact ⟨n, hn.le⟩

theorem one_add_sq_le_four_pow (m : ℕ) : (1 + (m : ℝ)) ^ 2 ≤ (4 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    push_cast
    rw [pow_succ (4 : ℝ) k]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h : (1 + ((k : ℝ) + 1)) ^ 2 ≤ 4 * (1 + (k : ℝ)) ^ 2 := by nlinarith
    linarith

/-- **SV-08.7, the envelope.** The good-core mass bound is at most `B_N exp(A(m+1) + ξσ)`. -/
theorem good_mass_normalize (d : ℕ) (B : ℕ → ℝ) (hB : ∀ n, 0 < B n) {K73 χ : ℝ}
    (hK73 : 0 < K73) (h73 : ∀ N m : ℕ, m ≤ N → B (N - m) / B N ≤ K73 * pow2 ((χ + 1) * m))
    {Kq : ℝ} (hKq : 0 ≤ Kq) (b : ℕ → ℝ) (hb : ∀ n, b n ≤ Kq * B n) (hb0 : ∀ n, 0 ≤ b n)
    {R ξ : ℝ} (hR : 0 ≤ R) (hξ : 0 ≤ ξ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (N m : ℕ) (σ : ℝ), m ≤ N →
      ((2 * d * (2 * goodCoreBox R m + 1) ^ d : ℕ) : ℝ) * (2 * rscale m * b (N - m)) *
        Real.exp (ξ * σ) ≤ B N * Real.exp (A * ((m : ℝ) + 1) + ξ * σ) := by
  set K₀ := 2 * d * (2 * R + 11) ^ d * (2 * Kq * K73) + 1 with hK₀
  set ρ₀ := (4 : ℝ) ^ d * (2 : ℝ) ^ |χ + 1| with hρ₀
  have hK₀1 : 1 ≤ K₀ := by
    have : 0 ≤ 2 * (d : ℝ) * (2 * R + 11) ^ d * (2 * Kq * K73) := by positivity
    rw [hK₀]; linarith
  have hρ₀1 : 1 ≤ ρ₀ := by
    rw [hρ₀]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (Real.one_le_rpow (by norm_num) (abs_nonneg _))
  refine ⟨Real.log K₀ + Real.log ρ₀, add_nonneg (Real.log_nonneg hK₀1) (Real.log_nonneg hρ₀1),
    fun N m σ hmN => ?_⟩
  have hs := rscale_pos m
  have hs1 : rscale m ≤ 1 := by unfold rscale; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hBN := hB N
  -- the box count
  have hK : (goodCoreBox R m : ℝ) ≤ (R + 5) * (4 : ℝ) ^ m := by
    unfold goodCoreBox
    have hc := Nat.ceil_lt_add_one (show 0 ≤ R / rscale m + ((2 * (1 + m) ^ 2 : ℕ) : ℝ) + 2 by
      positivity)
    have h2m : R / rscale m = R * (2 : ℝ) ^ m := by rw [rscale_eq_inv_pow, div_inv_eq_mul]
    have h24 : (2 : ℝ) ^ m ≤ (4 : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
    have hsq := one_add_sq_le_four_pow m
    have h41 : (1 : ℝ) ≤ (4 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have hR24 := mul_le_mul_of_nonneg_left h24 hR
    push_cast at hc ⊢
    rw [h2m] at hc ⊢
    linarith
  have hbox : ((2 * goodCoreBox R m + 1 : ℕ) : ℝ) ^ d ≤ (2 * R + 11) ^ d * ((4 : ℝ) ^ d) ^ m := by
    rw [← pow_mul, mul_comm d m, pow_mul, ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    have h41 : (1 : ℝ) ≤ (4 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    nlinarith
  -- the normalizer ratio
  have hbB : b (N - m) ≤ Kq * K73 * pow2 ((χ + 1) * m) * B N := by
    have h1 := hb (N - m)
    have h2 := h73 N m hmN
    rw [div_le_iff₀ hBN] at h2
    calc b (N - m) ≤ Kq * B (N - m) := h1
      _ ≤ Kq * (K73 * pow2 ((χ + 1) * m) * B N) := by gcongr
      _ = _ := by ring
  have hpow2 : pow2 ((χ + 1) * m) ≤ ((2 : ℝ) ^ |χ + 1|) ^ m := by
    rw [pow2, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg m)
  have hmain : ((2 * d * (2 * goodCoreBox R m + 1) ^ d : ℕ) : ℝ) * (2 * rscale m * b (N - m)) ≤
      B N * (K₀ * ρ₀ ^ m) := by
    push_cast
    have e1 : (2 * (d : ℝ) * (2 * (goodCoreBox R m : ℝ) + 1) ^ d) ≤
        2 * d * ((2 * R + 11) ^ d * ((4 : ℝ) ^ d) ^ m) := by
      have := hbox; push_cast at this; gcongr
    have e2 : 2 * rscale m * b (N - m) ≤ 2 * (Kq * K73 * ((2 : ℝ) ^ |χ + 1|) ^ m * B N) := by
      have hpk : 0 ≤ Kq * K73 := by positivity
      calc 2 * rscale m * b (N - m) ≤ 2 * 1 * b (N - m) := by
            gcongr; exact hb0 _
        _ ≤ 2 * (Kq * K73 * pow2 ((χ + 1) * m) * B N) := by linarith
        _ ≤ 2 * (Kq * K73 * ((2 : ℝ) ^ |χ + 1|) ^ m * B N) := by gcongr
    calc 2 * (d : ℝ) * (2 * (goodCoreBox R m : ℝ) + 1) ^ d * (2 * rscale m * b (N - m))
        ≤ (2 * d * ((2 * R + 11) ^ d * ((4 : ℝ) ^ d) ^ m)) *
          (2 * (Kq * K73 * ((2 : ℝ) ^ |χ + 1|) ^ m * B N)) := by
          apply mul_le_mul e1 e2 (by have := hb0 (N - m); positivity) (by positivity)
      _ = B N * ((2 * d * (2 * R + 11) ^ d * (2 * Kq * K73)) * ρ₀ ^ m) := by
          rw [hρ₀, mul_pow]; ring
      _ ≤ B N * (K₀ * ρ₀ ^ m) := by
          gcongr; rw [hK₀]; linarith
  have hexp : K₀ * ρ₀ ^ m ≤ Real.exp ((Real.log K₀ + Real.log ρ₀) * ((m : ℝ) + 1)) := by
    have hK0p : 0 < K₀ := by linarith
    have hρ0p : 0 < ρ₀ := by linarith
    rw [show (Real.log K₀ + Real.log ρ₀) * ((m : ℝ) + 1) =
        (Real.log K₀ + m * Real.log ρ₀) + (Real.log K₀ * m + Real.log ρ₀) by ring,
      Real.exp_add, Real.exp_add, Real.exp_log hK0p, ← Real.log_pow, Real.exp_log (by positivity)]
    have h1 : 1 ≤ Real.exp (Real.log K₀ * m + Real.log ρ₀) :=
      Real.one_le_exp (by
        have := Real.log_nonneg hK₀1; have := Real.log_nonneg hρ₀1; positivity)
    have h2 : 0 ≤ K₀ * ρ₀ ^ m := by positivity
    nlinarith
  calc ((2 * d * (2 * goodCoreBox R m + 1) ^ d : ℕ) : ℝ) * (2 * rscale m * b (N - m)) *
        Real.exp (ξ * σ)
      ≤ B N * (K₀ * ρ₀ ^ m) * Real.exp (ξ * σ) :=
        mul_le_mul_of_nonneg_right hmain (Real.exp_pos _).le
    _ ≤ B N * Real.exp ((Real.log K₀ + Real.log ρ₀) * ((m : ℝ) + 1)) * Real.exp (ξ * σ) := by
        gcongr
    _ = B N * Real.exp ((Real.log K₀ + Real.log ρ₀) * ((m : ℝ) + 1) + ξ * σ) := by
        rw [Real.exp_add]; ring

end PositiveQMetric

#print axioms PositiveQMetric.exists_small_depth
#print axioms PositiveQMetric.good_mass_normalize
