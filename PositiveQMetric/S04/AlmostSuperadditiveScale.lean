import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Logarithmic scale selection for SV-04.8

Proposition 4.4, proof of (4.9), source text lines 1040–1074 (PDF p. 20).
This deterministic helper chooses an integer intermediate gap of logarithmic
size. Its exponential decay absorbs the polynomial bad-component bound and
the sharp short-scale oscillation threshold; no probabilistic input occurs.
-/

set_option autoImplicit false
noncomputable section

open Filter Topology Real

namespace PositiveQMetric

/-- The positive half-gap used in the source almost-superadditivity proof. -/
def almostSuperadditiveHalfGap (d K N : ℕ) : ℕ :=
  K + (d + 5) * (Nat.log 2 (N + 2) + 1)

theorem almostSuperadditiveHalfGap_pos (d K N : ℕ) :
    0 < almostSuperadditiveHalfGap d K N := by
  unfold almostSuperadditiveHalfGap
  positivity

/-- The dyadic logarithm supplies enough decay for either polynomial factor
needed by the radius and oscillation estimates. -/
theorem almostSuperadditive_log_decay (d N : ℕ) :
    ((N : ℝ) + 2) ^ (d + 1) *
      (2 : ℝ)⁻¹ ^ ((d + 5) * (Nat.log 2 (N + 2) + 1)) ≤ 1 := by
  let t := Nat.log 2 (N + 2) + 1
  have hx : (N : ℝ) + 2 ≤ (2 : ℝ) ^ t := by
    have h := (Nat.lt_pow_succ_log_self (by norm_num : 1 < (2 : ℕ)) (N + 2)).le
    exact_mod_cast h
  have hp : ((N : ℝ) + 2) ^ (d + 1) ≤ (2 : ℝ) ^ ((d + 5) * t) := by
    calc
      _ ≤ ((2 : ℝ) ^ t) ^ (d + 1) := pow_le_pow_left₀ (by positivity) hx _
      _ = (2 : ℝ) ^ (t * (d + 1)) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by nlinarith)
  calc
    _ ≤ (2 : ℝ) ^ ((d + 5) * t) * (2 : ℝ)⁻¹ ^ ((d + 5) * t) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    _ = 1 := by rw [inv_pow, mul_inv_cancel₀ (by positivity)]

/-- A logarithmic bound with a constant independent of the cutoff. -/
theorem almostSuperadditiveHalfGap_log_bound (d K N : ℕ) :
    (almostSuperadditiveHalfGap d K N : ℝ) ≤
      ((K : ℝ) + 2 * (d + 5)) / Real.log 2 * Real.log ((N : ℝ) + 2) := by
  have hl : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hx : Real.log 2 ≤ Real.log ((N : ℝ) + 2) :=
    Real.log_le_log (by norm_num) (by linarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N])
  have hnat := Real.natLog_le_logb (N + 2) 2
  simp only [Nat.cast_add, Nat.cast_ofNat, Real.logb] at hnat
  have hlog := (le_div_iff₀ hl).mp hnat
  unfold almostSuperadditiveHalfGap
  push_cast
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hl).mpr
  have hK := mul_le_mul_of_nonneg_left hx (show (0 : ℝ) ≤ K by positivity)
  have hd := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ d + 5 by positivity)
  have hdl := mul_le_mul_of_nonneg_left hx (show (0 : ℝ) ≤ d + 5 by positivity)
  nlinarith

/-- Both source smallness conditions hold for all depths after increasing a
single fixed additive gap. -/
theorem exists_almostSuperadditiveHalfGap_small (d : ℕ) {C : ℝ} (hC : 0 < C) :
    ∃ K : ℕ, ∀ N : ℕ,
      C * ((N : ℝ) + 1) ^ d * (2 : ℝ)⁻¹ ^ almostSuperadditiveHalfGap d K N ≤ 1 ∧
      C * (2 : ℝ)⁻¹ ^ almostSuperadditiveHalfGap d K N *
        Real.sqrt (((N : ℝ) + 2) * Real.log 2) ≤ 1 := by
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hC)
    (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hKC : C * (2 : ℝ)⁻¹ ^ K ≤ 1 := by
    simpa only [mul_comm] using ((lt_div_iff₀ hC).mp hK).le
  refine ⟨K, fun N => ?_⟩
  have hx : (1 : ℝ) ≤ (N : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N]
  have hpoly : ((N : ℝ) + 1) ^ d ≤ ((N : ℝ) + 2) ^ (d + 1) := by
    calc
      _ ≤ ((N : ℝ) + 2) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ _ := pow_le_pow_right₀ hx (by omega)
  have hsqrt : Real.sqrt (((N : ℝ) + 2) * Real.log 2) ≤ ((N : ℝ) + 2) ^ (d + 1) := by
    have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
      convert Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) using 1 <;> norm_num
    have hs : Real.sqrt (((N : ℝ) + 2) * Real.log 2) ≤ (N : ℝ) + 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    exact hs.trans (by simpa using pow_le_pow_right₀ hx (show 1 ≤ d + 1 by omega))
  let t := (d + 5) * (Nat.log 2 (N + 2) + 1)
  have hdecay := almostSuperadditive_log_decay d N
  have hbase : C * (2 : ℝ)⁻¹ ^ K *
      (((N : ℝ) + 2) ^ (d + 1) * (2 : ℝ)⁻¹ ^ t) ≤ 1 := by
    exact (mul_le_mul hKC hdecay (by positivity) (by norm_num)).trans_eq (by norm_num)
  constructor
  · calc
      _ ≤ C * ((N : ℝ) + 2) ^ (d + 1) * (2 : ℝ)⁻¹ ^ almostSuperadditiveHalfGap d K N :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly hC.le) (by positivity)
      _ = C * (2 : ℝ)⁻¹ ^ K *
          (((N : ℝ) + 2) ^ (d + 1) * (2 : ℝ)⁻¹ ^ t) := by
        unfold almostSuperadditiveHalfGap
        rw [pow_add]
        ring
      _ ≤ 1 := hbase
  · calc
      _ ≤ C * (2 : ℝ)⁻¹ ^ almostSuperadditiveHalfGap d K N * ((N : ℝ) + 2) ^ (d + 1) :=
        mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ = C * (2 : ℝ)⁻¹ ^ K *
          (((N : ℝ) + 2) ^ (d + 1) * (2 : ℝ)⁻¹ ^ t) := by
        unfold almostSuperadditiveHalfGap
        rw [pow_add]
        ring
      _ ≤ 1 := hbase

/-- The deterministic logarithmic error divided by the depth vanishes. -/
theorem almostSuperadditive_log_div_tendsto_zero :
    Tendsto (fun N : ℕ => Real.log ((N : ℝ) + 2) / N) atTop (𝓝 0) := by
  have hbase : Tendsto (fun N : ℕ => Real.log ((N : ℝ) + 2) / ((N : ℝ) + 2))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, Nat.cast_add, Nat.cast_ofNat] using
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
  have hratio : Tendsto (fun N : ℕ => 1 + 2 / (N : ℝ)) atTop (𝓝 (1 : ℝ)) := by
    convert tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)) using 1
    norm_num
  have h := hbase.mul hratio
  simp only [zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hn2 : (N : ℝ) + 2 ≠ 0 := by positivity
  field_simp

/-- SV-04.8 scale choice: the integer gap is logarithmic, smaller than half
the total depth, and makes both required error terms at most one. -/
theorem exists_almostSuperadditive_scale (d : ℕ) {C : ℝ} (hC : 0 < C) :
    ∃ K : ℕ, ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      0 < almostSuperadditiveHalfGap d K N ∧
      2 * almostSuperadditiveHalfGap d K N < N / 2 ∧
      (2 * almostSuperadditiveHalfGap d K N : ℕ) ≤ B * Real.log ((N : ℝ) + 2) ∧
      C * ((N : ℝ) + 1) ^ d * (2 : ℝ)⁻¹ ^ almostSuperadditiveHalfGap d K N ≤ 1 ∧
      C * (2 : ℝ)⁻¹ ^ almostSuperadditiveHalfGap d K N *
        Real.sqrt (((N : ℝ) + 2) * Real.log 2) ≤ 1 := by
  obtain ⟨K, hsmall⟩ := exists_almostSuperadditiveHalfGap_small d hC
  let B : ℝ := 2 * ((K : ℝ) + 2 * (d + 5)) / Real.log 2
  have hB : 0 < B := by dsimp [B]; positivity
  have hlim := almostSuperadditive_log_div_tendsto_zero.const_mul B
  simp only [mul_zero] at hlim
  have hev : ∀ᶠ N : ℕ in atTop,
      B * (Real.log ((N : ℝ) + 2) / N) < 1 / 4 :=
    hlim.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine ⟨K, B, hB, max N₀ 2, le_max_right _ _, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := (le_max_right N₀ 2).trans hN
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hgap : (2 * almostSuperadditiveHalfGap d K N : ℕ) ≤
      B * Real.log ((N : ℝ) + 2) := by
    have h := mul_le_mul_of_nonneg_left (almostSuperadditiveHalfGap_log_bound d K N)
      (show (0 : ℝ) ≤ 2 by norm_num)
    simpa only [Nat.cast_mul, Nat.cast_ofNat, B, mul_div_assoc, mul_assoc] using h
  have ht := hN₀ N ((le_max_left N₀ 2).trans hN)
  rw [← mul_div_assoc] at ht
  have ht' := (div_lt_iff₀ hn).mp ht
  have hnat : 8 * almostSuperadditiveHalfGap d K N < N := by
    have hreal : (8 : ℝ) * almostSuperadditiveHalfGap d K N < N := by
      push_cast at hgap
      nlinarith
    exact_mod_cast hreal
  exact ⟨almostSuperadditiveHalfGap_pos d K N, by omega, hgap, hsmall N⟩

#print axioms almostSuperadditive_log_decay
#print axioms almostSuperadditiveHalfGap_log_bound
#print axioms exists_almostSuperadditiveHalfGap_small
#print axioms exists_almostSuperadditive_scale

end PositiveQMetric
