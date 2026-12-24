import ChargeContinuity.A1
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# `StP6`, part 5: the depths

`exists_depth`: for given `Q`, `Lg`, `C₂`, `c_*`, `Y` there are `Λ, Φ ∈ 𝒯` such that for `n ≥ Φ(1/ε)` there are `N`, `J` with `n/Λ(1/ε) ≤ N`, `Q N Lg^J ≤ n`, `C₂(1-c_*/2)^J ≤ ε/6`, `J ≤ N`, `Y/ε ≤ N`.
Here `J = ⌈a/ε⌉` and `Λ(x) = 2Q e^{a'x}`: `J ≍ log(1/ε)` would give a power, but only `Λ ∈ 𝒯` is asked.
-/

set_option autoImplicit false
noncomputable section
open Set

namespace ChargeContinuity.P6

theorem pow_small {C₂ cS x : ℝ} {J : ℕ} (hcS : 0 < cS) (hcS1 : cS < 1) (hx : 0 < x) (hJ : 12 * C₂ / cS * x ≤ J) : C₂ * (1 - cS / 2) ^ J ≤ 1 / x / 6 := by
  have h1 : 1 + (J : ℝ) * (cS / 2) ≤ (1 + cS / 2) ^ J := one_add_mul_le_pow (by linarith) J
  have h2 : (1 - cS / 2) ^ J * (1 + cS / 2) ^ J ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have h0 : 0 ≤ (1 - cS / 2) ^ J := pow_nonneg (by linarith) _
  have h3 : 6 * C₂ * x ≤ J * (cS / 2) := by
    have := mul_le_mul_of_nonneg_right hJ (half_pos hcS).le
    have h4 : 12 * C₂ / cS * x * (cS / 2) = 6 * C₂ * x := by field_simp; ring
    linarith
  have h5 : (1 - cS / 2) ^ J * (6 * C₂ * x) ≤ 1 := by
    calc (1 - cS / 2) ^ J * (6 * C₂ * x) ≤ (1 - cS / 2) ^ J * (1 + cS / 2) ^ J := by gcongr; linarith
      _ ≤ 1 := h2
  rw [div_div, le_div_iff₀ (by positivity)]
  linarith

theorem exists_depth {Q Lg : ℕ} {C₂ cS Y : ℝ} (hQ : 1 ≤ Q) (hLg : 1 ≤ Lg) (hC : 0 ≤ C₂) (hcS : 0 < cS) (hcS1 : cS < 1) (hY : 12 * C₂ / cS + 1 ≤ Y) :
    ∃ Λ Φ : ℝ → ℝ, A1.InT Λ ∧ A1.InT Φ ∧ ∀ x : ℝ, 1 ≤ x → ∀ n : ℕ, Φ x ≤ n → ∃ N J : ℕ, n / Λ x ≤ N ∧ Q * N * Lg ^ J ≤ n ∧ C₂ * (1 - cS / 2) ^ J ≤ 1 / x / 6 ∧ J ≤ N ∧ Y * x ≤ N := by
  set a := 12 * C₂ / cS with ha
  have ha0 : 0 ≤ a := by positivity
  have hY1 : 1 ≤ Y := by linarith
  have hLg' : (1 : ℝ) ≤ Lg := by exact_mod_cast hLg
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hΛ : A1.InT fun x => 2 * Q * Real.exp (Lg * (a + 1) * x) := ((A1.InT.id.const_mul (by nlinarith)).exp).const_mul (by linarith)
  refine ⟨_, fun x => 2 * Q * Real.exp (Lg * (a + 1) * x) * (Y * x), hΛ, hΛ.mul (A1.InT.id.const_mul hY1), fun x hx n hn => ?_⟩
  have hΛ0 := hΛ.pos hx
  set Λ := 2 * Q * Real.exp (Lg * (a + 1) * x)
  set J := ⌈a * x⌉₊ with hJdef
  have hJ1 : a * x ≤ J := Nat.le_ceil _
  have hJ2 : (J : ℝ) ≤ (a + 1) * x := by linarith [Nat.ceil_lt_add_one (show 0 ≤ a * x by positivity)]
  set B := Q * Lg ^ J with hB
  have hB1 : 1 ≤ B := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hBr : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hBΛ : 2 * (B : ℝ) ≤ Λ := by
    have h1 : (Lg : ℝ) ^ J ≤ Real.exp (Lg * (a + 1) * x) := by
      calc (Lg : ℝ) ^ J ≤ Real.exp Lg ^ J := by gcongr; linarith [Real.add_one_le_exp (Lg : ℝ)]
        _ = Real.exp (Lg * J) := by rw [← Real.exp_nat_mul, mul_comm]
        _ ≤ _ := Real.exp_le_exp.2 (by rw [mul_assoc]; gcongr)
    rw [hB]; push_cast
    calc 2 * ((Q : ℝ) * Lg ^ J) = 2 * Q * Lg ^ J := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have h2 : Y * x ≤ n / Λ := by rw [le_div_iff₀ hΛ0]; linarith
  have h3 : n / Λ ≤ ((n / B : ℕ) : ℝ) := by
    have h4 : (n : ℝ) / B < ((n / B : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ (by linarith)]
      exact_mod_cast Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hB1
    have h5 : 2 * (n / Λ) ≤ (n : ℝ) / B := by
      rw [← mul_div_assoc, div_le_div_iff₀ hΛ0 (by linarith)]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have h6 : 1 ≤ Y * x := by nlinarith
    linarith
  refine ⟨n / B, J, h3, ?_, pow_small hcS hcS1 (by linarith) hJ1, ?_, h2.trans h3⟩
  · calc Q * (n / B) * Lg ^ J = B * (n / B) := by rw [hB]; ring
      _ ≤ n := Nat.mul_div_le n B
  · have : (J : ℝ) ≤ ((n / B : ℕ) : ℝ) := hJ2.trans ((mul_le_mul_of_nonneg_right hY (by linarith)).trans (h2.trans h3))
    exact_mod_cast this

/-- the sum over the steps -/
theorem sum_small {k : ℝ} (hk : 0 < k) {N : ℝ} : N * Real.exp (-(k * N)) ≤ 2 / k * Real.exp (-(k / 2 * N)) := by
  have h1 : k / 2 * N ≤ Real.exp (k / 2 * N) := by linarith [Real.add_one_le_exp (k / 2 * N)]
  have h2 : N ≤ 2 / k * Real.exp (k / 2 * N) := by
    calc N = 2 / k * (k / 2 * N) := by field_simp
      _ ≤ _ := by gcongr
  calc N * Real.exp (-(k * N)) ≤ 2 / k * Real.exp (k / 2 * N) * Real.exp (-(k * N)) := by gcongr
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- the requirements on `N` -/
theorem large_N {C₂ cS K ε N : ℝ} (hC : 0 ≤ C₂) (hcS : 0 < cS) (hK : 0 < K) (hε : 0 < ε) (hε1 : ε < 1 / 4) (h : (12 * C₂ / cS + 1 + 12 / cS + K + 6) * (1 / ε) ≤ N) :
    6 ≤ N ∧ Real.exp (-N) ≤ cS * ε / 12 ∧ K * (1 + Real.log (1 / ε)) ≤ N := by
  have hx0 : 0 < 1 / ε := by positivity
  have hx1 : 1 ≤ 1 / ε := one_le_one_div hε (by linarith)
  have h1 : 0 ≤ 12 * C₂ / cS := by positivity
  have h2 : 0 < 12 / cS := by positivity
  have n1 : 12 / cS * (1 / ε) ≤ N := (mul_le_mul_of_nonneg_right (by linarith) hx0.le).trans h
  have n2 : K * (1 / ε) ≤ N := (mul_le_mul_of_nonneg_right (by linarith) hx0.le).trans h
  have n3 : 6 * (1 / ε) ≤ N := (mul_le_mul_of_nonneg_right (by linarith) hx0.le).trans h
  refine ⟨by linarith, ?_, (mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos hx0]) hK.le).trans n2⟩
  have h3 : 12 / cS * (1 / ε) ≤ Real.exp N := n1.trans (by linarith [Real.add_one_le_exp N])
  rw [Real.exp_neg]
  calc (Real.exp N)⁻¹ ≤ (12 / cS * (1 / ε))⁻¹ := inv_anti₀ (by positivity) h3
    _ = _ := by field_simp

/-- all depths are between `QN` and `n` -/
theorem depths {Q N Lg J n : ℕ} (hQ : 1 ≤ Q) (hLg : 1 ≤ Lg) (h : Q * N * Lg ^ J ≤ n) :
    (∀ i ≤ J, ((Q * N * Lg ^ i : ℕ) : ℝ) ≤ n) ∧ (∀ i, (Q : ℝ) * N ≤ ((Q * N * Lg ^ i : ℕ) : ℝ)) ∧ ∀ i, (N : ℝ) ≤ ((Q * N * Lg ^ i : ℕ) : ℝ) := by
  have h1 : ∀ i, Q * N ≤ Q * N * Lg ^ i := fun i => Nat.le_mul_of_pos_right _ (Nat.pow_pos hLg)
  exact ⟨fun i hi => by exact_mod_cast (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hLg hi)).trans h, fun i => by exact_mod_cast h1 i,
    fun i => by exact_mod_cast (Nat.le_mul_of_pos_left N hQ).trans (h1 i)⟩

/-- the failure probabilities add up to `C e^{-kN}` -/
theorem total {CL kL K₄ k₄ K₂ k₂ K₅ k₅ k N n₀ : ℝ} {J : ℕ} {m : Fin J → ℝ} (hCL : 0 < CL) (hK₄ : 0 < K₄) (hK₂ : 0 < K₂) (hK₅ : 0 < K₅) (hk : 0 < k) (hk₅ : 0 < k₅) (h1 : k ≤ kL) (h2 : k ≤ k₄) (h3 : k ≤ k₂) (h4 : k ≤ k₅ / 2)
    (hN : 0 ≤ N) (hJ : J ≤ N) (hn : N ≤ n₀) (hm : ∀ i, N ≤ m i) :
    CL * Real.exp (-(kL * N)) + CL * Real.exp (-(kL * N)) + K₄ * Real.exp (-(k₄ * N)) + K₂ * Real.exp (-(k₂ * n₀)) + ∑' i, (K₅ * Real.exp (-(k₅ * m i)) + K₅ * Real.exp (-(k₅ * N))) ≤
      (CL + CL + K₄ + K₂ + 4 * K₅ / k₅) * Real.exp (-(k * N)) := by
  have hrate : ∀ r x : ℝ, k ≤ r → N ≤ x → Real.exp (-(r * x)) ≤ Real.exp (-(k * N)) := fun r x hr hx => Real.exp_le_exp.2 (neg_le_neg (mul_le_mul hr hx hN (hk.le.trans hr)))
  have s1 : ∑' i, (K₅ * Real.exp (-(k₅ * m i)) + K₅ * Real.exp (-(k₅ * N))) ≤ 4 * K₅ / k₅ * Real.exp (-(k * N)) := by
    rw [tsum_fintype]
    calc _ ≤ ∑ _i : Fin J, 2 * K₅ * Real.exp (-(k₅ * N)) := Finset.sum_le_sum fun i _ => by
          have h1 : Real.exp (-(k₅ * m i)) ≤ Real.exp (-(k₅ * N)) := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (hm i) hk₅.le))
          nlinarith
      _ = 2 * K₅ * (J * Real.exp (-(k₅ * N))) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ 2 * K₅ * (N * Real.exp (-(k₅ * N))) := by gcongr
      _ ≤ 2 * K₅ * (2 / k₅ * Real.exp (-(k₅ / 2 * N))) := mul_le_mul_of_nonneg_left (sum_small hk₅) (by positivity)
      _ ≤ 2 * K₅ * (2 / k₅ * Real.exp (-(k * N))) := by gcongr
      _ = _ := by ring
  have t1 := mul_le_mul_of_nonneg_left (hrate kL N h1 le_rfl) hCL.le
  have t2 := mul_le_mul_of_nonneg_left (hrate k₄ N h2 le_rfl) hK₄.le
  have t3 := mul_le_mul_of_nonneg_left (hrate k₂ _ h3 hn) hK₂.le
  linarith

end ChargeContinuity.P6
