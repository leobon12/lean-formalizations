import ThickPoints.OmShift
import ThickPoints.OkMain
import ThickPoints.OlMain

/-! # Step G10: the discrete crossing. Choice of the constants -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open PositiveQMetric
open ThickPoints.RT2
open scoped ENNReal

namespace ThickPoints.Om

/-- **G10 from G8 and G9**. -/
theorem G10_of (h8 : StG8) (h9 : StG9) : StG10 := by
  intro d K hd hK
  obtain ⟨C, κ, N₁, M, hC, hκ, hM, h9⟩ := surf_of_G9 h9 hd
  have hC0 : 0 < C := by linarith
  -- the probability of a small ball
  set p : ℝ := ((1 / 4 : ℝ) ^ (M + 2)) ^ 2 with hp
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 := pow_le_one₀ (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have hsq : √p = (1 / 4 : ℝ) ^ (M + 2) := Real.sqrt_sq (by positivity)
  obtain ⟨A, δ, m₀, hA, hδ, hm₀, hball⟩ := (show StG4 from Gc.main_G4).2.2 p hp0
  have hA0 : 0 < A := by linarith
  set c₁ : ℝ := κ / A * δ ^ 2 / 4 with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  -- the noise scale and the rounding
  obtain ⟨a, ha⟩ := exists_nat_ge (4 * N₁ * A * C / c₁)
  set L : ℝ := 2 ^ (a + 1) with hL
  have haL : (a : ℝ) ≤ L := by
    have h1 : a < 2 ^ a := Nat.lt_two_pow_self
    have h2 : (a : ℝ) ≤ 2 ^ a := by exact_mod_cast h1.le
    rw [hL, pow_succ]; linarith [pow_pos (two_pos (α := ℝ)) a]
  have hL2 : 2 ≤ L := by
    rw [hL, pow_succ]; linarith [one_le_pow₀ (one_le_two (α := ℝ)) (n := a)]
  have hL0 : 0 < L := by linarith
  obtain ⟨m₂, hm₂⟩ := exists_nat_ge (2 * N₁ * A * C / c₁)
  set m : ℕ := max m₀ m₂ with hmdef
  have hm : 1 ≤ m := hm₀.trans (le_max_left _ _)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have herr : (N₁ : ℝ) * (A * (2 * C / L) + A / m * C) ≤ c₁ := by
    have h1 : 4 * N₁ * A * C ≤ L * c₁ := (div_le_iff₀ hc₁0).1 (ha.trans haL)
    have h2 : 2 * N₁ * A * C ≤ m * c₁ := (div_le_iff₀ hc₁0).1 (hm₂.trans (by exact_mod_cast le_max_right _ _))
    have h3 : (N₁ : ℝ) * (A * (2 * C / L)) ≤ c₁ / 2 := by
      rw [show (N₁ : ℝ) * (A * (2 * C / L)) = (2 * N₁ * A * C) / L by ring, div_le_iff₀ hL0]; linarith
    have h4 : (N₁ : ℝ) * (A / m * C) ≤ c₁ / 2 := by
      rw [show (N₁ : ℝ) * (A / m * C) = (N₁ * A * C) / m by ring, div_le_iff₀ hm0]; linarith
    linarith
  obtain ⟨τ, hτ, hcov, hK2⟩ := h8 d K (by omega) hK C L N₁ hC0.le (by linarith)
  -- the net
  obtain ⟨Q', hQ'⟩ := exists_nat_ge (16 * N₁ * A * C)
  set Q : ℕ := Q' + 1 with hQdef
  have hQ : 16 * N₁ * A * C ≤ Q := hQ'.trans (by rw [hQdef]; push_cast; linarith)
  have hQ1 : (1 : ℝ) ≤ Q := by rw [hQdef]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) Q']
  -- large numbers of steps
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, ∀ n ≥ n₀, 4 * (Q : ℝ) ^ 2 * (1 / 2) ^ n ≤ 1 / 4 ∧ 2 ≤ c₁ * n := by
    obtain ⟨n₁, h1⟩ := exists_nat_ge (16 * (Q : ℝ) ^ 2)
    obtain ⟨n₂, h2⟩ := exists_nat_ge (2 / c₁)
    refine ⟨max n₁ n₂, fun n hn => ⟨?_, ?_⟩⟩
    · have h3 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
      have h4 : (n₁ : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith
    · have h4 : (n₂ : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
      have := (div_le_iff₀ hc₁0).1 (h2.trans h4)
      linarith
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  refine ⟨τ * c₁ / (4 * M), 1 / 4 / Fintype.card (Lat d), M * (n₀ + 1) + 2 * (a + 1 + M), by positivity, ?_, fun N hN ρ hρ => ?_⟩
  · have hc : (0 : ℝ) < Fintype.card (Lat d) := by exact_mod_cast card_lat_pos
    positivity
  set n : ℕ := (N - (a + 1)) / M with hn
  have hnM : M * n ≤ N - (a + 1) := Nat.mul_div_le _ _
  have hnM' : N - (a + 1) < M * (n + 1) := by
    have := Nat.lt_mul_div_succ (N - (a + 1)) (show 0 < M by omega)
    exact this
  have hnn₀ : n₀ ≤ n := by
    rw [hn, Nat.le_div_iff_mul_le (by omega)]
    have : M * (n₀ + 1) = n₀ * M + M := by ring
    omega
  obtain ⟨hn1, hn2⟩ := hn₀ n hnn₀
  have hNn : (N : ℝ) ≤ 2 * (M * n) := by
    have h1 : N ≤ 2 * (M * n) := by
      have : M * (n + 1) = M * n + M := by ring
      omega
    exact_mod_cast h1
  have hNa : a + 1 ≤ N := by omega
  obtain ⟨J, _, c, χ, D, pos, hS⟩ := h9 A n hA
  have hcov' := hS.gram hC0.le hM hL hnM hNa (hcov N n J)
  -- the net at the scale of the Lipschitz constant
  obtain ⟨m₁, hm₁1, hnet, hsmall⟩ := net_numbers (M := M) (n := n) (B := N₁ * A * C) hQ1 (by linarith) hsq hn1
  have hnet' : 4 * N₁ * A * C * 2 ^ ((M + 1) * n) * (4 / m₁) ≤ 1 := le_trans (le_of_eq (by ring)) hnet
  obtain ⟨X, hX, hchain⟩ := hS.chain (by omega) hC0.le hκ.le hA0 hM hm hδ.le hp0 hp1 (hball m (le_max_left _ _)) hm₁1 hnet' hsmall hK2 hL2 hτ hcov' hρ
  obtain ⟨X', hX'⟩ := translate N X hX ρ _ hchain
  refine ⟨X', hX'.trans (measure_mono ?_)⟩
  rintro h ⟨r, γ, h0, h1, h2, h3⟩
  refine ⟨r, γ, h0, h1, h2, fun i hi => le_trans ?_ (h3 i hi)⟩
  -- the level
  have h4 : κ / A * (δ ^ 2 * n / 2) = 2 * c₁ * n := by rw [hc₁]; ring
  have h5 : (n : ℝ) * (N₁ * (A * (2 * C / L) + A / m * C)) ≤ n * c₁ := by gcongr
  calc τ * c₁ / (4 * M) * N ≤ τ * c₁ / (4 * M) * (2 * (M * n)) := by gcongr
    _ = τ * (c₁ * n / 2) := by field_simp; norm_num
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ hτ.le
      rw [h4]; linarith

/-- **Step G10.** -/
theorem main_G10 : RT2.StG10 := G10_of Ok.main_G8 Ol.main_G9

end ThickPoints.Om
