import AlmostSureLFPP.NeaConv

/-!
# J12(b), part 3: the Fourier inequalities

`1 - |ϱ̂(s)| ≥ c|s|²` for `|s| ≤ S` (`exists_quad`): from `1 - m̂(2s) ≤ 4 (1 - m̂(s))` for `m = ϱ ∗ ϱ` and `|ϱ̂| ≤ 1/2` far away. With `1 - K̂(t) ≤ C|t|²` and a fat kernel in `K`: `|ϱ̂(s)| ≤ K̂(2^{-L}s)` for some `L` (`exists_level`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric

namespace AlmostSureLFPP.Nea
variable {d : ℕ}

theorem one_sub_ct (m : Mollifier d) (s : Space d) : 1 - ct m.1 s = ∫ x, m.1 x * (1 - Real.cos (2 * Real.pi * inner ℝ x s)) := by
  have h := integral_sub (mol_int m) (mol_int_mul m (cont_cos s))
  rw [m.2.2.2] at h
  rw [ct, ← h]
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

theorem one_sub_ct_two (m : Mollifier d) (s : Space d) : 1 - ct m.1 ((2 : ℝ) • s) ≤ 4 * (1 - ct m.1 s) := by
  rw [one_sub_ct, one_sub_ct, ← integral_const_mul]
  refine integral_mono (mol_int_mul m (continuous_const.sub (cont_cos _))) ((mol_int_mul m (continuous_const.sub (cont_cos _))).const_mul 4) fun x => ?_
  have h1 := Real.cos_le_one (2 * Real.pi * inner ℝ x s)
  change m.1 x * _ ≤ 4 * (m.1 x * _)
  rw [inner_smul_right, show 2 * Real.pi * (2 * inner ℝ x s) = 2 * (2 * Real.pi * inner ℝ x s) by ring, Real.cos_two_mul, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (m.2.1 x)
  nlinarith [sq_nonneg (Real.cos (2 * Real.pi * inner ℝ x s) - 1)]

theorem one_sub_ct_pow (m : Mollifier d) (s : Space d) (n : ℕ) : 1 - ct m.1 ((2 : ℝ) ^ n • s) ≤ 4 ^ n * (1 - ct m.1 s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := one_sub_ct_two m ((2 : ℝ) ^ n • s)
    rw [smul_smul, ← pow_succ'] at h
    rw [pow_succ (4 : ℝ)]
    linarith

/-- **`1 - |ϱ̂(s)| ≥ c|s|²` near zero** -/
theorem exists_quad (ϱ : Mollifier d) {S : ℝ} (hS : 0 < S) (h : ∀ s, S ≤ ‖s‖ → |ct ϱ.1 s| ≤ 1 / 2) : ∃ c : ℝ, 0 < c ∧ ∀ s, ‖s‖ ≤ S → |ct ϱ.1 s| ≤ 1 - c * ‖s‖ ^ 2 := by
  refine ⟨3 / (32 * S ^ 2), by positivity, fun s hs => ?_⟩
  rcases eq_or_ne s 0 with rfl | h0
  · simpa using abs_ct_le ϱ 0
  have hs0 : 0 < ‖s‖ := norm_pos_iff.2 h0
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (x := S / ‖s‖) (y := 2) (by rwa [one_le_div hs0]) one_lt_two
  rw [le_div_iff₀ hs0] at hn1
  rw [div_lt_iff₀ hs0] at hn2
  have h1 := one_sub_ct_pow (cnv ϱ ϱ) s (n + 1)
  rw [ct_cnv, ct_cnv] at h1
  have h2 := h ((2 : ℝ) ^ (n + 1) • s) (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; exact hn2.le)
  have h3 : ct ϱ.1 ((2 : ℝ) ^ (n + 1) • s) * ct ϱ.1 ((2 : ℝ) ^ (n + 1) • s) ≤ 1 / 4 := by
    rw [← abs_mul_abs_self]; nlinarith [abs_nonneg (ct ϱ.1 ((2 : ℝ) ^ (n + 1) • s))]
  have h4 : (4 : ℝ) ^ (n + 1) * ‖s‖ ^ 2 ≤ 4 * S ^ 2 := by
    have : (4 : ℝ) ^ (n + 1) * ‖s‖ ^ 2 = 4 * (2 ^ n * ‖s‖) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, pow_succ]; norm_num; ring
    rw [this]
    have := pow_le_pow_left₀ (by positivity) hn1 2
    linarith
  set a := |ct ϱ.1 s| with ha
  have ha1 : a ≤ 1 := abs_ct_le ϱ s
  have ha0 : 0 ≤ a := abs_nonneg _
  have h5 : 3 / 4 ≤ 4 ^ (n + 1) * (1 - a * a) := by rw [ha, abs_mul_abs_self]; linarith
  have h6 : 3 / 4 * ‖s‖ ^ 2 ≤ 4 * S ^ 2 * (1 - a * a) := by
    calc 3 / 4 * ‖s‖ ^ 2 ≤ 4 ^ (n + 1) * (1 - a * a) * ‖s‖ ^ 2 := mul_le_mul_of_nonneg_right h5 (sq_nonneg _)
      _ = 4 ^ (n + 1) * ‖s‖ ^ 2 * (1 - a * a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 (by nlinarith)
  have h7 : 1 - a * a ≤ 2 * (1 - a) := by nlinarith
  have h8 : 3 / (32 * S ^ 2) * ‖s‖ ^ 2 ≤ 1 - a := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg S, mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 4 * S ^ 2)]
  linarith

theorem one_sub_ct_le {K : Mollifier d} {r : ℝ} (hK : Sup K r) (t : Space d) : 1 - ct K.1 t ≤ 2 * Real.pi ^ 2 * r ^ 2 * ‖t‖ ^ 2 := by
  have h : ∫ x, K.1 x * (2 * Real.pi ^ 2 * r ^ 2 * ‖t‖ ^ 2) = 2 * Real.pi ^ 2 * r ^ 2 * ‖t‖ ^ 2 := by rw [integral_mul_const, K.2.2.2, one_mul]
  rw [one_sub_ct, ← h]
  refine integral_mono (mol_int_mul K (continuous_const.sub (cont_cos _))) (mol_int_mul K continuous_const) fun x => ?_
  change K.1 x * _ ≤ K.1 x * _
  by_cases hx : r < ‖x‖
  · rw [hK x hx, zero_mul, zero_mul]
  refine mul_le_mul_of_nonneg_left ?_ (K.2.1 x)
  have h1 := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * inner ℝ x t)
  have h2 : (inner ℝ x t) ^ 2 ≤ r ^ 2 * ‖t‖ ^ 2 := by
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm x t).trans (mul_le_mul_of_nonneg_right (not_lt.1 hx) (norm_nonneg _))) 2
  have h3 : (2 * Real.pi * inner ℝ x t) ^ 2 / 2 = 2 * Real.pi ^ 2 * (inner ℝ x t) ^ 2 := by ring
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * Real.pi ^ 2)
  linarith

/-- **A kernel with a fat part dominates `ϱ̂` at a small enough scale.** -/
theorem exists_level {ϱ K k : Mollifier d} {l : ℝ} (hl : 0 < l) (hK : ∀ t, l * ct k.1 t ≤ ct K.1 t) (hk : ∀ a : ℝ, 0 < a → ∃ S : ℝ, ∀ s t : Space d, S ≤ ‖s‖ → ‖t‖ ≤ ‖s‖ → |ct ϱ.1 s| ≤ a * ct k.1 t) :
    ∃ L : ℕ, ∀ s : Space d, |ct ϱ.1 s| ≤ ct K.1 (((2 : ℝ) ^ L)⁻¹ • s) := by
  obtain ⟨S₁, h1⟩ := hk (1 / 2) (by norm_num)
  obtain ⟨S₂, h2⟩ := hk l hl
  set S := max (max S₁ S₂) 1
  have hS : 0 < S := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨c, hc, hq⟩ := exists_quad ϱ hS fun s hs => by
    have h := h1 s s (((le_max_left _ _).trans (le_max_left _ _)).trans hs) le_rfl
    have := (le_abs_self _).trans (abs_ct_le k s)
    linarith
  obtain ⟨r, _, hKr⟩ := exists_sup K
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (2 * Real.pi ^ 2 * r ^ 2 / c) (one_lt_two (α := ℝ))
  refine ⟨L, fun s => ?_⟩
  have h2L : (1 : ℝ) ≤ 2 ^ L := one_le_pow₀ one_le_two
  have hn : ‖((2 : ℝ) ^ L)⁻¹ • s‖ = ((2 : ℝ) ^ L)⁻¹ * ‖s‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hi : ((2 : ℝ) ^ L)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2L
  rcases le_total S ‖s‖ with hs | hs
  · refine (h2 s _ (((le_max_right _ _).trans (le_max_left _ _)).trans hs) ?_).trans (hK _)
    rw [hn]; exact mul_le_of_le_one_left (norm_nonneg _) hi
  · have h3 := one_sub_ct_le hKr (((2 : ℝ) ^ L)⁻¹ • s)
    refine (hq s hs).trans ?_
    rw [hn] at h3
    have h4 : 2 * Real.pi ^ 2 * r ^ 2 * (((2 : ℝ) ^ L)⁻¹ * ‖s‖) ^ 2 ≤ c * ‖s‖ ^ 2 := by
      rw [div_lt_iff₀ hc] at hL
      have h5 : 2 * Real.pi ^ 2 * r ^ 2 * (((2 : ℝ) ^ L)⁻¹) ^ 2 ≤ c := by
        calc _ ≤ 2 ^ L * c * (((2 : ℝ) ^ L)⁻¹) ^ 2 := mul_le_mul_of_nonneg_right hL.le (by positivity)
          _ = c * ((2 : ℝ) ^ L)⁻¹ := by field_simp
          _ ≤ c := mul_le_of_le_one_right hc.le hi
      calc _ = 2 * Real.pi ^ 2 * r ^ 2 * (((2 : ℝ) ^ L)⁻¹) ^ 2 * ‖s‖ ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h5 (sq_nonneg _)
    linarith

end AlmostSureLFPP.Nea
