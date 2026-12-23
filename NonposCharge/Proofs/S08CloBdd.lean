import NonposCharge.Proofs.S08CloUp

/-!
# Theorem 8.6 (`thm:closure`), part 3: `sup_n R_n < ∞` (Steps 1, 3), and `A_t ≤ C a_t` (Step 4)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Clo

/-- The conditions on `λ = T √s` for large `s`; `x = m`, `T = 2^{c₁m}`. -/
theorem size_numbers {x T q Q τ : ℝ} (hx : 0 ≤ x) (hT : 1 ≤ T) (hτ1 : τ ≤ 1) (hQ : 4 * (x + 2) * T ≤ Q) (hq : Q ≤ q) :
    x ≤ q ^ 2 ∧ 1 ≤ T * q ∧ T * q ≤ q ^ 2 ∧ T * q * τ * x ≤ Real.log 2 + q ^ 2 / 2 ∧
      2 * Real.exp (T * q * τ * x) ≤ (2 : ℝ) ^ (-(x / 10)) * Real.exp (q ^ 2 - 1) := by
  have h1 : 4 * (x + 2) * T ≤ q := hQ.trans hq
  have h2 : 4 * (x + 2) ≤ 4 * (x + 2) * T := le_mul_of_one_le_right (by positivity) hT
  have hq8 : 8 ≤ q := by linarith
  have h3 : q * 1 ≤ q * q := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hTq : 0 ≤ T * q := mul_nonneg (by linarith) (by linarith)
  have hTx : 4 * (x * T) ≤ q := by nlinarith
  have h4 : T ≤ q := by nlinarith
  have h5 : T * q * τ * x ≤ q ^ 2 / 4 := by
    have a1 : T * q * τ * x ≤ T * q * 1 * x := by gcongr
    have a2 : 4 * (x * T) * q ≤ q * q := mul_le_mul_of_nonneg_right hTx (by linarith)
    nlinarith
  have hl0 := Real.log_pos one_lt_two
  have hl1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith [sq_nonneg q], ?_⟩
  have e : 2 * Real.exp (T * q * τ * x) = Real.exp (Real.log 2 + T * q * τ * x) := by rw [Real.exp_add, Real.exp_log two_pos]
  rw [e, Real.rpow_def_of_pos two_pos, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h6 : Real.log 2 * (x / 10) ≤ 1 * (x / 10) := mul_le_mul_of_nonneg_right hl1 (by positivity)
  nlinarith

/-- The two bounds for `E g` contradict each other. -/
theorem final_numbers {x T q g ε C L c₁ : ℝ} (hx : 1 ≤ x) (hT : 1 ≤ T) (hg : 0 < g) (hC : 0 < C) (hL : 0 ≤ L) (hq1 : 1 ≤ q) (hq : 8 * L / g + 8 ≤ q) (hε : ε ≤ g / 4)
    (h1 : C * √(1 + c₁ * x) ≤ g / 4 * x) (h2 : 2 * C ≤ g / 8 * x)
    (h : g * (T * q * x) ≤ T * q * ε * x + L + C * (T * q) * √(1 + c₁ * x) + C * √((q ^ 2 + 1) * T)) : False := by
  set l := T * q with hl
  have hql : q ≤ l := le_mul_of_one_le_left (by linarith) hT
  have hl0 : 0 < l := by linarith
  have hx0 : 0 < x := by linarith
  have h3 : √((q ^ 2 + 1) * T) ≤ 2 * l := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have a1 : q ^ 2 + 1 ≤ 2 * q ^ 2 := by nlinarith
    have a2 : T ≤ T ^ 2 := by nlinarith
    calc (q ^ 2 + 1) * T ≤ 2 * q ^ 2 * T ^ 2 := mul_le_mul a1 a2 (by linarith) (by positivity)
      _ ≤ (2 * l) ^ 2 := by rw [hl]; nlinarith [sq_nonneg (T * q)]
  have a1 : C * √((q ^ 2 + 1) * T) ≤ l * (g / 8 * x) := by
    calc _ ≤ C * (2 * l) := mul_le_mul_of_nonneg_left h3 hC.le
      _ = l * (2 * C) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hl0.le
  have a2 : C * l * √(1 + c₁ * x) ≤ l * (g / 4 * x) := by
    calc _ = l * (C * √(1 + c₁ * x)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hl0.le
  have a3 : l * ε * x ≤ l * (g / 4) * x := by gcongr
  have a4 : 8 * L + 8 * g ≤ g * l := by
    have : g * (8 * L / g + 8) ≤ g * l := mul_le_mul_of_nonneg_left (hq.trans hql) hg.le
    have e : g * (8 * L / g + 8) = 8 * L + 8 * g := by field_simp
    linarith
  have a5 : g * l ≤ g * l * x := le_mul_of_one_le_right (by positivity) hx
  nlinarith

variable {d : ℕ} [NeZero d]

/-- `R_n` is bounded, for a suitable `η`. -/
theorem envR_bddAbove (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) :
    ∃ η ∈ Ioc (0 : ℝ) (1 / 200), ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), BddAbove (range (S.envR ξ η)) := by
  obtain ⟨Cpp, hCpp⟩ := exists_isFloorConst.{0} K
  obtain ⟨κ, τ, m₄, hκ, hτ, hτ1, hlow⟩ := mean_lower hd K hξ hq hCpp
  obtain ⟨C, hC, hup⟩ := mean_upper hd K hξ hq hCpp
  obtain ⟨hAadd, -⟩ := inserted_distance_comparison.{_, 0, 0, 0} hd K hξ hq
  set g := κ * τ with hg
  have hg0 : 0 < g := mul_pos hκ hτ
  set ε := min (g / 4) (1 / 2) with hεd
  obtain ⟨ηε, hηε, hup⟩ := hup ε ⟨lt_min (by positivity) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  set η : ℝ := min ηε (1 / 200) with hηd
  have hη : η ∈ Ioc (0 : ℝ) (1 / 200) := ⟨lt_min hηε (by norm_num), min_le_right _ _⟩
  obtain ⟨Λη, hΛ⟩ := record_deficit_bounded hd K hξ hq hη
  set Λ := max Λη 0 with hΛd
  obtain ⟨m₂, hup⟩ := hup η hη (min_le_left _ _) Λ (le_max_right _ _)
  set c₁ : ℝ := 2 * (d : ℝ) + 1 with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  set L := Real.log (3 * Λ + 2) with hLd
  have hL : 0 ≤ L := Real.log_nonneg (by linarith [le_max_right Λη 0])
  refine ⟨η, hη, fun {Ω _ P} S => ?_⟩
  by_contra hR
  -- the choice of `m`
  obtain ⟨m, hm4, hm2, hm1, hmC, hmg⟩ : ∃ m : ℕ, m₄ ≤ m ∧ m₂ ≤ m ∧ (1 : ℝ) ≤ m ∧ (C / (g / 4)) ^ 2 * (1 + c₁) ≤ m ∧ 2 * C / (g / 8) ≤ m := by
    obtain ⟨n₁, h1⟩ := exists_nat_ge ((C / (g / 4)) ^ 2 * (1 + c₁))
    obtain ⟨n₂, h2⟩ := exists_nat_ge (2 * C / (g / 8))
    refine ⟨m₄ + m₂ + 1 + n₁ + n₂, by omega, by omega, ?_, ?_, ?_⟩ <;> push_cast <;>
      linarith [m₄.cast_nonneg (α := ℝ), m₂.cast_nonneg (α := ℝ), n₁.cast_nonneg (α := ℝ), n₂.cast_nonneg (α := ℝ)]
  have hsq : C * √(1 + c₁ * m) ≤ g / 4 * m := by
    have h1 : √(1 + c₁ * m) ≤ m / (C / (g / 4)) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [div_pow, le_div_iff₀ (by positivity)]
      calc (1 + c₁ * m) * (C / (g / 4)) ^ 2 ≤ ((1 + c₁) * m) * (C / (g / 4)) ^ 2 := by gcongr; linarith
        _ = ((C / (g / 4)) ^ 2 * (1 + c₁)) * m := by ring
        _ ≤ m * m := by gcongr
        _ = _ := by ring
    calc _ ≤ C * (m / (C / (g / 4))) := mul_le_mul_of_nonneg_left h1 hC.le
      _ = _ := by field_simp
  have hC2 : 2 * C ≤ g / 8 * m := by
    have := (div_le_iff₀ (by positivity : 0 < g / 8)).1 hmg
    linarith
  -- the choice of `n`
  set T : ℝ := (2 : ℝ) ^ (c₁ * m) with hTd
  have hT : 1 ≤ T := Real.one_le_rpow one_le_two (by positivity)
  set Q : ℝ := 4 * ((m : ℝ) + 2) * T + (8 * L / g + 8) with hQd
  have hLg : 0 ≤ 8 * L / g := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  obtain ⟨N, hN⟩ : ∃ N, Real.exp (Q ^ 2) < S.envR ξ η N := by
    by_contra! h
    exact hR ⟨_, forall_mem_range.2 h⟩
  obtain ⟨n, hn, hrec⟩ := S08Rec.exists_record hξ S (fun n => (hAadd S n 0).1.ne) hR (max N (2 * m))
  have hRn : Real.exp (Q ^ 2) < S.envR ξ η n := hN.trans_le (envR_mono S ξ η ((le_max_left _ _).trans hn.le))
  have hRpos : 0 < S.envR ξ η n := one_pos.trans_le (S.one_le_envR ξ η n)
  set s := S.sN ξ η n with hsd
  have hs : Q ^ 2 ≤ s := by
    have := (Real.lt_log_iff_exp_lt hRpos).2 hRn
    rw [hsd, Setup.sN]; linarith
  have hs0 : 0 ≤ s := (sq_nonneg Q).trans hs
  set q := √s with hqd
  have hq2 : q ^ 2 = s := Real.sq_sqrt hs0
  have hqQ : Q ≤ q := Real.le_sqrt_of_sq_le hs
  have hRe : S.envR ξ η n = Real.exp (q ^ 2 - 1) := by
    rw [hq2, hsd, Setup.sN, add_sub_cancel_left, Real.exp_log hRpos]
  obtain ⟨n1, n2, n3, n4, n5⟩ := size_numbers (x := m) (T := T) (q := q) (Q := Q) m.cast_nonneg hT hτ1 (by rw [hQd]; linarith) hqQ
  have ha : S.a ξ n ≤ Λ * S.envC ξ η n := ((hΛ S).1 n hrec).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (S.envC_pos hξ η n).le)
  obtain ⟨w₀, w₁, hV, hE⟩ := hup S m n (T * q) hm2 ((le_max_right _ _).trans hn.le) ha (by rw [← hsd, ← hq2]; exact n1) n2 (by rw [← hsd, ← hq2]; exact n3)
  have h1 := hlow η hη S ⟨n, m, T * q, w₀, w₁⟩ hV hrec hm4 (by rw [hRe]; exact n5) (by change _ ≤ _ + s / 2; rw [← hq2]; exact n4)
  have h2 := h1.trans hE
  rw [← hsd, ← hq2] at h2
  refine final_numbers (x := m) (T := T) (q := q) (g := g) (ε := ε) (C := C) (L := L) (c₁ := c₁) hm1 hT hg0 hC hL ?_ ?_ (min_le_left _ _) hsq hC2 ?_
  · have : 0 ≤ 4 * ((m : ℝ) + 2) * T := by positivity
    linarith
  · have : 0 ≤ 4 * ((m : ℝ) + 2) * T := by positivity
    linarith
  · refine le_trans (le_of_eq ?_) h2
    rw [hg]; ring

/-- The bound for `R_n` does not depend on the setup. -/
theorem exists_envR_bound (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) :
    ∃ η ∈ Ioc (0 : ℝ) (1 / 200), ∃ R : ℝ, 1 ≤ R ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (n : ℕ), S.envR ξ η n ≤ R := by
  obtain ⟨η, hη, h⟩ := envR_bddAbove hd K hξ hq
  by_cases hne : ∃ (Ω₀ : Type _) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀), Nonempty (Setup K P₀)
  swap
  · exact ⟨η, hη, 1, le_rfl, fun {Ω _ P} S => absurd ⟨Ω, _, P, ⟨S⟩⟩ hne⟩
  obtain ⟨Ω₀, _, P₀, ⟨S₀⟩⟩ := hne
  obtain ⟨R, hR⟩ := h S₀
  exact ⟨η, hη, max 1 R, le_max_left _ _, fun {Ω _ P} S n => by
    rw [Occ.envR_eq hd hξ η S S₀ n]; exact (hR ⟨n, rfl⟩).trans (le_max_right _ _)⟩

/-- **Step 4**: `A_t ≤ C a_t` for real `t`. -/
theorem exists_A_le (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t : ℝ≥0), S.A ξ t ≤ ENNReal.ofReal (C * S.a ξ t) := by
  obtain ⟨η, hη, R, hR1, hR⟩ := exists_envR_bound hd K hξ hq
  obtain ⟨hAadd, -⟩ := inserted_distance_comparison.{_, 0, 0, 0} hd K hξ hq
  obtain ⟨K₀, -, henv⟩ := envelope_properties hd K hξ hq
  obtain ⟨-, -, hratio⟩ := normalizer_lower_ratio.{0, 0, _} hd K hξ
  obtain ⟨C₁, hC₁, hratio⟩ := hratio 1
  have hR0 : 0 < R := by linarith
  refine ⟨1 + (2 : ℝ) ^ (ξ ^ 2 / 2) * R * C₁, le_add_of_nonneg_right (by positivity), fun {Ω _ P} S t => ?_⟩
  set n := ⌊t⌋₊ with hn
  obtain ⟨u, hu⟩ : ∃ u : ℝ≥0, t = n + u := ⟨t - n, (add_tsub_cancel_of_le (Nat.floor_le zero_le)).symm⟩
  have hu1 : u ≤ 1 := by
    have h1 := (Nat.lt_floor_add_one t).le
    rw [← hn] at h1
    nth_rewrite 1 [hu] at h1
    exact le_of_add_le_add_left h1
  have ha := S.a_pos hξ t
  have han := S.a_pos hξ n
  have h1 : S.A ξ n ≤ ENNReal.ofReal (R * S.a ξ n) := by
    rw [← ENNReal.ofReal_toReal (hAadd S n 0).1.ne]
    refine ENNReal.ofReal_le_ofReal ((toReal_A_le_envB S hξ η n).trans ?_)
    exact mul_le_mul (hR S n) ((henv η hη S).1.1 n) (S.envC_pos hξ η n).le hR0.le
  have h2 : S.a ξ n ≤ C₁ * S.a ξ t := by
    have h3 := (hratio S n u hu1).1
    rw [← hu, le_div_iff₀ han, inv_mul_le_iff₀ hC₁] at h3
    exact h3
  have h4 : (2 : ℝ) ^ (ξ ^ 2 * u / 2) ≤ (2 : ℝ) ^ (ξ ^ 2 / 2) := by
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have h5 : (u : ℝ) ≤ 1 := by exact_mod_cast hu1
    nlinarith [sq_nonneg ξ]
  have h6 := (hAadd S n u).2
  rw [← hu] at h6
  refine h6.trans ((mul_le_mul' (ENNReal.ofReal_le_ofReal h4) h1).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (2 : ℝ) ^ (ξ ^ 2 / 2) * (R * S.a ξ n) ≤ (2 : ℝ) ^ (ξ ^ 2 / 2) * (R * (C₁ * S.a ξ t)) := by gcongr
    _ ≤ _ := by linarith

end NonposCharge.Proofs.Clo
