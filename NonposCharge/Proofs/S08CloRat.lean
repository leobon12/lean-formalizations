import NonposCharge.Proofs.S08CloBdd

/-!
# Theorem 8.6 (`thm:closure`), part 4: the profile `C̄ a_t` (Step 4) and the ratios `a_{t+u}/a_t` (Step 5)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Clo

variable {d : ℕ} [NeZero d]

/-- **Step 4**: `C̄ a_t` is an upper profile on `[0,∞)` with bounded `ρ_t`. -/
theorem exists_profile (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) :
    ∃ Cb K₀ ρ : ℝ, 0 < Cb ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P),
      IsUpperProfile S ξ univ K₀ (fun t => Cb * S.a ξ t) ∧ ∀ t : ℝ≥0, S.rho ξ (fun t => Cb * S.a ξ t) t ≤ ρ := by
  obtain ⟨C, hC1, hC⟩ := exists_A_le hd K hξ hq
  obtain ⟨hratio, -, -⟩ := normalizer_lower_ratio.{_, 0, 0} hd K hξ
  obtain ⟨c, hc, hratio⟩ := hratio (1 / 100) (by norm_num)
  have hC0 : 0 < C := by linarith
  refine ⟨C, c⁻¹, max 1 C, hC0, fun {Ω _ P} S => ⟨⟨Or.inr rfl, fun t _ => mul_pos hC0 (S.a_pos hξ t), fun t _ => hC S t, fun t _ k hk => ?_⟩, fun t => ?_⟩⟩
  · have h1 := hratio S (t - k) k
    rw [tsub_add_cancel_of_le hk, NNReal.coe_natCast, neg_mul, Real.rpow_neg zero_le_two] at h1
    set E := (2 : ℝ) ^ ((chi K ξ + 1 / 100) * (k : ℝ)) with hE
    have hE0 : 0 < E := Real.rpow_pos_of_pos two_pos _
    have h2 : S.a ξ (t - k) ≤ c⁻¹ * E * S.a ξ t := by
      calc S.a ξ (t - k) = c⁻¹ * E * (c * E⁻¹ * S.a ξ (t - k)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
    calc C * S.a ξ (t - k) ≤ C * (c⁻¹ * E * S.a ξ t) := mul_le_mul_of_nonneg_left h2 hC0.le
      _ = _ := by ring
  · refine max_le_max le_rfl (Finset.sup'_le _ _ fun k _ => le_of_eq ?_)
    exact mul_div_cancel_right₀ _ (S.a_pos hξ _).ne'

/-- **Step 5** for integers `u = m`. -/
theorem exists_int_upper (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t : ℝ≥0) (m : ℕ),
      S.a ξ (t + m) ≤ C * (2 : ℝ) ^ (-(chi K ξ - δ) * m) * S.a ξ t := by
  by_cases hne : ∃ (Ω₀ : Type _) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀), Nonempty (Setup K P₀)
  swap
  · exact ⟨1, one_pos, fun {Ω _ P} S => absurd ⟨Ω, _, P, ⟨S⟩⟩ hne⟩
  obtain ⟨Ω₀, _, P₀, ⟨S₀⟩⟩ := hne
  obtain ⟨Cb, K₀, _, hCb, hprof⟩ := exists_profile hd K hξ hq
  obtain ⟨-, ⟨c₀, hc₀, hAlow⟩, -⟩ := inserted_distance_comparison.{0, _, 0, 0} hd K hξ hq
  have hδ2 : 0 < δ / 2 := by positivity
  obtain ⟨M, hM0, hM⟩ := S07Gap.exists_linear_bound (tendsto_log_a_nat hd K hξ S₀) hδ2
  obtain ⟨c, C, hc, hC, hco⟩ := coarse_comparison hd K hξ hq K₀ hδ2
  obtain ⟨D, hD, hDb⟩ := S08Rec.exists_gauss_bound hc (ξ ^ 2 / 2 + (chi K ξ - δ))
  have hA : ∀ m : ℕ, S₀.a ξ m ≤ (2 : ℝ) ^ M * (2 : ℝ) ^ (-(chi K ξ - δ / 2) * m) := fun m => by
    rw [← Real.rpow_add two_pos, ← Real.logb_le_iff_le_rpow one_lt_two (S₀.a_pos hξ m)]
    have := (abs_le.1 (hM m)).2
    linarith
  set G : ℝ := C * Cb * (Cb * (2 : ℝ) ^ M) + C * Cb + C * Cb * D with hG
  have hG0 : 0 < G := by positivity
  refine ⟨1 + c₀⁻¹ * G, by positivity, fun {Ω _ P} S t m => ?_⟩
  have ha := S.a_pos hξ t
  have ham := S.a_pos hξ (t + m)
  set E : ℝ := (2 : ℝ) ^ (-(chi K ξ - δ) * m) with hE
  have hE0 : 0 < E := Real.rpow_pos_of_pos two_pos _
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [hE, Nat.cast_zero, Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one, add_zero]
    exact le_mul_of_one_le_left ha.le (le_add_of_nonneg_right (by positivity))
  have hp := (hprof S).1
  have h := (hAlow S (t + m)).trans (hco S _ _ hp m t hm (mem_univ _) (mem_univ _))
  have hAm : S.A ξ m ≤ ENNReal.ofReal (Cb * ((2 : ℝ) ^ M * (2 : ℝ) ^ (-(chi K ξ - δ / 2) * m))) :=
    (hp.A_le m (mem_univ _)).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by rw [S.a_eq S₀]; exact hA m) hCb.le))
  have h1 := h.trans (add_le_add (add_le_add (mul_le_mul' le_rfl hAm) le_rfl) le_rfl)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have t1 : C * (2 : ℝ) ^ (δ / 2 * m) * (Cb * S.a ξ t) * (Cb * ((2 : ℝ) ^ M * (2 : ℝ) ^ (-(chi K ξ - δ / 2) * m))) =
      C * Cb * (Cb * (2 : ℝ) ^ M) * (E * S.a ξ t) := by
    have e : E = (2 : ℝ) ^ (δ / 2 * m) * (2 : ℝ) ^ (-(chi K ξ - δ / 2) * m) := by
      rw [hE, ← Real.rpow_add two_pos]; congr 1; ring
    rw [e]; ring
  have t2 : C * (2 : ℝ) ^ (-(chi K ξ + 1 / 4) * m) * (Cb * S.a ξ t) ≤ C * Cb * (E * S.a ξ t) := by
    have e : (2 : ℝ) ^ (-(chi K ξ + 1 / 4) * m) ≤ E :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_right (by linarith) m.cast_nonneg)
    calc _ = C * Cb * ((2 : ℝ) ^ (-(chi K ξ + 1 / 4) * m) * S.a ξ t) := by ring
      _ ≤ _ := by gcongr
  have t3 : C * Real.exp (-c * (m : ℝ) ^ 2 / Real.log ((m : ℝ) + 2)) * (Cb * S.a ξ (t + m)) ≤ C * Cb * D * (E * S.a ξ t) := by
    have h2 := (normalizer_upper_ratio hd hξ S).2 t m
    rw [NNReal.coe_natCast] at h2
    have e : (2 : ℝ) ^ (ξ ^ 2 * m / 2) = (2 : ℝ) ^ ((ξ ^ 2 / 2 + (chi K ξ - δ)) * m) * E := by
      rw [hE, ← Real.rpow_add two_pos]; congr 1; ring
    rw [e] at h2
    calc _ ≤ C * Real.exp (-c * (m : ℝ) ^ 2 / Real.log ((m : ℝ) + 2)) * (Cb * ((2 : ℝ) ^ ((ξ ^ 2 / 2 + (chi K ξ - δ)) * m) * E * S.a ξ t)) := by gcongr
      _ = C * Cb * (E * S.a ξ t) * (Real.exp (-c * (m : ℝ) ^ 2 / Real.log ((m : ℝ) + 2)) * (2 : ℝ) ^ ((ξ ^ 2 / 2 + (chi K ξ - δ)) * m)) := by ring
      _ ≤ C * Cb * (E * S.a ξ t) * D := mul_le_mul_of_nonneg_left (hDb m) (by positivity)
      _ = _ := by ring
  rw [t1] at h1
  have h3 : c₀ * S.a ξ (t + m) ≤ G * (E * S.a ξ t) := by rw [hG]; linarith
  calc S.a ξ (t + m) = c₀⁻¹ * (c₀ * S.a ξ (t + m)) := by field_simp
    _ ≤ c₀⁻¹ * (G * (E * S.a ξ t)) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ ≤ E * S.a ξ t + c₀⁻¹ * (G * (E * S.a ξ t)) := le_add_of_nonneg_left (by positivity)
    _ = _ := by ring

/-- **Step 5**, part (a) of the theorem. -/
theorem exists_ratio (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t u : ℝ≥0),
      C⁻¹ * (2 : ℝ) ^ (-(chi K ξ + δ) * u) ≤ S.a ξ (t + u) / S.a ξ t ∧
        S.a ξ (t + u) / S.a ξ t ≤ C * (2 : ℝ) ^ (-(chi K ξ - δ) * u) := by
  obtain ⟨C, hC, hint⟩ := exists_int_upper hd K hξ hq hδ
  obtain ⟨hlow, -, hratio⟩ := normalizer_lower_ratio.{_, 0, _} hd K hξ
  obtain ⟨c, hc, hlow⟩ := hlow δ hδ
  obtain ⟨C₁, hC₁, hratio⟩ := hratio 1
  set F := (2 : ℝ) ^ |chi K ξ - δ| with hF
  have hF0 : 0 < F := Real.rpow_pos_of_pos two_pos _
  refine ⟨c⁻¹ + C₁ * C * F, by positivity, fun {Ω _ P} S t u => ⟨?_, ?_⟩⟩
  · have ha := S.a_pos hξ t
    rw [le_div_iff₀ ha]
    refine le_trans ?_ (hlow S t u)
    have h1 : (c⁻¹ + C₁ * C * F)⁻¹ ≤ c := by
      rw [inv_le_comm₀ (by positivity) hc]; exact le_add_of_nonneg_right (by positivity)
    gcongr
  · have ha := S.a_pos hξ t
    set m := ⌊u⌋₊ with hm
    obtain ⟨v, hv⟩ : ∃ v : ℝ≥0, u = m + v := ⟨u - m, (add_tsub_cancel_of_le (Nat.floor_le zero_le)).symm⟩
    have hv1 : v ≤ 1 := by
      have h1 := (Nat.lt_floor_add_one u).le
      rw [← hm] at h1
      nth_rewrite 1 [hv] at h1
      exact le_of_add_le_add_left h1
    have h2 := (hratio S (t + m) v hv1).2
    rw [add_assoc, ← hv, div_le_iff₀ (S.a_pos hξ _)] at h2
    have huR : (u : ℝ) = m + v := by rw [hv]; push_cast; rfl
    have hvR : (v : ℝ) ≤ 1 := by exact_mod_cast hv1
    have h3 : (2 : ℝ) ^ (-(chi K ξ - δ) * m) ≤ F * (2 : ℝ) ^ (-(chi K ξ - δ) * u) := by
      rw [hF, ← Real.rpow_add two_pos]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      rw [huR]
      have h4 : (chi K ξ - δ) * v ≤ |chi K ξ - δ| * 1 := by
        calc _ ≤ |chi K ξ - δ| * v := mul_le_mul_of_nonneg_right (le_abs_self _) v.coe_nonneg
          _ ≤ _ := mul_le_mul_of_nonneg_left hvR (abs_nonneg _)
      linarith
    rw [div_le_iff₀ ha]
    set E := (2 : ℝ) ^ (-(chi K ξ - δ) * u) with hE
    have hE0 : 0 < E := Real.rpow_pos_of_pos two_pos _
    calc S.a ξ (t + u) ≤ C₁ * (C * (F * E) * S.a ξ t) := by
          refine h2.trans (mul_le_mul_of_nonneg_left ((hint S t m).trans ?_) hC₁.le)
          gcongr
      _ = C₁ * C * F * E * S.a ξ t := by ring
      _ ≤ _ := by
          have : 0 ≤ c⁻¹ * E * S.a ξ t := by positivity
          linarith

end NonposCharge.Proofs.Clo
