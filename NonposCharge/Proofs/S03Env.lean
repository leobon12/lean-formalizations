import NonposCharge.Defs.S07
import NonposCharge.Proofs.S03Low
import NonposCharge.Proofs.S04Aco

/-!
# Lemma 7.2 (`lem:envelope`): properties of the envelopes
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem two_rpow_pos (x : ℝ) : 0 < (2 : ℝ) ^ x := Real.rpow_pos_of_pos two_pos x

theorem envC_le (S : Setup K P) (ξ η : ℝ) {n j : ℕ} (h : j ≤ n) :
    S.envC ξ η n ≤ S.a ξ j * (2 : ℝ) ^ (-(chi K ξ - η) * ((n : ℝ) - j)) :=
  Finset.inf'_le _ (Finset.mem_range.2 (Nat.lt_succ_of_le h))

theorem le_envC (S : Setup K P) (ξ η : ℝ) {n : ℕ} {x : ℝ}
    (h : ∀ j ≤ n, x ≤ S.a ξ j * (2 : ℝ) ^ (-(chi K ξ - η) * ((n : ℝ) - j))) : x ≤ S.envC ξ η n :=
  Finset.le_inf' _ _ fun j hj => h j (Nat.le_of_lt_succ (Finset.mem_range.1 hj))

/-- The minimum in the definition of `𝒞_n` is attained. -/
theorem exists_envC_eq (S : Setup K P) (ξ η : ℝ) (n : ℕ) :
    ∃ j ≤ n, S.envC ξ η n = S.a ξ j * (2 : ℝ) ^ (-(chi K ξ - η) * ((n : ℝ) - j)) := by
  obtain ⟨j, hj, h⟩ := Finset.exists_mem_eq_inf' (Finset.nonempty_range_add_one (n := n)) fun j : ℕ =>
    S.a ξ j * (2 : ℝ) ^ (-(chi K ξ - η) * ((n : ℝ) - j))
  exact ⟨j, Nat.le_of_lt_succ (Finset.mem_range.1 hj), h⟩

theorem envC_le_a (S : Setup K P) (ξ η : ℝ) (n : ℕ) : S.envC ξ η n ≤ S.a ξ n := by
  simpa using envC_le S ξ η (le_refl n)

theorem div_le_envR (S : Setup K P) (ξ η : ℝ) {n j : ℕ} (h : j ≤ n) :
    (S.A ξ j).toReal / S.envC ξ η j ≤ S.envR ξ η n :=
  le_max_of_le_right (Finset.le_sup' (fun j : ℕ => (S.A ξ j).toReal / S.envC ξ η j) (Finset.mem_range.2 (Nat.lt_succ_of_le h)))

theorem envR_le (S : Setup K P) (ξ η : ℝ) {n : ℕ} {x : ℝ} (h1 : 1 ≤ x)
    (h : ∀ j ≤ n, (S.A ξ j).toReal / S.envC ξ η j ≤ x) : S.envR ξ η n ≤ x :=
  max_le h1 (Finset.sup'_le _ _ fun j hj => h j (Nat.le_of_lt_succ (Finset.mem_range.1 hj)))

theorem envR_mono (S : Setup K P) (ξ η : ℝ) {m n : ℕ} (h : m ≤ n) : S.envR ξ η m ≤ S.envR ξ η n :=
  envR_le S ξ η (S.one_le_envR ξ η n) fun _ hj => div_le_envR S ξ η (hj.trans h)

/-- `A_n ≤ B_n`, for the real number `A_n`. -/
theorem toReal_A_le_envB (S : Setup K P) {ξ : ℝ} (hξ : 0 < ξ) (η : ℝ) (n : ℕ) : (S.A ξ n).toReal ≤ S.envB ξ η n :=
  (div_le_iff₀ (S.envC_pos hξ η n)).1 (div_le_envR S ξ η le_rfl)

theorem envProfile_nat (S : Setup K P) (ξ η : ℝ) (n : ℕ) : S.envProfile ξ η n = S.envB ξ η n := by
  simp [Setup.envProfile]

/-- (a), second part. -/
theorem envC_sub_ge (S : Setup K P) (ξ η : ℝ) {n k : ℕ} (hk : k ≤ n) :
    (2 : ℝ) ^ ((chi K ξ - η) * k) * S.envC ξ η n ≤ S.envC ξ η (n - k) := by
  refine le_envC S ξ η fun j hj => ?_
  refine (mul_le_mul_of_nonneg_left (envC_le S ξ η (hj.trans (Nat.sub_le n k))) (two_rpow_pos _).le).trans_eq ?_
  rw [mul_left_comm, ← Real.rpow_add two_pos, Nat.cast_sub hk]
  congr 2
  ring

/-- (a), the exponent. -/
theorem tendsto_logb_envC (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {η : ℝ} (hη : 0 < η) (S : Setup K P) :
    Tendsto (fun n : ℕ => Real.logb 2 (S.envC ξ η n) / n) atTop (𝓝 (-chi K ξ)) := by
  refine tendsto_order.2 ⟨fun x hx => ?_, fun x hx => ?_⟩
  · set δ : ℝ := (-chi K ξ - x) / 2 with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    obtain ⟨c, hc, h⟩ := (normalizer_lower_ratio.{_, 0, 0} hd K hξ).1 δ hδ0
    have ha := S.a_pos hξ 0
    have hca : 0 < c * S.a ξ 0 := mul_pos hc ha
    have hlow : ∀ n : ℕ, c * S.a ξ 0 * (2 : ℝ) ^ (-(chi K ξ + δ) * n) ≤ S.envC ξ η n := fun n => by
      refine le_envC S ξ η fun j hj => ?_
      have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
      have h1 := h S 0 j
      rw [zero_add, NNReal.coe_natCast] at h1
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (two_rpow_pos _).le)
      have e : c * (2 : ℝ) ^ (-(chi K ξ + δ) * j) * S.a ξ 0 * (2 : ℝ) ^ (-(chi K ξ - η) * ((n : ℝ) - j)) =
          c * S.a ξ 0 * (2 : ℝ) ^ (-(chi K ξ + δ) * j + -(chi K ξ - η) * ((n : ℝ) - j)) := by
        rw [Real.rpow_add two_pos]; ring
      rw [e]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) hca.le
      have := mul_nonneg (add_pos hδ0 hη).le (sub_nonneg.2 hj')
      linarith
    have hlim : Tendsto (fun n : ℕ => Real.logb 2 (c * S.a ξ 0) / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
    filter_upwards [hlim.eventually_const_lt (neg_lt_zero.2 hδ0), eventually_gt_atTop 0] with n hn hn0
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    have h2 := Real.logb_le_logb_of_le one_lt_two (mul_pos hca (two_rpow_pos _)) (hlow n)
    rw [Real.logb_mul hca.ne' (two_rpow_pos _).ne', Real.logb_rpow two_pos (by norm_num)] at h2
    rw [lt_div_iff₀ hn0'] at hn ⊢
    have h3 : x * n = -(chi K ξ + δ) * n + -δ * n := by rw [hδ]; ring
    linarith
  · filter_upwards [(tendsto_log_a_nat hd K hξ S).eventually_lt_const hx] with n hn
    refine lt_of_le_of_lt ?_ hn
    exact div_le_div_of_nonneg_right (Real.logb_le_logb_of_le one_lt_two (S.envC_pos hξ η n) (envC_le_a S ξ η n)) n.cast_nonneg

/-- (b), the comparison of `𝒞_{n-k}` with `𝒞_n`; `c` is the constant of Lemma 3.6(a) for `δ = 1/100`. -/
theorem envC_sub_le {ξ : ℝ} (hξ : 0 < ξ) {η : ℝ} (hη : 0 < η) (S : Setup K P) {c : ℝ} (hc : 0 < c)
    (h : ∀ s u : ℝ≥0, c * (2 : ℝ) ^ (-(chi K ξ + 1 / 100) * u) * S.a ξ s ≤ S.a ξ (s + u)) {n k : ℕ} (hk : k ≤ n) :
    S.envC ξ η (n - k) ≤ max 1 c⁻¹ * (2 : ℝ) ^ ((chi K ξ + 1 / 100) * k) * S.envC ξ η n := by
  have hCn := S.envC_pos hξ η n
  obtain ⟨j, hj, he⟩ := exists_envC_eq S ξ η n
  rcases le_or_gt j (n - k) with hjk | hjk
  · have h1 : S.envC ξ η (n - k) ≤ (2 : ℝ) ^ ((chi K ξ - η) * k) * S.envC ξ η n := by
      refine (envC_le S ξ η hjk).trans_eq ?_
      rw [he, mul_left_comm, ← Real.rpow_add two_pos, Nat.cast_sub hk]
      congr 2
      ring
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hCn.le)
    calc (2 : ℝ) ^ ((chi K ξ - η) * k) ≤ (2 : ℝ) ^ ((chi K ξ + 1 / 100) * k) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_right (by linarith) k.cast_nonneg)
      _ ≤ _ := le_mul_of_one_le_left (two_rpow_pos _).le (le_max_left _ _)
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hjk.le
    have hnk : ((n - k : ℕ) : ℝ) = n - k := Nat.cast_sub hk
    have hik : (i : ℝ) ≤ k := by
      have : i ≤ k := by omega
      exact_mod_cast this
    have h1 := h (n - k : ℕ) i
    rw [NNReal.coe_natCast, ← Nat.cast_add] at h1
    have h2 : c * (2 : ℝ) ^ (-(chi K ξ + 1 / 100) * k) * S.envC ξ η (n - k) ≤ S.envC ξ η n := by
      rw [he]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (two_rpow_pos _).le)
      have e : c * (2 : ℝ) ^ (-(chi K ξ + 1 / 100) * i) * S.a ξ (n - k : ℕ) * (2 : ℝ) ^ (-(chi K ξ - η) * ((n : ℝ) - (n - k + i : ℕ))) =
          c * (2 : ℝ) ^ (-(chi K ξ + 1 / 100) * i + -(chi K ξ - η) * ((n : ℝ) - (n - k + i : ℕ))) * S.a ξ (n - k : ℕ) := by
        rw [Real.rpow_add two_pos]; ring
      rw [e]
      refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) hc.le) (envC_le_a S ξ η _)
        (S.envC_pos hξ η _).le (mul_pos hc (two_rpow_pos _)).le
      rw [Nat.cast_add, hnk]
      have := mul_nonneg (show (0 : ℝ) ≤ 1 / 100 + η by linarith) (sub_nonneg.2 hik)
      linarith
    have h3 : S.envC ξ η (n - k) = c⁻¹ * (2 : ℝ) ^ ((chi K ξ + 1 / 100) * k) * (c * (2 : ℝ) ^ (-(chi K ξ + 1 / 100) * k) * S.envC ξ η (n - k)) := by
      have h4 : (2 : ℝ) ^ ((chi K ξ + 1 / 100) * k) * (2 : ℝ) ^ (-(chi K ξ + 1 / 100) * k) = 1 := by
        rw [← Real.rpow_add two_pos, neg_mul, add_neg_cancel, Real.rpow_zero]
      calc _ = (c⁻¹ * c) * ((2 : ℝ) ^ ((chi K ξ + 1 / 100) * k) * (2 : ℝ) ^ (-(chi K ξ + 1 / 100) * k)) * S.envC ξ η (n - k) := by
            rw [h4, inv_mul_cancel₀ hc.ne', one_mul, one_mul]
        _ = _ := by ring
    rw [h3]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (two_rpow_pos _).le) h2
      (mul_pos (mul_pos hc (two_rpow_pos _)) (S.envC_pos hξ η _)).le (by positivity)

/-- (c) for `𝒞`. -/
theorem envC_add_le (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (η : ℝ) (S : Setup K P) (m n : ℕ) :
    S.envC ξ η (n + m) ≤ (2 : ℝ) ^ (ξ ^ 2 * m / 2) * S.envC ξ η n := by
  obtain ⟨j, hj, he⟩ := exists_envC_eq S ξ η n
  have h1 := (normalizer_upper_ratio hd hξ S).2 j m
  rw [NNReal.coe_natCast, ← Nat.cast_add] at h1
  refine (envC_le S ξ η (Nat.add_le_add_right hj m)).trans ?_
  rw [he, ← mul_assoc, show ((n + m : ℕ) : ℝ) - (j + m : ℕ) = n - j by push_cast; ring]
  exact mul_le_mul_of_nonneg_right h1 (two_rpow_pos _).le

/-- (c) for `B`. -/
theorem envB_add_le (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (η : ℝ) (S : Setup K P) (m n : ℕ) :
    S.envB ξ η (n + m) ≤ (2 : ℝ) ^ (ξ ^ 2 * m / 2) * S.envB ξ η n := by
  have hC := S.envC_pos hξ η (n + m)
  have hCn := S.envC_pos hξ η n
  have hR := S.one_le_envR ξ η n
  have h0 := envC_add_le hd hξ η S m n
  have key : S.envR ξ η n * S.envC ξ η (n + m) ≤ (2 : ℝ) ^ (ξ ^ 2 * m / 2) * S.envB ξ η n := by
    refine (mul_le_mul_of_nonneg_left h0 (zero_le_one.trans hR)).trans_eq ?_
    rw [Setup.envB]; ring
  have hx : S.envR ξ η (n + m) ≤ (2 : ℝ) ^ (ξ ^ 2 * m / 2) * S.envB ξ η n / S.envC ξ η (n + m) := by
    refine envR_le S ξ η ?_ fun i hi => ?_
    · rw [le_div_iff₀ hC, one_mul]
      exact (le_mul_of_one_le_left hC.le hR).trans key
    · rcases le_or_gt i n with hin | hin
      · rw [le_div_iff₀ hC]
        exact (mul_le_mul_of_nonneg_right (div_le_envR S ξ η hin) hC.le).trans key
      · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hin.le
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_add_le_add_left hi)
        have hCi := S.envC_pos hξ η (n + l)
        have h1 := envC_add_le hd hξ η S r (n + l)
        rw [add_assoc] at h1
        obtain ⟨hfin, h2⟩ := (inserted_distance_comparison.{_, 0, 0, 0} hd K hξ hq).1 S n l
        have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne) h2
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (two_rpow_pos _).le, NNReal.coe_natCast, ← Nat.cast_add] at h3
        have h4 := h3.trans (mul_le_mul_of_nonneg_left (toReal_A_le_envB S hξ η n) (two_rpow_pos _).le)
        have hB : 0 ≤ S.envB ξ η n := (S.A ξ n).toReal_nonneg.trans (toReal_A_le_envB S hξ η n)
        rw [div_le_div_iff₀ hCi hC]
        refine (mul_le_mul h4 h1 hC.le (mul_nonneg (two_rpow_pos _).le hB)).trans_eq ?_
        rw [show ξ ^ 2 * ((l + r : ℕ) : ℝ) / 2 = ξ ^ 2 * l / 2 + ξ ^ 2 * r / 2 by push_cast; ring, Real.rpow_add two_pos]
        ring
  exact (le_div_iff₀ hC).1 hx

/-- **Lemma 7.2** (`lem:envelope`). -/
theorem envelope_properties (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ η ∈ Ioc (0 : ℝ) (1 / 200), ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P),
      ((∀ n : ℕ, S.envC ξ η n ≤ S.a ξ n) ∧
        (∀ n k : ℕ, k ≤ n → (2 : ℝ) ^ ((chi K ξ - η) * k) * S.envC ξ η n ≤ S.envC ξ η (n - k)) ∧
        Tendsto (fun n : ℕ => Real.logb 2 (S.envC ξ η n) / n) atTop (𝓝 (-chi K ξ))) ∧
      (IsUpperProfile S ξ (range ((↑) : ℕ → ℝ≥0)) K₀ (S.envProfile ξ η) ∧
        ∀ n : ℕ, S.rho ξ (S.envProfile ξ η) n ≤ S.envR ξ η n) ∧
      (∀ m n : ℕ, S.envC ξ η (n + m) ≤ (2 : ℝ) ^ (ξ ^ 2 * m / 2) * S.envC ξ η n ∧
        S.envB ξ η (n + m) ≤ (2 : ℝ) ^ (ξ ^ 2 * m / 2) * S.envB ξ η n) ∧
      ∀ n j : ℕ, j ≤ n → S.a ξ j * (2 : ℝ) ^ (-(chi K ξ - η) * ((n : ℝ) - j)) = S.envC ξ η n →
        S.envC ξ η j = S.a ξ j := by
  obtain ⟨c, hc, h⟩ := (normalizer_lower_ratio.{_, 0, 0} hd K hξ).1 (1 / 100) (by norm_num)
  refine ⟨max 1 c⁻¹, lt_max_of_lt_left one_pos, fun η hη {Ω} _ {P} S => ?_⟩
  have hR0 : ∀ n, 0 < S.envR ξ η n := fun n => one_pos.trans_le (S.one_le_envR ξ η n)
  refine ⟨⟨envC_le_a S ξ η, fun n k hk => envC_sub_ge S ξ η hk, tendsto_logb_envC hd hξ hη.1 S⟩, ⟨⟨Or.inl rfl, ?_, ?_, ?_⟩, fun n => ?_⟩,
    fun m n => ⟨envC_add_le hd hξ η S m n, envB_add_le hd hξ hq η S m n⟩, fun n j hj he => ?_⟩
  · rintro _ ⟨n, rfl⟩
    rw [envProfile_nat]
    exact mul_pos (hR0 n) (S.envC_pos hξ η n)
  · rintro _ ⟨n, rfl⟩
    rw [envProfile_nat]
    exact ENNReal.le_ofReal_iff_toReal_le ((inserted_distance_comparison.{_, 0, 0, 0} hd K hξ hq).1 S n 0).1.ne
      (mul_pos (hR0 n) (S.envC_pos hξ η n)).le |>.2 (toReal_A_le_envB S hξ η n)
  · rintro _ ⟨n, rfl⟩ k hk
    have hk' : k ≤ n := by exact_mod_cast hk
    rw [← Nat.cast_tsub, envProfile_nat, envProfile_nat, Setup.envB, Setup.envB]
    refine (mul_le_mul (envR_mono S ξ η (Nat.sub_le n k)) (envC_sub_le hξ hη.1 S hc (h S) hk') (S.envC_pos hξ η _).le (hR0 n).le).trans_eq ?_
    ring
  · refine max_le (S.one_le_envR ξ η n) (Finset.sup'_le _ _ fun k _ => ?_)
    rw [← Nat.cast_tsub, envProfile_nat, div_le_iff₀ (S.a_pos hξ _), Setup.envB]
    exact mul_le_mul (envR_mono S ξ η (Nat.sub_le n k)) (envC_le_a S ξ η _) (S.envC_pos hξ η _).le (hR0 n).le
  · refine le_antisymm (envC_le_a S ξ η j) (le_envC S ξ η fun i hi => ?_)
    have h1 := envC_le S ξ η (hi.trans hj)
    rw [← he, show -(chi K ξ - η) * ((n : ℝ) - i) = -(chi K ξ - η) * ((j : ℝ) - i) + -(chi K ξ - η) * ((n : ℝ) - j) by ring,
      Real.rpow_add two_pos, ← mul_assoc] at h1
    exact le_of_mul_le_mul_right h1 (two_rpow_pos _)

end NonposCharge.Proofs
