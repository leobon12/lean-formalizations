import NonposCharge.Proofs.S07Gap
import NonposCharge.Proofs.S08Coa

/-!
# Lemma 7.9 (`lem:records`): bounded deficit at records
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

namespace S08Rec

/-- The Gaussian factor of `prop:coarse` beats every exponential. -/
theorem exists_gauss_bound {c : ℝ} (hc : 0 < c) (κ : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ m : ℕ, Real.exp (-c * (m : ℝ) ^ 2 / Real.log ((m : ℝ) + 2)) * (2 : ℝ) ^ (κ * m) ≤ D := by
  set L : ℝ := |Real.log 2 * κ| + 1 with hL
  have hL0 : 0 < L := by positivity
  have h1 : Tendsto (fun m : ℕ => (m : ℝ) + 2) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h2 := h1.eventually (Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < c / (3 * L) by positivity))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (h2.and (eventually_ge_atTop 1))
  set f : ℕ → ℝ := fun m => Real.exp (-c * (m : ℝ) ^ 2 / Real.log ((m : ℝ) + 2)) * (2 : ℝ) ^ (κ * m) with hf
  have hf0 : ∀ m, 0 < f m := fun m => by rw [hf]; positivity
  have hS := Finset.sum_nonneg fun j (_ : j ∈ Finset.range n₀) => (hf0 j).le
  refine ⟨1 + ∑ j ∈ Finset.range n₀, f j, by positivity, fun m => ?_⟩
  change f m ≤ _
  rcases lt_or_ge m n₀ with hm | hm
  · have := Finset.single_le_sum (f := f) (fun j _ => (hf0 j).le) (Finset.mem_range.2 hm)
    linarith
  · obtain ⟨h3, h4⟩ := hn₀ m hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast h4
    have hlog : 0 < Real.log ((m : ℝ) + 2) := Real.log_pos (by linarith)
    simp only [id, Real.norm_eq_abs] at h3
    rw [abs_of_pos hlog, abs_of_pos (by linarith : (0 : ℝ) < (m : ℝ) + 2)] at h3
    have h5 : L * Real.log ((m : ℝ) + 2) ≤ c * m := by
      have h6 := mul_le_mul_of_nonneg_left h3 hL0.le
      have e : L * (c / (3 * L) * ((m : ℝ) + 2)) = c * (((m : ℝ) + 2) / 3) := by field_simp
      rw [e] at h6
      exact h6.trans (mul_le_mul_of_nonneg_left (by linarith) hc.le)
    have h7 : L * m ≤ c * (m : ℝ) ^ 2 / Real.log ((m : ℝ) + 2) := by
      rw [le_div_iff₀ hlog]
      nlinarith
    have h8 : f m ≤ 1 := by
      rw [hf]
      simp only
      rw [Real.rpow_def_of_pos two_pos, ← Real.exp_add]
      refine Real.exp_le_one_iff.2 ?_
      have h9 : Real.log 2 * (κ * m) ≤ L * m := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (by rw [hL]; linarith)) (by linarith)
      rw [neg_mul, neg_div]
      linarith
    linarith

variable {d : ℕ} [NeZero d]

/-- `A_{s+m} ≤ C 2^{-(χ-η/2)m} B_s` for all `s, m`; `C` does not depend on the setup. -/
theorem exists_step_bound (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0)
    {η : ℝ} (hη : η ∈ Ioc (0 : ℝ) (1 / 200)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (s m : ℕ),
      (S.A ξ (s + m : ℕ)).toReal ≤ C * (2 : ℝ) ^ (-(chi K ξ - η / 2) * m) * S.envB ξ η s := by
  by_cases hne : ∃ (Ω₀ : Type _) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀), Nonempty (Setup K P₀)
  swap
  · exact ⟨1, le_rfl, fun {Ω _ P} S => absurd ⟨Ω, _, P, ⟨S⟩⟩ hne⟩
  obtain ⟨Ω₀, _, P₀, ⟨S₀⟩⟩ := hne
  obtain ⟨hAadd, -⟩ := inserted_distance_comparison.{_, 0, 0, 0} hd K hξ hq
  obtain ⟨K₀, -, henv⟩ := envelope_properties hd K hξ hq
  have hη4 : 0 < η / 4 := by linarith [hη.1]
  obtain ⟨M, hM0, hM⟩ := S07Gap.exists_linear_bound (no_exponential_gap hd K hξ hq S₀).1 hη4
  obtain ⟨c, C, hc, hC, hco⟩ := coarse_comparison hd K hξ hq K₀ hη4
  obtain ⟨D, hD, hDb⟩ := exists_gauss_bound hc (ξ ^ 2 / 2 + (chi K ξ - η / 2))
  have hA : ∀ m : ℕ, (S₀.A ξ m).toReal ≤ (2 : ℝ) ^ M * (2 : ℝ) ^ (-(chi K ξ - η / 4) * m) := fun m => by
    rcases ENNReal.toReal_nonneg.eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · rw [← Real.rpow_add two_pos, ← Real.logb_le_iff_le_rpow one_lt_two h0]
      have := (abs_le.1 (hM m)).2
      linarith
  refine ⟨1 + (C * (2 : ℝ) ^ M + C + C * D), le_add_of_nonneg_right (by positivity), fun {Ω _ P} S s m => ?_⟩
  have hB := S.envB_pos hξ η s
  set E : ℝ := (2 : ℝ) ^ (-(chi K ξ - η / 2) * m) with hE
  have hE0 : 0 < E := Real.rpow_pos_of_pos two_pos _
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [hE, Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one]
    refine (toReal_A_le_envB S hξ η s).trans (le_mul_of_one_le_left hB.le (le_add_of_nonneg_right (by positivity)))
  have hP := henv η hη S
  have h := hco S _ _ hP.2.1.1 m s hm ⟨s, rfl⟩ ⟨s + m, by push_cast; rfl⟩
  rw [← Nat.cast_add, envProfile_nat, envProfile_nat, Setup.A_eq hd hξ S S₀ m, ← ENNReal.ofReal_toReal (hAadd S₀ m 0).1.ne,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) (S.envB_pos hξ η _).le)] at h
  have h' := ENNReal.toReal_le_of_le_ofReal (add_nonneg (by positivity) (mul_nonneg (by positivity) (S.envB_pos hξ η _).le)) h
  refine h'.trans ?_
  have t1 : C * (2 : ℝ) ^ (η / 4 * m) * S.envB ξ η s * (S₀.A ξ m).toReal ≤ C * (2 : ℝ) ^ M * E * S.envB ξ η s := by
    refine (mul_le_mul_of_nonneg_left (hA m) (by positivity)).trans_eq ?_
    have e : E = (2 : ℝ) ^ (η / 4 * m) * (2 : ℝ) ^ (-(chi K ξ - η / 4) * m) := by
      rw [hE, ← Real.rpow_add two_pos]; congr 1; ring
    rw [e]; ring
  have t2 : C * (2 : ℝ) ^ (-(chi K ξ + 1 / 4) * m) * S.envB ξ η s ≤ C * E * S.envB ξ η s := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) hC.le) hB.le
    exact mul_le_mul_of_nonneg_right (by linarith [hη.1]) m.cast_nonneg
  have t3 : C * Real.exp (-c * (m : ℝ) ^ 2 / Real.log ((m : ℝ) + 2)) * S.envB ξ η (s + m) ≤ C * D * E * S.envB ξ η s := by
    refine (mul_le_mul_of_nonneg_left (hP.2.2.1 m s).2 (by positivity)).trans ?_
    have e : (2 : ℝ) ^ (ξ ^ 2 * m / 2) = (2 : ℝ) ^ ((ξ ^ 2 / 2 + (chi K ξ - η / 2)) * m) * E := by
      rw [hE, ← Real.rpow_add two_pos]; congr 1; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left (hDb m) (by positivity : 0 ≤ C * E * S.envB ξ η s)
    refine le_trans (le_of_eq ?_) (this.trans_eq ?_) <;> ring
  have t0 : 0 < E * S.envB ξ η s := by positivity
  have e : (1 + (C * (2 : ℝ) ^ M + C + C * D)) * E * S.envB ξ η s =
      E * S.envB ξ η s + (C * (2 : ℝ) ^ M * E * S.envB ξ η s + C * E * S.envB ξ η s + C * D * E * S.envB ξ η s) := by ring
  rw [e]
  linarith

/-- If `R` exceeds `R_N` somewhere, there is a record after `N`. -/
theorem exists_record {K : NoiseKernel d} {ξ : ℝ} (hξ : 0 < ξ) {η : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P)
    (hfin : ∀ n : ℕ, S.A ξ n ≠ ∞) (hR : ¬ BddAbove (range (S.envR ξ η))) (N : ℕ) : ∃ n, N < n ∧ S.IsRecord ξ η n := by
  classical
  have hex : ∃ n, S.envR ξ η N < S.envR ξ η n := by
    by_contra! h
    exact hR ⟨_, forall_mem_range.2 h⟩
  have hlt := Nat.find_spec hex
  have hmin : ∀ j, S.envR ξ η N < S.envR ξ η j → Nat.find hex ≤ j := fun j => Nat.find_min' hex
  generalize Nat.find hex = n at hlt hmin
  have h1 := (S.one_le_envR ξ η N).trans_lt hlt
  refine ⟨n, not_le.1 fun h => absurd (envR_mono S ξ η h) (not_le.2 hlt), ?_, h1⟩
  rcases S07Gap.envR_eq S ξ η n with h | ⟨j, hj, h⟩
  · exact absurd h h1.ne'
  · obtain rfl : j = n := le_antisymm hj (hmin j (hlt.trans_le (h.trans_le (div_le_envR S ξ η le_rfl))))
    rw [Setup.envB, h, div_mul_cancel₀ _ (S.envC_pos hξ η j).ne', ENNReal.ofReal_toReal (hfin j)]

end S08Rec

open S08Rec

variable {d : ℕ} [NeZero d]

/-- **Lemma 7.9** (`lem:records`). -/
theorem record_deficit_bounded (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0)
    {η : ℝ} (hη : η ∈ Ioc (0 : ℝ) (1 / 200)) :
    ∃ Λη : ℝ, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P),
      (∀ n : ℕ, S.IsRecord ξ η n → S.a ξ n ≤ Λη * S.envC ξ η n) ∧
      (¬ BddAbove (range (S.envR ξ η)) → {n | S.IsRecord ξ η n}.Infinite ∧
        Tendsto (S.envR ξ η) (atTop ⊓ 𝓟 {n | S.IsRecord ξ η n}) atTop) := by
  obtain ⟨C, hC1, hC⟩ := exists_step_bound hd K hξ hq hη
  obtain ⟨hAadd, -⟩ := inserted_distance_comparison.{_, 0, 0, 0} hd K hξ hq
  obtain ⟨K₀, -, henv⟩ := envelope_properties hd K hξ hq
  have hη0 : 0 < η := hη.1
  have hχ : 1 ≤ chi K ξ := by
    have : ξ * charge K ξ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hξ.le hq
    simp only [chi]; linarith
  set L : ℝ := 2 / η * (ξ ^ 2 / 2 + (chi K ξ - η)) with hL
  have hL0 : 0 ≤ L := mul_nonneg (by positivity) (add_nonneg (by positivity) (by linarith [hη.2]))
  refine ⟨C ^ L, fun {Ω _ P} S => ⟨fun n hn => ?_, fun hR => ⟨?_, ?_⟩⟩⟩
  · obtain ⟨j, hj, he⟩ := exists_envC_eq S ξ η n
    have hCj := (henv η hη S).2.2.2 n j hj he.symm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    have ha := S.a_pos hξ j
    have hRn : 0 < S.envR ξ η (j + k) := one_pos.trans_le (S.one_le_envR ξ η _)
    have hk : ((j + k : ℕ) : ℝ) - j = k := by push_cast; ring
    rw [hk] at he
    have h1 := hC S j k
    rw [hn.1, ENNReal.toReal_ofReal (S.envB_pos hξ η _).le, Setup.envB, Setup.envB, hCj, he] at h1
    have h2 : C * (2 : ℝ) ^ (-(chi K ξ - η / 2) * k) * (S.envR ξ η j * S.a ξ j) ≤
        C * (2 : ℝ) ^ (-(chi K ξ - η / 2) * k) * (S.envR ξ η (j + k) * S.a ξ j) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (envR_mono S ξ η hj) ha.le) (by positivity)
    have h3 : (2 : ℝ) ^ (-(chi K ξ - η) * k) ≤ C * (2 : ℝ) ^ (-(chi K ξ - η / 2) * k) := by
      refine le_of_mul_le_mul_right ?_ (mul_pos hRn ha)
      refine le_trans (le_of_eq ?_) (h1.trans h2)
      ring
    have h4 : (2 : ℝ) ^ (η / 2 * k) ≤ C := by
      have e : (2 : ℝ) ^ (-(chi K ξ - η) * k) = (2 : ℝ) ^ (η / 2 * k) * (2 : ℝ) ^ (-(chi K ξ - η / 2) * k) := by
        rw [← Real.rpow_add two_pos]; congr 1; ring
      rw [e] at h3
      exact le_of_mul_le_mul_right h3 (Real.rpow_pos_of_pos two_pos _)
    have h5 := (normalizer_upper_ratio hd hξ S).2 j k
    rw [NNReal.coe_natCast, ← Nat.cast_add] at h5
    refine h5.trans ?_
    have h6 : (2 : ℝ) ^ ((ξ ^ 2 / 2 + (chi K ξ - η)) * k) ≤ C ^ L := by
      refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow (Real.rpow_pos_of_pos two_pos _).le h4 hL0)
      rw [← Real.rpow_mul zero_le_two]
      congr 1
      rw [hL]; field_simp
    have e : (2 : ℝ) ^ (ξ ^ 2 * k / 2) = (2 : ℝ) ^ ((ξ ^ 2 / 2 + (chi K ξ - η)) * k) * (2 : ℝ) ^ (-(chi K ξ - η) * k) := by
      rw [← Real.rpow_add two_pos]; congr 1; ring
    rw [e, he, mul_assoc, mul_comm (S.a ξ j)]
    exact mul_le_mul_of_nonneg_right h6 (by positivity)
  · refine infinite_of_not_bddAbove fun ⟨N, hN⟩ => ?_
    obtain ⟨n, h1, h2⟩ := exists_record hξ S (fun n => (hAadd S n 0).1.ne) hR N
    exact absurd (hN h2) (not_le.2 h1)
  · exact (tendsto_atTop_atTop_of_monotone' (fun _ _ h => envR_mono S ξ η h) hR).mono_left inf_le_left

end NonposCharge.Proofs
