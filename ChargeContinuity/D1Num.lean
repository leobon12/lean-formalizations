import ChargeContinuity.D1Det
import ChargeContinuity.A1

/-!
# `StD1`, part 2: numbers

* `unit_reg`: the unit at a regular point, `2^{-jχ}e^{t h_j} ≤ e^{tH - tδ log 2·j}`.
* `absorb`: the polynomial factors of a chain are absorbed by a part of the exponent if `k ≥ A₀δ^{-5}`.
* `off_levels`, `off_tail`: the union bounds over all accuracies `1/m` and all levels.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open ChargeContinuity.Skel
open scoped ENNReal

namespace ChargeContinuity.D1
open A1 (InT)

theorem msh_rpow (j : ℕ) (χ : ℝ) : msh j ^ χ = Real.exp (-(j * Real.log 2 * χ)) := by
  rw [msh, inv_pow, Real.rpow_def_of_pos (by positivity), Real.log_inv, Real.log_pow]; congr 1; ring

theorem unit_reg {t χ δ H h : ℝ} {j : ℕ} (ht : 0 < t) (hh : h ≤ (χ / t - δ) * (j * Real.log 2) + H) : msh j ^ χ * Real.exp (t * h) ≤ Real.exp (t * H) * Real.exp (-(t * δ * Real.log 2 * j)) := by
  rw [msh_rpow, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := mul_le_mul_of_nonneg_left hh ht.le
  have h2 : t * ((χ / t - δ) * (j * Real.log 2) + H) = χ * (j * Real.log 2) - t * δ * (j * Real.log 2) + t * H := by field_simp
  rw [h2] at h1; linarith

/-- polynomial factors against a part of the exponent -/
theorem absorb {κ : ℝ} (hκ : 0 < κ) : ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ (δ : ℝ) (k : ℕ), 0 < δ → δ ≤ 1 → A₀ * (1 / δ) ^ 5 ≤ k → 2 * (1 + 1 / (3 * κ * δ)) + (16 * (k + 2) ^ 3 + 1) ≤ Real.exp (κ * δ * k) := by
  refine ⟨max 1 (120 * (435 + 1 / κ) / κ ^ 5), le_max_left _ _, fun δ k hδ hδ1 hk => ?_⟩
  set A₀ := max 1 (120 * (435 + 1 / κ) / κ ^ 5)
  have hA1 : 1 ≤ A₀ := le_max_left _ _
  have hA2 : 120 * (435 + 1 / κ) ≤ A₀ * κ ^ 5 := (div_le_iff₀ (by positivity)).1 (le_max_right _ _)
  have hx : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
  have h5 : 1 / δ ≤ (1 / δ) ^ 5 := le_self_pow₀ hx (by norm_num)
  have hk1 : 1 / δ ≤ k := by
    have : (1 / δ) ^ 5 ≤ A₀ * (1 / δ) ^ 5 := le_mul_of_one_le_left (by positivity) hA1
    linarith
  have hk0 : (1 : ℝ) ≤ k := hx.trans hk1
  have h6 : A₀ ≤ δ ^ 5 * k := by
    have := mul_le_mul_of_nonneg_left hk (pow_pos hδ 5).le
    calc A₀ = δ ^ 5 * (A₀ * (1 / δ) ^ 5) := by field_simp
      _ ≤ _ := this
  have h7 : (κ * δ * k) ^ 5 / 120 ≤ Real.exp (κ * δ * k) := by
    have := Real.pow_div_factorial_le_exp (κ * δ * k) (by positivity) 5
    norm_num [Nat.factorial] at this; exact this
  refine le_trans ?_ h7
  rw [le_div_iff₀ (by norm_num)]
  have h8 : 120 * (435 + 1 / κ) * k ^ 4 ≤ (κ * δ * k) ^ 5 := by
    calc _ ≤ A₀ * κ ^ 5 * k ^ 4 := by gcongr
      _ ≤ δ ^ 5 * k * κ ^ 5 * k ^ 4 := by gcongr
      _ = _ := by ring
  refine le_trans ?_ h8
  have h9 : 1 / (3 * κ * δ) ≤ 1 / κ * k / 3 := by
    calc 1 / (3 * κ * δ) = 1 / κ * (1 / δ) / 3 := by field_simp
      _ ≤ _ := by gcongr
  have h10 : ((k : ℝ) + 2) ^ 3 ≤ 27 * k ^ 3 := by
    calc _ ≤ (3 * (k : ℝ)) ^ 3 := by gcongr; linarith
      _ = _ := by ring
  have h11 : (k : ℝ) ^ 3 ≤ k ^ 4 := pow_le_pow_right₀ hk0 (by norm_num)
  have h12 : (k : ℝ) ≤ k ^ 4 := le_self_pow₀ hk0 (by norm_num)
  have h13 : 1 / κ * k ≤ 1 / κ * k ^ 4 := by gcongr
  have h14 : 0 ≤ 1 / κ * k := by positivity
  have h15 : (1 : ℝ) ≤ k ^ 4 := one_le_pow₀ hk0
  nlinarith

theorem log_le_sqrt {k : ℕ} (hk : 1 ≤ k) : Real.log (k + 2) ≤ 4 * √k := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : (0 : ℝ) < k + 2 := by positivity
  have h2 : Real.log (k + 2) = 2 * Real.log √(k + 2) := by rw [Real.log_sqrt h1.le]; ring
  have h3 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 h1)
  have h4 : √(k + 2 : ℝ) ≤ 2 * √k := by
    rw [show (2 : ℝ) * √k = √(4 * k) by rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  rw [h2]; linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **All accuracies `1/m` and all levels at once.** The threshold is linear in `N`, with the factor `1`, and of the class `𝒯` in `m`. -/
theorem off_levels {c C : ℝ} {Φ : ℝ → ℝ} (hc : 0 < c) (hC : 0 < C) (hΦ : InT Φ) : ∃ (C' : ℝ) (Φ' : ℝ → ℝ), 0 < C' ∧ InT Φ' ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (G : ℕ → ℕ → Ω → Prop), (∀ m k : ℕ, 1 ≤ m → Φ m ≤ k → Off P (C * Real.exp (C * k - c * (1 / (m : ℝ)) ^ 2 * k ^ 2 / Real.log (k + 2))) (G m k)) →
      ∀ N : ℝ, 0 ≤ N → Off P (C' * Real.exp (-N)) fun ω => ∀ m k : ℕ, 1 ≤ m → N + Φ' m ≤ k → G m k ω := by
  set B : ℝ := max 1 ((4 * (C + 3) / c) ^ 2)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hs : Summable fun p : ℕ × ℕ => Real.exp (-1) ^ p.1 * Real.exp (-1) ^ p.2 := by
    have h := summable_geometric_of_lt_one (Real.exp_pos (-1)).le (Real.exp_lt_one_iff.2 (by norm_num : (-1 : ℝ) < 0))
    exact h.mul_of_nonneg h (fun _ => by positivity) fun _ => by positivity
  have hS : 0 ≤ ∑' p : ℕ × ℕ, Real.exp (-1) ^ p.1 * Real.exp (-1) ^ p.2 := tsum_nonneg fun _ => by positivity
  refine ⟨C * (∑' p : ℕ × ℕ, Real.exp (-1) ^ p.1 * Real.exp (-1) ^ p.2 + 1), fun x => Φ x + B * x ^ 4, by positivity, hΦ.add ((InT.id.pow 4).const_mul hB1), fun {Ω _ P} G h N hN => ?_⟩
  have key : ∀ p : ℕ × ℕ, Off P (C * Real.exp (-N) * (Real.exp (-1) ^ p.1 * Real.exp (-1) ^ p.2)) fun ω => 1 ≤ p.1 → N + (Φ p.1 + B * p.1 ^ 4) ≤ p.2 → G p.1 p.2 ω := by
    rintro ⟨m, k⟩
    by_cases hm : 1 ≤ m
    swap; · exact (off_zero.2 (Eventually.of_forall fun ω h => absurd h hm)).le (by positivity)
    by_cases hk : N + (Φ m + B * m ^ 4) ≤ k
    swap; · exact (off_zero.2 (Eventually.of_forall fun ω _ h => absurd h hk)).le (by positivity)
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hΦ0 : 1 ≤ Φ m := hΦ.one_le _ hm1
    have hm4 : (m : ℝ) ≤ m ^ 4 := le_self_pow₀ hm1 (by norm_num)
    have hB4 : (m : ℝ) ^ 4 ≤ B * m ^ 4 := le_mul_of_one_le_left (by positivity) hB1
    have hk1 : (1 : ℝ) ≤ k := by linarith
    refine ((h m k hm (by have : 0 ≤ B * (m : ℝ) ^ 4 := by positivity
                          linarith)).le ?_).mono fun ω h _ _ => h
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, mul_assoc C (Real.exp (-N)), ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le
    have hl : 0 < Real.log ((k : ℝ) + 2) := Real.log_pos (by linarith)
    have h1 := log_le_sqrt (k := k) (by exact_mod_cast hk1)
    have h2 : 4 * (C + 3) / c * m ^ 2 ≤ √k := by
      refine Real.le_sqrt_of_sq_le ?_
      calc _ = (4 * (C + 3) / c) ^ 2 * (m : ℝ) ^ 4 := by ring
        _ ≤ B * m ^ 4 := by gcongr; exact le_max_right _ _
        _ ≤ k := by linarith
    have h3 : (C + 3) * k ≤ c * (1 / (m : ℝ)) ^ 2 * k ^ 2 / Real.log (k + 2) := by
      rw [le_div_iff₀ hl]
      have h4 : 4 * (C + 3) * m ^ 2 ≤ c * √k := by
        have := mul_le_mul_of_nonneg_left h2 hc.le
        calc _ = c * (4 * (C + 3) / c * m ^ 2) := by field_simp
          _ ≤ _ := this
      have h5 : √(k : ℝ) * √k = k := Real.mul_self_sqrt (by linarith)
      have h6 : 4 * (C + 3) * √k ≤ c * (1 / (m : ℝ)) ^ 2 * k := by
        have : 4 * (C + 3) ≤ c * (1 / (m : ℝ)) ^ 2 * √k := by
          calc 4 * (C + 3) = 4 * (C + 3) * m ^ 2 * (1 / (m : ℝ)) ^ 2 := by field_simp
            _ ≤ c * √k * (1 / (m : ℝ)) ^ 2 := by gcongr
            _ = _ := by ring
        calc _ ≤ c * (1 / (m : ℝ)) ^ 2 * √k * √k := by gcongr
          _ = _ := by rw [mul_assoc, h5]
      calc (C + 3) * k * Real.log (k + 2) ≤ (C + 3) * k * (4 * √k) := by gcongr
        _ = 4 * (C + 3) * √k * k := by ring
        _ ≤ c * (1 / (m : ℝ)) ^ 2 * k * k := by gcongr
        _ = _ := by ring
    nlinarith
  refine ((Off.all key (fun p => by positivity) (hs.mul_left _)).le ?_).mono fun ω h m k hm hk => h (m, k) hm hk
  rw [tsum_mul_left]
  calc C * Real.exp (-N) * ∑' p : ℕ × ℕ, Real.exp (-1) ^ p.1 * Real.exp (-1) ^ p.2 = C * (∑' p : ℕ × ℕ, Real.exp (-1) ^ p.1 * Real.exp (-1) ^ p.2) * Real.exp (-N) := by ring
    _ ≤ _ := by gcongr; linarith

/-- **All levels `k ≥ N`** -/
theorem off_tail {c C : ℝ} (hc : 0 < c) (hC : 0 < C) : ∃ C' : ℝ, 0 < C' ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (G : ℕ → Ω → Prop), (∀ k : ℕ, 1 ≤ k → Off P (C * Real.exp (-(c * k))) (G k)) →
    ∀ N : ℝ, 1 ≤ N → Off P (C' * Real.exp (-(c / 2 * N))) fun ω => ∀ k : ℕ, N ≤ k → G k ω := by
  have hq : Real.exp (-(c / 2)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hs := summable_geometric_of_lt_one (Real.exp_pos (-(c / 2))).le hq
  have hS : 0 ≤ ∑' k : ℕ, Real.exp (-(c / 2)) ^ k := tsum_nonneg fun _ => by positivity
  refine ⟨C * (∑' k : ℕ, Real.exp (-(c / 2)) ^ k + 1), by positivity, fun {Ω _ P} G h N hN => ?_⟩
  have key : ∀ k : ℕ, Off P (C * Real.exp (-(c / 2 * N)) * Real.exp (-(c / 2)) ^ k) fun ω => N ≤ k → G k ω := fun k => by
    by_cases hk : N ≤ k
    swap; · exact (off_zero.2 (Eventually.of_forall fun ω h => absurd h hk)).le (by positivity)
    refine ((h k (by exact_mod_cast hN.trans hk)).le ?_).mono fun ω h _ => h
    rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le
    nlinarith
  refine (Off.all key (fun k => by positivity) (hs.mul_left _)).le ?_
  rw [tsum_mul_left]
  calc _ = C * (∑' k : ℕ, Real.exp (-(c / 2)) ^ k) * Real.exp (-(c / 2 * N)) := by ring
    _ ≤ _ := by gcongr; linarith

end ChargeContinuity.D1
