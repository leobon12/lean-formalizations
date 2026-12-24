import AlmostSureLFPP.SkelB3

/-!
# Step B6, numbers

* `exists_theta`: `θ = 2^{-E}`, `E = 1000(A₀+A+1)`: for every `X` and large `m`, `X·2^{Am} ≤ 2^{-A₀(m+1)} θ^{-⌊m/1000⌋}`.
* `kap_le`: the bounds of B5 (u) for the units give `κ_v(j)^{±1} ≤ A₁ 2^{(A₁+|ψq|)m}` for `j ≤ m`.
* `gap_small`: the gap at the level `j` is at most `2^{-m}/20`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology PositiveQMetric NonposCharge AlmostSureLFPP.Skel

namespace AlmostSureLFPP.Cmp

theorem exists_theta {A₀ A : ℝ} (hA₀ : 0 < A₀) (hA : 0 ≤ A) : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ X : ℝ, ∃ m₀ : ℕ, ∀ m ≥ m₀, X * (2 : ℝ) ^ (A * m) ≤ (2 : ℝ) ^ (-(A₀ * ((m + 1 : ℕ) : ℝ))) * θ⁻¹ ^ (m / 1000) := by
  set E : ℝ := 1000 * (A₀ + A + 1) with hE
  have hE0 : 0 < E := by positivity
  refine ⟨(2 : ℝ) ^ (-E), Real.rpow_pos_of_pos two_pos _, Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith), fun X => ?_⟩
  have ht : Tendsto (fun m : ℕ => (2 : ℝ) ^ ((m : ℝ) + -(A₀ + E))) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one 2 one_lt_two).comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (ht.eventually_ge_atTop X)
  refine ⟨m₀, fun m hm => ?_⟩
  have h1 : (m : ℝ) ≤ 1000 * ((m / 1000 : ℕ) : ℝ) + 1000 := by exact_mod_cast (show m ≤ 1000 * (m / 1000) + 1000 by omega)
  have h2 : ((2 : ℝ) ^ (-E))⁻¹ ^ (m / 1000) = (2 : ℝ) ^ (E * ((m / 1000 : ℕ) : ℝ)) := by
    rw [Real.rpow_neg two_pos.le, inv_inv, Real.rpow_mul two_pos.le E, Real.rpow_natCast]
  rw [h2, ← Real.rpow_add two_pos]
  refine (mul_le_mul_of_nonneg_right (hm₀ m hm) (Real.rpow_nonneg two_pos.le _)).trans ?_
  rw [← Real.rpow_add two_pos]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  push_cast
  have h3 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ A₀ + A + 1 by linarith)
  rw [hE]
  nlinarith

theorem kap_eq {ψ q v : ℝ} {a : Scale → ℝ} (j : ℕ) : kap ψ q a v j = sT a v j * (2 : ℝ) ^ (ψ * q * j) := by
  have h1 : (rad j : ℝ) = (2 : ℝ) ^ (-(j : ℝ)) := rfl
  have h2 : (rad j : ℝ) ^ (1 - ψ * q) = rad j * (2 : ℝ) ^ (ψ * q * j) := by
    rw [h1, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]; congr 1; ring
  rw [kap, sT, h2]; ring

theorem kap_le {ψ q v A₁ : ℝ} {a : Scale → ℝ} (hA : 1 ≤ A₁) {j m : ℕ} (hj : j ≤ m) (h : A₁⁻¹ * (2 : ℝ) ^ (-(A₁ * j)) ≤ sT a v j ∧ sT a v j ≤ A₁ * (2 : ℝ) ^ (A₁ * j)) :
    kap ψ q a v j ≤ A₁ * (2 : ℝ) ^ ((A₁ + |ψ * q|) * m) ∧ (kap ψ q a v j)⁻¹ ≤ A₁ * (2 : ℝ) ^ ((A₁ + |ψ * q|) * m) := by
  have hj' : (j : ℝ) ≤ m := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
  have hA0 : 0 < A₁ := by linarith
  have p : ∀ x : ℝ, 0 < (2 : ℝ) ^ x := fun x => Real.rpow_pos_of_pos two_pos _
  have hs : 0 < sT a v j := lt_of_lt_of_le (mul_pos (inv_pos.2 hA0) (p _)) h.1
  have e1 : ∀ s : ℝ, |s| = |ψ * q| → A₁ * (2 : ℝ) ^ (A₁ * j) * (2 : ℝ) ^ (s * j) ≤ A₁ * (2 : ℝ) ^ ((A₁ + |ψ * q|) * m) := fun s hs => by
    rw [mul_assoc, ← Real.rpow_add two_pos]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) hA0.le
    rw [← add_mul]
    have := le_abs_self s
    have := abs_nonneg s
    exact (mul_le_mul_of_nonneg_right (by linarith) hj0).trans (mul_le_mul_of_nonneg_left hj' (by linarith))
  rw [kap_eq]
  constructor
  · exact (mul_le_mul_of_nonneg_right h.2 (p _).le).trans (e1 _ rfl)
  · rw [mul_inv, ← Real.rpow_neg two_pos.le, ← neg_mul]
    refine (mul_le_mul_of_nonneg_right ?_ (p _).le).trans (e1 _ (abs_neg _))
    refine (inv_anti₀ (mul_pos (inv_pos.2 hA0) (p _)) h.1).trans_eq ?_
    rw [mul_inv, inv_inv, Real.rpow_neg two_pos.le, inv_inv]

theorem gap_small {v : ℝ} {m : ℕ} (hm : 5 ≤ m) (hv : 8 * (m : ℝ) ≤ v) : (2 : ℝ) ^ (-(v / 4)) ≤ rad m / 20 := by
  have h1 : (rad m : ℝ) = (2 : ℝ) ^ (-(m : ℝ)) := rfl
  have h2 : (5 : ℝ) ≤ m := by exact_mod_cast hm
  have h3 : (20 : ℝ) ≤ (2 : ℝ) ^ (5 : ℝ) := by norm_num
  rw [h1, le_div_iff₀ (by norm_num)]
  calc (2 : ℝ) ^ (-(v / 4)) * 20 ≤ (2 : ℝ) ^ (-(v / 4)) * (2 : ℝ) ^ (5 : ℝ) := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg two_pos.le _)
    _ = (2 : ℝ) ^ (-(v / 4) + 5) := (Real.rpow_add two_pos _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

theorem gap_lvl {v : ℝ} (j : ℕ) : (rad j : ℝ) * gap ((v - j) / 2) ≤ (2 : ℝ) ^ (-(v / 4)) := by
  have h1 : (rad j : ℝ) = (2 : ℝ) ^ (-(j : ℝ)) := rfl
  have h2 : (0 : ℝ) ≤ j := j.cast_nonneg
  rw [h1, gap, ← Real.rpow_add two_pos]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

/-- the sum of the failure probabilities -/
theorem prob_sum {C₁ C₂ X c : ℝ} {m : ℕ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hX : 0 < X) (hc : 0 < c) :
    ENNReal.ofReal (C₁ * X * (2 : ℝ) ^ (-(1 * (m : ℝ)))) + ENNReal.ofReal (C₁ * X * (2 : ℝ) ^ (-(1 * (m : ℝ)))) + ENNReal.ofReal (C₂ * X * (2 : ℝ) ^ (-(c * ((m + 1 : ℕ) : ℝ)))) ≤ ENNReal.ofReal ((2 * C₁ + C₂) * X * (2 : ℝ) ^ (-(min c 1 * m))) := by
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  have h1 : (2 : ℝ) ^ (-(1 * (m : ℝ))) ≤ (2 : ℝ) ^ (-(min c 1 * m)) := Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hm))
  have h2 : (2 : ℝ) ^ (-(c * ((m + 1 : ℕ) : ℝ))) ≤ (2 : ℝ) ^ (-(min c 1 * m)) := Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (by
    push_cast; nlinarith [min_le_left c 1]))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 := mul_le_mul_of_nonneg_left h1 (mul_pos hC₁ hX).le
  have h4 := mul_le_mul_of_nonneg_left h2 (mul_pos hC₂ hX).le
  nlinarith

end AlmostSureLFPP.Cmp
