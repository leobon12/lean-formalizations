import ChargeContinuity.D2Num
import ChargeContinuity.B2Hold

/-!
# `StD2`, part 3a: the numbers of Lemma 4.1(c)

`X = aεk`, `Y = -k log 2·χ(t) + t h_k(y)`, slack `κε`, `K = k`, `M`, `I` depths below `k`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open ChargeContinuity.Skel
open scoped ENNReal

namespace ChargeContinuity.D2

/-- the cost of one link at the depth `K + M` -/
theorem num_link {t b a χt Λ R κ ε K M hy hz Hz ℓ : ℝ} (ht : 0 ≤ t) (htb : t ≤ b) (hΛ : |χt| ≤ Λ) (hR : 0 < R) (hκ : 0 ≤ κ) (hε : 0 ≤ ε) (hκ2 : κ * (2 + 3 * b) ≤ a / 8) (hK : 0 ≤ K) (hM : 0 ≤ M) (hMK : M ≤ K)
    (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (h1 : Hz ≤ hz + κ * ε * (K + M)) (h2 : hz ≤ hy + κ * ε * K) :
    R * Real.exp (κ * ε * (K + M)) * (Real.exp (-((K + M) * ℓ) * χt) * Real.exp (t * Hz)) ≤ Real.exp (-(K * ℓ) * χt + t * hy + a * ε * K / 8 + Real.log R + Λ * M) := by
  have e : R * Real.exp (κ * ε * (K + M)) * (Real.exp (-((K + M) * ℓ) * χt) * Real.exp (t * Hz)) = Real.exp (Real.log R + κ * ε * (K + M) + (-((K + M) * ℓ) * χt + t * Hz)) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hR]
  rw [e, Real.exp_le_exp]
  have hs : 0 ≤ κ * ε := mul_nonneg hκ hε
  have hsK : 0 ≤ κ * ε * K := mul_nonneg hs hK
  have hχ : -(M * ℓ) * χt ≤ Λ * M := by
    have h3 := neg_le_of_abs_le hΛ
    have h0 : 0 ≤ Λ := (abs_nonneg _).trans hΛ
    calc -(M * ℓ) * χt = M * ℓ * -χt := by ring
      _ ≤ M * ℓ * Λ := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hM hℓ0)
      _ ≤ M * 1 * Λ := by gcongr
      _ = _ := by ring
  have h4 : κ * ε * (K + M) ≤ 2 * (κ * ε * K) := by
    have := mul_le_mul_of_nonneg_left hMK hs; linarith
  have h5 : t * Hz ≤ t * (hy + 3 * (κ * ε * K)) := mul_le_mul_of_nonneg_left (by linarith) ht
  have h6 : t * (κ * ε * K) ≤ b * (κ * ε * K) := mul_le_mul_of_nonneg_right htb hsK
  have h7 : κ * (2 + 3 * b) * (ε * K) ≤ a / 8 * (ε * K) := mul_le_mul_of_nonneg_right hκ2 (mul_nonneg hε hK)
  linarith

/-- the cost of the exit at the depth `K + I` from a point which violates (4.3) -/
theorem num_exit {t a b χt q δs θ κ ε K I hy hv Hv ℓ : ℝ} (ht : 0 < t) (hat : a ≤ t) (htb : t ≤ b) (hq : t * q = χt) (hθ : 0 < θ) (hκ : 0 ≤ κ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hκ1 : κ * (2 + 3 * b) ≤ 1 / 16) (hκ2 : κ * (2 + 3 * b) ≤ a / 8)
    (hδ : 0 ≤ δs) (hδb : b * δs ≤ 1 / 8) (hK : 0 ≤ K) (hI : 0 ≤ I) (hℓ : 1 / 2 ≤ ℓ) (hθ' : -Real.log θ ≤ a * ε * K / 8) (h1 : hv ≤ Hv + κ * ε * (K + I)) (h2 : hy + ε * K + (q - 2 * δs) * (I * ℓ) ≤ hv) :
    Real.exp (-(K * ℓ) * χt + t * hy + 3 / 4 * (a * ε * K) - 3 / 8 * (I * ℓ)) ≤ θ * Real.exp (-(κ * ε * (K + I))) * (Real.exp (-((K + I) * ℓ) * χt) * Real.exp (t * Hv)) := by
  have e : θ * Real.exp (-(κ * ε * (K + I))) * (Real.exp (-((K + I) * ℓ) * χt) * Real.exp (t * Hv)) = Real.exp (Real.log θ + -(κ * ε * (K + I)) + (-((K + I) * ℓ) * χt + t * Hv)) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hθ]
  rw [e, Real.exp_le_exp]
  have hεK : 0 ≤ ε * K := mul_nonneg hε hK
  have hεI : 0 ≤ ε * I := mul_nonneg hε hI
  have hIℓ : 0 ≤ I * ℓ := mul_nonneg hI (by linarith)
  have hb : 0 ≤ b := by linarith
  have h3 : t * (hy + ε * K + (q - 2 * δs) * (I * ℓ) - κ * ε * (K + I)) ≤ t * Hv := mul_le_mul_of_nonneg_left (by linarith) ht.le
  have h4 : a * (ε * K) ≤ t * (ε * K) := mul_le_mul_of_nonneg_right hat hεK
  have h5 : t * δs * (I * ℓ) ≤ 1 / 8 * (I * ℓ) := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right htb hδ).trans hδb) hIℓ
  have h6 : (1 + t) * κ ≤ κ * (2 + 3 * b) := by
    have h7 := mul_nonneg hκ hb
    have h8 := mul_le_mul_of_nonneg_left htb hκ
    linarith
  have h7 : (1 + t) * κ * (ε * K) ≤ a / 8 * (ε * K) := mul_le_mul_of_nonneg_right (h6.trans hκ2) hεK
  have h8 : (1 + t) * κ * (ε * I) ≤ 1 / 16 * (ε * I) := mul_le_mul_of_nonneg_right (h6.trans hκ1) hεI
  have h9 : ε * I ≤ I := mul_le_of_le_one_left hI hε1
  have h10 : I * (1 / 2) ≤ I * ℓ := mul_le_mul_of_nonneg_left hℓ hI
  have h11 : t * ((q - 2 * δs) * (I * ℓ)) = χt * (I * ℓ) - 2 * (t * δs * (I * ℓ)) := by rw [← hq]; ring
  linarith

/-- the first depths: (4.3) holds by the oscillation alone -/
theorem num_first {t a χt Λ δs κ ε K I hy hv ℓ : ℝ} (ha : 0 < a) (hat : a ≤ t) (hΛ : |χt| ≤ Λ) (hδ1 : δs ≤ 1) (hκ : κ ≤ 1 / 16) (hεK : 0 ≤ ε * K) (hI : 0 ≤ I) (hI3 : I ≤ 3) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (n : 3 * (Λ / a + 2) ≤ ε * K / 2) (h : hv ≤ hy + κ * ε * K) : hv ≤ hy + ε * K + (χt / t - 2 * δs) * (I * ℓ) := by
  have hΛ0 : 0 ≤ Λ := (abs_nonneg _).trans hΛ
  have h2 : -(Λ / a) ≤ χt / t := by
    rw [neg_le, ← neg_div]
    calc -χt / t ≤ Λ / t := div_le_div_of_nonneg_right (by linarith [neg_le_of_abs_le hΛ]) (ha.trans_le hat).le
      _ ≤ _ := div_le_div_of_nonneg_left hΛ0 ha hat
  have h4 : I * ℓ ≤ 3 := by nlinarith
  have h5 : 0 ≤ I * ℓ := mul_nonneg hI hℓ0
  have h6 : 0 ≤ Λ / a := div_nonneg hΛ0 ha.le
  have h7 : -(Λ / a + 2) * (I * ℓ) ≤ (χt / t - 2 * δs) * (I * ℓ) := mul_le_mul_of_nonneg_right (by linarith) h5
  have h8 : (Λ / a + 2) * (I * ℓ) ≤ (Λ / a + 2) * 3 := mul_le_mul_of_nonneg_left h4 (by linarith)
  have h9 : κ * (ε * K) ≤ 1 / 16 * (ε * K) := mul_le_mul_of_nonneg_right hκ hεK
  linarith

/-- the sum over the levels `l`: `Σ_l 2^{-(k+4+l)} L / c_l ≤ 2^{-k}/4` -/
theorem sum_le {k : ℕ} {Y X L : ℝ} (hX : 6 ≤ X) (hL : L ≤ Real.exp (Y + X / 4)) :
    ∑' l : ℕ, ENNReal.ofReal (msh (k + 4 + l) / Real.exp (Y + 3 / 4 * X - 3 / 8 * ((4 + l : ℕ) * Real.log 2))) * ENNReal.ofReal L ≤ ENNReal.ofReal (msh k / 4) := by
  have hr := msh_pos k
  have hl2 := Real.log_two_gt_d9
  have h34 : Real.exp (-(5 / 8 * Real.log 2)) ≤ 3 / 4 := by
    have h1 : Real.exp (-(5 / 8 * Real.log 2)) ≤ Real.exp (-(1 / 2) * Real.log 2) := Real.exp_le_exp.2 (by linarith)
    refine h1.trans ?_
    have h2 : Real.exp (-(1 / 2) * Real.log 2) ^ 2 = 1 / 2 := by
      rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (-(1 / 2) * Real.log 2) = -Real.log 2 by push_cast; ring, Real.exp_neg, Real.exp_log two_pos]; norm_num
    exact le_of_sq_le_sq (by rw [h2]; norm_num) (by norm_num)
  have h3 : Real.exp (-3) ≤ 1 / 16 := by
    rw [Real.exp_neg, inv_eq_one_div]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have := Real.exp_one_gt_d9
    calc (16 : ℝ) ≤ 2.7 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := by gcongr; linarith
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hterm : ∀ l : ℕ, ENNReal.ofReal (msh (k + 4 + l) / Real.exp (Y + 3 / 4 * X - 3 / 8 * ((4 + l : ℕ) * Real.log 2))) * ENNReal.ofReal L ≤ ENNReal.ofReal (msh k / 16 * (3 / 4) ^ l) := fun l => by
    rw [← ENNReal.ofReal_mul (div_nonneg (msh_pos _).le (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : msh (k + 4 + l) = msh k * Real.exp (-((4 + l : ℕ) * Real.log 2)) := by rw [← B2.msh_eq_exp, msh, msh, msh, ← pow_add, add_assoc]
    calc _ ≤ msh (k + 4 + l) / Real.exp (Y + 3 / 4 * X - 3 / 8 * ((4 + l : ℕ) * Real.log 2)) * Real.exp (Y + X / 4) := mul_le_mul_of_nonneg_left hL (div_nonneg (msh_pos _).le (Real.exp_pos _).le)
      _ = msh k * Real.exp (-(X / 2) - 5 / 8 * ((4 + l : ℕ) * Real.log 2)) := by
        rw [e1, div_eq_mul_inv, ← Real.exp_neg, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ ≤ msh k * (Real.exp (-3) * Real.exp (-(5 / 8 * Real.log 2)) ^ l) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hr.le
        push_cast; nlinarith
      _ ≤ msh k * (1 / 16 * (3 / 4) ^ l) := by gcongr
      _ = _ := by ring
  refine (ENNReal.tsum_le_tsum hterm).trans_eq ?_
  have hs : HasSum (fun l : ℕ => msh k / 16 * (3 / 4 : ℝ) ^ l) (msh k / 16 * (1 - 3 / 4)⁻¹) := (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun l => by positivity) hs.summable, hs.tsum_eq]; congr 1; ring

end ChargeContinuity.D2
