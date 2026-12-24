import ChargeContinuity.SkelRNum
import ChargeContinuity.SkelRDef

/-!
# The inequalities between the numbers of `StR8`

`x = 1/v`, `Y₂ = Φ₂(x)` (so `b_v = lam = 1/Y₂`), `Γ = v b_v 2^{-B₁n}/(2(M+1))`, `ε_v = g_v = 1/Y`, `U = (2 + C₀C₆/(v b_v))k` the bound of `StR6`. `Nums` lists what the assembly uses, `nums_of` proves it from `Num.exists_numbers`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace ChargeContinuity.SkelR
open ChargeContinuity.Skel

/-- `Γ` of (7.8) -/
def Gam (B₁ M v Y₂ : ℝ) (n : ℕ) : ℝ := v * (1 / Y₂) * (2 : ℝ) ^ (-(B₁ * n)) / (2 * (M + 1))
/-- the bound of `StR6` for the number of centres -/
def Ubd (C₀ A₀ v Y₂ : ℝ) (k : ℕ) : ℝ := (2 + C₀ * (2 * A₀ / (1 / Y₂)) / (v * (1 / Y₂))) * k
/-- the threshold of the count -/
def Thr (c₁ : ℝ) (k n : ℕ) : ℝ := (c₁ / (1 + n) ^ 2 / (2 * k)) ^ k / 2
/-- the probability of a large count, for one pair and one bin -/
def Bet (c₁ D₂ ζ C₀ A₀ C v Y₂ : ℝ) (k n : ℕ) : ℝ :=
  (Thr c₁ k n)⁻¹ * ((k + 1) * (Real.exp (ζ * (k * Y₂) ^ 2 / (2 * (1 - ζ))) * (max C 1 * Y₂ * (Ubd C₀ A₀ v Y₂ k * Y₂)) ^ k * (2 : ℝ) ^ (-((D₂ + 1) * n))))

structure Nums (M p C₀ : ℝ) (F : Fix) (d₁ D₂ θ' B₁ c₁ C C₁ c ζ v Y₂ Y : ℝ) (k n m₀ : ℕ) : Prop where
  gam_nonneg : 0 ≤ Gam B₁ M v Y₂ n
  gam_le : Gam B₁ M v Y₂ n ≤ 1
  gam_u : ∀ u : ℝ, (2 : ℝ) ^ (-(B₁ * n)) / 2 ≤ u → Gam B₁ M v Y₂ n * (M + 1) ≤ v * (1 / Y₂) * u
  eps_u : ∀ u : ℝ, (2 : ℝ) ^ (-(B₁ * n)) / 2 ≤ u → 1 / Y ≤ v * (1 / Y₂) * u
  eps_gam : 1 / Y ≤ Gam B₁ M v Y₂ n
  absorb : (1 + C₀) * (2 : ℝ) ^ (-((B₁ + 1) * n)) ≤ (Gam B₁ M v Y₂ n - 1 / Y) * d₁
  m₀_le : ∀ c' : ℕ, F.g₀ * k * (1 / Y₂) ≤ 2 * F.A₀ * c' → m₀ ≤ c'
  le_m₀ : ∀ m' : ℕ, m₀ ≤ m' → D₂ + 1 ≤ θ' / 2 * m'
  c₆ : ∀ u : ℝ, u ≤ (2 : ℝ) ^ (-(θ' * n)) → 2 * F.A₀ / (1 / Y₂) * k * u ≤ M + 1
  U_ge : 1 ≤ Ubd C₀ F.A₀ v Y₂ k
  w_le : c₁ / (1 + n) ^ 2 ≤ 2 * k
  thr_pos : 0 < Thr c₁ k n
  bet_nonneg : 0 ≤ Bet c₁ D₂ ζ C₀ F.A₀ C v Y₂ k n
  total : ∀ m nb : ℝ, 0 ≤ nb → m ≤ C₁ * (2 : ℝ) ^ (D₂ * n) → nb ≤ C * (1 + n) ^ 2 → m * (nb * Bet c₁ D₂ ζ C₀ F.A₀ C v Y₂ k n) ≤ p / 20
  tail : C * Real.exp (-(c * n)) ≤ p / 20

theorem num_gam {W M C₀ d₁ B₁ v Y₂ Y x : ℝ} {n : ℕ} (hM : 1 ≤ M) (hC₀ : 1 ≤ C₀) (hd₁ : 0 < d₁) (hB₁ : 0 ≤ B₁) (hv0 : 0 < v) (hv1 : v ≤ 1) (hx : x = 1 / v) (hY₂1 : 1 ≤ Y₂)
    (hW : 1 ≤ W) (w8 : 1 + C₀ ≤ W) (w10 : M + 1 ≤ W) (w11 : 1 / d₁ ≤ W) (hn5 : 16 * W ^ 3 * x * Y₂ ≤ n) (hYb : 1 / Y ≤ v * (1 / Y₂) * (2 : ℝ) ^ (-(B₁ * n)) / (4 * (M + 1))) :
    0 ≤ Gam B₁ M v Y₂ n ∧ Gam B₁ M v Y₂ n ≤ 1 ∧ (∀ u : ℝ, (2 : ℝ) ^ (-(B₁ * n)) / 2 ≤ u → Gam B₁ M v Y₂ n * (M + 1) ≤ v * (1 / Y₂) * u) ∧
      (∀ u : ℝ, (2 : ℝ) ^ (-(B₁ * n)) / 2 ≤ u → 1 / Y ≤ v * (1 / Y₂) * u) ∧ 1 / Y ≤ Gam B₁ M v Y₂ n ∧ (1 + C₀) * (2 : ℝ) ^ (-((B₁ + 1) * n)) ≤ (Gam B₁ M v Y₂ n - 1 / Y) * d₁ := by
  have hY₂0 : 0 < Y₂ := by linarith
  have hx0 : 0 < x := by rw [hx]; positivity
  have hlam1 : 1 / Y₂ ≤ 1 := (div_le_one hY₂0).2 hY₂1
  have h2 : (2 : ℝ) ^ (-((B₁ + 1) * n)) = (2 : ℝ) ^ (-(B₁ * n)) * (2 : ℝ) ^ (-(n : ℝ)) := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  have hP0 : 0 < (2 : ℝ) ^ (-(B₁ * n)) := by positivity
  have hP1 : (2 : ℝ) ^ (-(B₁ * n)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by rw [neg_nonpos]; positivity)
  have h1 := Num.small (H := (1 + C₀) * (4 * (M + 1)) * (1 / d₁) * x * Y₂) (c := 1) (n := n) one_pos (by
    have : (1 + C₀) * (4 * (M + 1)) * (1 / d₁) * x * Y₂ ≤ W * (4 * W) * W * x * Y₂ := by gcongr
    have h0 : 0 < W ^ 3 * x * Y₂ := by positivity
    rw [div_one]; nlinarith)
  rw [one_mul] at h1
  rw [h2]
  unfold Gam
  generalize (2 : ℝ) ^ (-(B₁ * n)) = P at *
  generalize (2 : ℝ) ^ (-(n : ℝ)) = Q at *
  have hM0 : 0 < M + 1 := by linarith
  have hz0 : 0 < v * (1 / Y₂) * P := by positivity
  have hz1 : v * (1 / Y₂) * P ≤ 1 := by
    calc v * (1 / Y₂) * P ≤ 1 * 1 * 1 := by gcongr
      _ = 1 := by norm_num
  have hul : ∀ u : ℝ, P / 2 ≤ u → v * (1 / Y₂) * P / 2 ≤ v * (1 / Y₂) * u := fun u hu => by
    calc v * (1 / Y₂) * P / 2 = v * (1 / Y₂) * (P / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hu (by positivity)
  have e0 : (1 + C₀) * (P * Q) = v * (1 / Y₂) * P / (4 * (M + 1)) * d₁ * ((1 + C₀) * (4 * (M + 1)) * (1 / d₁) * x * Y₂ * Q) := by rw [hx]; field_simp
  generalize v * (1 / Y₂) * P = z₀ at *
  have hΓ2 : z₀ / (2 * (M + 1)) = z₀ / (4 * (M + 1)) + z₀ / (4 * (M + 1)) := by field_simp; norm_num
  have hz4 : z₀ / (4 * (M + 1)) ≤ z₀ / 2 := div_le_div_of_nonneg_left hz0.le (by norm_num) (by linarith)
  have hz5 : 0 < z₀ / (4 * (M + 1)) := by positivity
  refine ⟨by positivity, (div_le_one (by positivity)).2 (by linarith), fun u hu => ?_, fun u hu => (hYb.trans hz4).trans (hul u hu), by rw [hΓ2]; linarith, ?_⟩
  · refine le_trans (le_of_eq ?_) (hul u hu); field_simp
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (by rw [hΓ2]; linarith : z₀ / (4 * (M + 1)) ≤ z₀ / (2 * (M + 1)) - 1 / Y) hd₁.le)
    rw [e0]
    exact mul_le_of_le_one_right (by positivity) h1

theorem num_m₀ {W D₂ θ' Y₂ M A₀ g₀ : ℝ} {k n : ℕ} (hW : 1 ≤ W) (hθ : 0 < θ') (hA0 : 0 < A₀) (hFg : 0 < g₀) (hY₂1 : 1 ≤ Y₂) (hM : 1 ≤ M) (w4 : D₂ + 1 ≤ W) (w5 : 1 / θ' ≤ W) (w6 : A₀ ≤ W) (w7 : 1 / g₀ ≤ W)
    (hk1 : 4 * W ^ 4 * Y₂ ≤ k) (hn4 : 4 * W ^ 2 * Y₂ * k ≤ n) :
    (∀ c' : ℕ, g₀ * k * (1 / Y₂) ≤ 2 * A₀ * c' → ⌈g₀ * k * (1 / Y₂) / (2 * A₀)⌉₊ ≤ c') ∧ (∀ m' : ℕ, ⌈g₀ * k * (1 / Y₂) / (2 * A₀)⌉₊ ≤ m' → D₂ + 1 ≤ θ' / 2 * m') ∧
      ∀ u : ℝ, u ≤ (2 : ℝ) ^ (-(θ' * n)) → 2 * A₀ / (1 / Y₂) * k * u ≤ M + 1 := by
  have hW0 : 0 < W := by linarith
  have hY₂0 : 0 < Y₂ := by linarith
  have hWθ : 1 ≤ W * θ' := by rwa [div_le_iff₀ hθ] at w5
  have hWg : 1 ≤ W * g₀ := by rwa [div_le_iff₀ hFg] at w7
  refine ⟨fun c' h => Nat.ceil_le.2 (by rw [div_le_iff₀ (by positivity)]; linarith), fun m' h => ?_, fun u hu => ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.ceil_le.1 h) (by positivity))
    have h8 : (D₂ + 1) * (4 * A₀ * Y₂) ≤ θ' * g₀ * k := by
      calc (D₂ + 1) * (4 * A₀ * Y₂) ≤ W * (4 * W * Y₂) := by gcongr
        _ ≤ W * (4 * W * Y₂) * ((W * θ') * (W * g₀)) := le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hWθ hWg)
        _ = θ' * g₀ * (4 * W ^ 4 * Y₂) := by ring
        _ ≤ _ := by gcongr
    calc D₂ + 1 ≤ θ' * g₀ * k / (4 * A₀ * Y₂) := (le_div_iff₀ (by positivity)).2 h8
      _ = _ := by field_simp; norm_num
  · have h7 := Num.small (H := 2 * A₀ * Y₂ * k) (c := θ') (n := n) hθ (by
      calc 2 * (2 * A₀ * Y₂ * k) / θ' = 4 * A₀ * (1 / θ') * Y₂ * k := by ring
        _ ≤ 4 * W * W * Y₂ * k := by gcongr
        _ = 4 * W ^ 2 * Y₂ * k := by ring
        _ ≤ n := hn4)
    calc 2 * A₀ / (1 / Y₂) * k * u = 2 * A₀ * Y₂ * k * u := by field_simp
      _ ≤ 2 * A₀ * Y₂ * k * (2 : ℝ) ^ (-(θ' * n)) := mul_le_mul_of_nonneg_left hu (by positivity)
      _ ≤ M + 1 := by linarith

theorem num_total {W C₀ A₀ D₂ c₁ C C₁ ζ v Y₂ x : ℝ} {k n : ℕ} (hW : 1 ≤ W) (hC₀ : 1 ≤ C₀) (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hA : 1 ≤ A₀) (hv0 : 0 < v) (hv1 : v ≤ 1) (hx : x = 1 / v) (hY₂1 : 1 ≤ Y₂)
    (w1 : C₁ ≤ W) (w2 : max C 1 ≤ W) (w3 : 1 / c₁ ≤ W) (w6 : A₀ ≤ W) (w8 : 1 + C₀ ≤ W) (w13 : 1 / (1 - ζ) ≤ W) (hk : 1 ≤ k) (hk2 : (k : ℝ) ≤ 6 * (W * Y₂ * x) ^ 4) (hn6 : 16 * (W * Y₂ * x) ^ 3 * Real.exp (2592 * (W * Y₂ * x) ^ 12) ≤ n) :
    1 ≤ Ubd C₀ A₀ v Y₂ k ∧ 0 < Thr c₁ k n ∧ 0 ≤ Bet c₁ D₂ ζ C₀ A₀ C v Y₂ k n ∧ ∀ m nb : ℝ, 0 ≤ nb → m ≤ C₁ * (2 : ℝ) ^ (D₂ * n) → nb ≤ C * (1 + n) ^ 2 → m * (nb * Bet c₁ D₂ ζ C₀ A₀ C v Y₂ k n) ≤ 1 / W := by
  have hW0 : 0 < W := by linarith
  have hY₂0 : 0 < Y₂ := by linarith
  have hx1 : 1 ≤ x := by rw [hx]; exact one_le_one_div hv0 hv1
  have hx0 : 0 < x := by linarith
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hA0 : 0 < A₀ := by linarith
  have hC10 : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have h9 : C₀ * (2 * A₀ / (1 / Y₂)) / (v * (1 / Y₂)) = 2 * (C₀ * A₀ * Y₂ ^ 2 * x) := by rw [hx]; field_simp
  have hU0 : 0 < C₀ * A₀ * Y₂ ^ 2 * x := by positivity
  have hU1 : 1 ≤ Ubd C₀ A₀ v Y₂ k := by rw [Ubd, h9]; nlinarith
  have hUp : 0 < Ubd C₀ A₀ v Y₂ k := by linarith
  have hT : 0 < Thr c₁ k n := by rw [Thr]; positivity
  have hζ' : 0 < 1 - ζ := by linarith
  have hβ : 0 ≤ Bet c₁ D₂ ζ C₀ A₀ C v Y₂ k n := by rw [Bet]; positivity
  refine ⟨hU1, hT, hβ, fun m nb hnb0 hm hnb => ?_⟩
  have hWY : W * Y₂ ≤ W * Y₂ * x := le_mul_of_one_le_right (by positivity) hx1
  have hWy : W ≤ W * Y₂ * x := (le_mul_of_one_le_right hW0.le hY₂1).trans hWY
  have h10 : C₀ * A₀ * Y₂ ^ 2 * x ≤ (W * Y₂ * x) ^ 2 := by
    calc C₀ * A₀ * Y₂ ^ 2 * x ≤ W * W * Y₂ ^ 2 * x ^ 2 := by gcongr; exacts [by linarith, le_self_pow₀ hx1 (by norm_num)]
      _ = _ := by ring
  have hWY2 : W * Y₂ ^ 2 ≤ (W * Y₂ * x) ^ 2 := by
    calc W * Y₂ ^ 2 ≤ W ^ 2 * Y₂ ^ 2 := by gcongr; exact le_self_pow₀ hW (by norm_num)
      _ = (W * Y₂) ^ 2 := by ring
      _ ≤ _ := by gcongr
  generalize W * Y₂ * x = y at *
  have hy1 : 1 ≤ y := hW.trans hWy
  have hWc : 1 / W ≤ c₁ := by rw [div_le_iff₀ hW0]; rw [div_le_iff₀ hc₁] at w3; linarith
  have hU4 : Ubd C₀ A₀ v Y₂ k ≤ 4 * y ^ 2 * k := by
    rw [Ubd, h9]
    exact mul_le_mul_of_nonneg_right (by nlinarith [one_le_pow₀ hy1 (n := 2)]) (by positivity)
  have hG : max C 1 * Y₂ * (Ubd C₀ A₀ v Y₂ k * Y₂) ≤ 4 * y ^ 4 * k := by
    calc max C 1 * Y₂ * (Ubd C₀ A₀ v Y₂ k * Y₂) ≤ W * Y₂ * (4 * y ^ 2 * k * Y₂) := by gcongr
      _ = W * Y₂ ^ 2 * (4 * y ^ 2 * k) := by ring
      _ ≤ y ^ 2 * (4 * y ^ 2 * k) := by gcongr
      _ = _ := by ring
  have hE : Real.exp (ζ * (k * Y₂) ^ 2 / (2 * (1 - ζ))) ≤ Real.exp (y ^ 2 * k ^ 2) := by
    refine Real.exp_le_exp.2 ?_
    calc ζ * (k * Y₂) ^ 2 / (2 * (1 - ζ)) = ζ / 2 * (1 / (1 - ζ)) * Y₂ ^ 2 * k ^ 2 := by field_simp
      _ ≤ 1 * W * Y₂ ^ 2 * k ^ 2 := by gcongr; linarith
      _ = W * Y₂ ^ 2 * k ^ 2 := by ring
      _ ≤ _ := by gcongr
  have key := Num.total_le (D₂ := D₂) hW hWy hk hk2 w1 hC10.le w2 hWc (Real.exp_pos _).le hE (by positivity) hG hn6
  have hnb' : nb ≤ max C 1 * (1 + n) ^ 2 := hnb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  refine le_trans ?_ key
  calc m * (nb * Bet c₁ D₂ ζ C₀ A₀ C v Y₂ k n) ≤ C₁ * (2 : ℝ) ^ (D₂ * n) * (max C 1 * (1 + n) ^ 2 * Bet c₁ D₂ ζ C₀ A₀ C v Y₂ k n) :=
        mul_le_mul hm (mul_le_mul_of_nonneg_right hnb' hβ) (by positivity) (by positivity)
    _ = _ := by rw [Bet, Thr]; ring

theorem num_tail {W C c : ℝ} {n : ℕ} (hW : 1 ≤ W) (hc : 0 < c) (w2 : max C 1 ≤ W) (w12 : 1 / c ≤ W) (hn3 : W ^ 3 ≤ n) : C * Real.exp (-(c * n)) ≤ 1 / W := by
  have hW0 : 0 < W := by linarith
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn3
  have h7 : Real.exp (-(c * n)) ≤ 1 / (c * n) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (c * n)])
  calc C * Real.exp (-(c * n)) ≤ W * (1 / (c * n)) := mul_le_mul ((le_max_left _ _).trans w2) h7 (Real.exp_pos _).le hW0.le
    _ = W * (1 / c) * (1 / n) := by field_simp
    _ ≤ W * W * (1 / W ^ 3) := by gcongr
    _ = 1 / W := by field_simp

theorem nums_of {W M p C₀ d₁ D₂ θ' B₁ c₁ C C₁ c ζ v Y₂ Y x : ℝ} {F : Fix} {k n : ℕ} (hW : 1 ≤ W) (hM : 1 ≤ M) (hC₀ : 1 ≤ C₀) (hd₁ : 0 < d₁) (hθ : 0 < θ') (hB₁ : 0 ≤ B₁) (hc₁ : 0 < c₁) (hc₁1 : c₁ ≤ 1) (hC₁ : 0 < C₁)
    (hc : 0 < c) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hFA : 1 ≤ F.A₀) (hFg : 0 < F.g₀) (hv0 : 0 < v) (hv1 : v ≤ 1) (hx : x = 1 / v) (hY₂1 : 1 ≤ Y₂)
    (w1 : C₁ ≤ W) (w2 : max C 1 ≤ W) (w3 : 1 / c₁ ≤ W) (w4 : D₂ + 1 ≤ W) (w5 : 1 / θ' ≤ W) (w6 : F.A₀ ≤ W) (w7 : 1 / F.g₀ ≤ W) (w8 : 1 + C₀ ≤ W) (w9 : 1 / W ≤ p / 20) (w10 : M + 1 ≤ W) (w11 : 1 / d₁ ≤ W) (w12 : 1 / c ≤ W) (w13 : 1 / (1 - ζ) ≤ W)
    (hk : 1 ≤ k) (hk1 : 4 * W ^ 4 * Y₂ ≤ k) (hk2 : (k : ℝ) ≤ 6 * (W * Y₂ * x) ^ 4) (hn3 : W ^ 3 ≤ n) (hn4 : 4 * W ^ 2 * Y₂ * k ≤ n) (hn5 : 16 * W ^ 3 * x * Y₂ ≤ n) (hn6 : 16 * (W * Y₂ * x) ^ 3 * Real.exp (2592 * (W * Y₂ * x) ^ 12) ≤ n)
    (hYb : 1 / Y ≤ v * (1 / Y₂) * (2 : ℝ) ^ (-(B₁ * n)) / (4 * (M + 1))) : Nums M p C₀ F d₁ D₂ θ' B₁ c₁ C C₁ c ζ v Y₂ Y k n ⌈F.g₀ * k * (1 / Y₂) / (2 * F.A₀)⌉₊ := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := num_gam (n := n) hM hC₀ hd₁ hB₁ hv0 hv1 hx hY₂1 hW w8 w10 w11 hn5 hYb
  obtain ⟨b1, b2, b3⟩ := num_m₀ (M := M) hW hθ (by linarith) hFg hY₂1 hM w4 w5 w6 w7 hk1 hn4
  obtain ⟨c1, c2, c3, c4⟩ := num_total (D₂ := D₂) hW hC₀ hc₁ hC₁ hζ0 hζ1 hFA hv0 hv1 hx hY₂1 w1 w2 w3 w6 w8 w13 hk hk2 hn6
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hwle : c₁ / (1 + n) ^ 2 ≤ 1 := (div_le_one (by positivity)).2 (hc₁1.trans (one_le_pow₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])))
  exact ⟨a1, a2, a3, a4, a5, a6, b1, b2, b3, c1, by linarith, c2, c3, fun m nb h0 h1 h2 => (c4 m nb h0 h1 h2).trans w9, (num_tail hW hc w2 w12 hn3).trans w9⟩

end ChargeContinuity.SkelR
