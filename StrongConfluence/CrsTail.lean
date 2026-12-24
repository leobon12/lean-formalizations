import StrongConfluence.CrsMark
import StrongConfluence.CrsArith
import StrongConfluence.GbdMain

/-!
# The lower bound for crossings, part 4: the tail for the stripped crossing, uniform in the shell

* `level_bound`: at the level `r = 2^{-k}`, outside probability `C e^{Ck}(e^{-cδ2^k} + e^{-cu²/(k+1)})`, `Cross(A(a,a+δ))` in `𝓛_1` is at least `b r^{ξq} e^{-ξu}`.
* **`tail_strip`**: `P[Cross < e^{-v}] ≤ rate c C δ v`, for all `v ≥ 0`, with `c`, `C` which depend on `b₀` only. The level is `2^k ≈ (v+2)²/δ`; with `(log T)²` it is
  enough for one shell, but would give moments `e^{C/δ}`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs Relation
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc
open NonposCharge.Proofs.S05Mta (bigBox mem_bigBox card_bigBox)
open StrongConfluence.Tkt StrongConfluence.Noi StrongConfluence.Lem StrongConfluence.Gbd
open scoped ENNReal

namespace StrongConfluence.Crs
variable {d : ℕ} [NeZero d] (K : NoiseKernel d) {ξ q : ℝ} {ρ : PinDensity (Space d)} {D : Dist (Space d) → LSCMetric (Space d)}

theorem half_pow_le (L : ℝ) : (2⁻¹ : ℝ) ^ ⌊L / 4⌋₊ ≤ 2 * Real.exp (-(Real.log 2 / 4) * L) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn := Nat.lt_floor_add_one (L / 4)
  calc (2⁻¹ : ℝ) ^ ⌊L / 4⌋₊ = Real.exp ((⌊L / 4⌋₊ : ℝ) * (-Real.log 2)) := by
        rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    _ ≤ Real.exp (Real.log 2 + -(Real.log 2 / 4) * L) := Real.exp_le_exp.mpr (by nlinarith)
    _ = _ := by rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

/-- `𝓛_1` from `𝓛_r`: the weight `r^{ξq} e^{ξ(H_r - H_1)}` -/
theorem strip_one_eq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {r : ℝ} (hr : 0 < r) {ω : Ω} (h : Reg (Nrm.nrm ξ ρ D (field S ω)).toExtMetric) :
    weylMet (strip ξ q ρ D S r ω) (fun x => r ^ (ξ * q) * Real.exp (ξ * (H S r ω x - H S 1 ω x))) = strip ξ q ρ D S 1 ω := by
  rw [strip, weylMet_mul h (continuous_wt ξ q S r ω) (wt_pos ξ q S hr ω) (by fun_prop) fun x => mul_pos (Real.rpow_pos_of_pos hr _) (Real.exp_pos _), strip]
  congr 1; funext x
  have h1 : r ^ (ξ * q) * r ^ (-(ξ * q)) = 1 := by rw [← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero]
  rw [wt, wt, Real.one_rpow, one_mul, show -ξ * H S 1 ω x = ξ * (H S r ω x - H S 1 ω x) + -ξ * H S r ω x by ring, Real.exp_add]
  calc _ = (r ^ (ξ * q) * r ^ (-(ξ * q))) * (Real.exp (ξ * (H S r ω x - H S 1 ω x)) * Real.exp (-ξ * H S r ω x)) := by ring
    _ = _ := by rw [h1, one_mul]

theorem level_bound (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsExponentialMetric ξ q ρ D) (b₀ : ℝ) : ∃ b c C : ℝ, 0 < b ∧ 0 < c ∧ 0 < C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k : ℕ) (a δ u : ℝ), 0 < a → 0 < δ → a + δ ≤ b₀ → 0 ≤ u →
      P {ω | shCross (strip ξ q ρ D S 1 ω) 0 1 a (a + δ) < ENNReal.ofReal ((2⁻¹ ^ k) ^ (ξ * q) * Real.exp (-(ξ * u))) * ENNReal.ofReal b} ≤
        ENNReal.ofReal (C * Real.exp (C * k) * (Real.exp (-c * (δ * 2 ^ k)) + Real.exp (-c * u ^ 2 / (k + 1)))) := by
  obtain ⟨b, hb, hcl⟩ := cluster_tail K hd hD
  obtain ⟨N, hN⟩ := exists_nat_ge b₀
  obtain ⟨c₂, C₂, hc₂, hC₂, hinf⟩ := inf_tail K N
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  set c₁ : ℝ := Real.log 2 / 24 with hc₁
  set C₁ : ℝ := (2 * N + 5) ^ d * 2 with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  set C : ℝ := C₁ + d * Real.log 2 + C₂ + Real.exp (c₁ * 8) with hC
  have hdl : 0 ≤ d * Real.log 2 := by positivity
  have he := Real.exp_pos (c₁ * 8)
  have hC0 : 0 < C := by positivity
  refine ⟨b, min c₁ c₂, C, hb, by positivity, hC0, fun {Ω _ P} S k a δ u ha hδ hab hu => ?_⟩
  have := isProb S
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  set r : ℝ := 2⁻¹ ^ k with hr
  have hr0 : 0 < r := by positivity
  have hrk : r * 2 ^ k = 1 := by rw [hr, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
  rcases lt_or_ge (δ * 2 ^ k) 8 with hsm | hbig
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 1 ≤ C * Real.exp (-min c₁ c₂ * (δ * 2 ^ k)) := by
      have h2 : Real.exp (-(c₁ * 8)) ≤ Real.exp (-min c₁ c₂ * (δ * 2 ^ k)) := Real.exp_le_exp.2 (by
        have h3 : min c₁ c₂ * (δ * 2 ^ k) ≤ c₁ * 8 := mul_le_mul (min_le_left _ _) hsm.le (by positivity) (by positivity)
        linarith)
      calc (1 : ℝ) = Real.exp (c₁ * 8) * Real.exp (-(c₁ * 8)) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ ≤ _ := mul_le_mul (by rw [hC]; linarith) h2 (Real.exp_pos _).le hC0.le
    have h4 : (1 : ℝ) ≤ Real.exp (C * k) := Real.one_le_exp (by positivity)
    have h5 := Real.exp_pos (-min c₁ c₂ * u ^ 2 / (k + 1))
    calc (1 : ℝ) ≤ C * Real.exp (-min c₁ c₂ * (δ * 2 ^ k)) := h1
      _ ≤ C * Real.exp (C * k) * Real.exp (-min c₁ c₂ * (δ * 2 ^ k)) := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC0.le h4) (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  set L : ℝ := δ * 2 ^ k / 6 with hL
  have hL0 : 0 < L := by positivity
  have hrδ : 8 * r ≤ δ := by
    have := mul_le_mul_of_nonneg_left hbig hr0.le
    have e : r * (δ * 2 ^ k) = δ := by rw [mul_left_comm, hrk, mul_one]
    linarith
  have hLr : L * r = δ / 6 := by rw [hL, div_mul_eq_mul_div, mul_assoc, mul_comm (2 ^ k), hrk, mul_one]
  let E₁ := {ω | ∃ x ∈ bigBox d N k, ∃ y, x ∈ bad ξ q ρ D S b r ω ∧ ReflTransGen (StepIn (bad ξ q ρ D S b r ω) SAdj) x y ∧ ∃ i, L ≤ |(x i : ℝ) - (y i : ℝ)|}
  let E₂ := {ω | ∃ x ∈ cbox (0 : Space d) N, Hpin S ρ (2⁻¹ ^ k) ω x - Hpin S ρ 1 ω x < -u}
  have p₁ : P E₁ ≤ ENNReal.ofReal (C₁ * Real.exp (d * Real.log 2 * k) * Real.exp (-c₁ * (δ * 2 ^ k))) := by
    refine (hcl S r (bigBox d N k) L hr0 hL0).trans ?_
    have e : (2⁻¹ : ℝ≥0∞) ^ ⌊L / 4⌋₊ = ENNReal.ofReal ((2⁻¹ : ℝ) ^ ⌊L / 4⌋₊) := by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    rw [e, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul (card_bigBox d N k) (half_pow_le L) (by positivity) (by positivity)).trans (le_of_eq ?_))
    have e2 : -(Real.log 2 / 4) * L = -c₁ * (δ * 2 ^ k) := by rw [hL, hc₁]; ring
    rw [e2, hC₁]; ring
  have p₂ := hinf S ρ k u hu
  have hsub : {ω | shCross (strip ξ q ρ D S 1 ω) 0 1 a (a + δ) < ENNReal.ofReal (r ^ (ξ * q) * Real.exp (-(ξ * u))) * ENNReal.ofReal b} ≤ᵐ[P] (E₁ ∪ E₂ : Set Ω) := by
    filter_upwards [strip_reg hD S hr0, nrm_reg hD S] with ω h1 h2
    refine fun hlt : shCross (strip ξ q ρ D S 1 ω) 0 1 a (a + δ) < _ => ?_
    by_contra hn
    have hn1 : ω ∉ E₁ := fun h => hn (Or.inl h)
    have hn2 : ω ∉ E₂ := fun h => hn (Or.inr h)
    refine hlt.not_ge ?_
    rw [← strip_one_eq K S hr0 h2]
    refine le_shCross_of_no_large (N := N) (L := L) h1 (by fun_prop) (fun x => mul_pos (Real.rpow_pos_of_pos hr0 _) (Real.exp_pos _)) hr0 ha hδ (hab.trans hN) (fun x hx => ?_) (by linarith) (by linarith) fun x y hx hxN hxy i => ?_
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg hr0.le _)
      have h3 : -u ≤ Hpin S ρ (2⁻¹ ^ k) ω x - Hpin S ρ 1 ω x := not_lt.1 fun h => hn2 ⟨x, hx, h⟩
      rw [Hpin_apply, Hpin_apply, sub_sub_sub_cancel_right] at h3
      have h4 : ξ * -u ≤ ξ * (H S r ω x - H S 1 ω x) := mul_le_mul_of_nonneg_left h3 hξ.le
      rwa [mul_neg] at h4
    · by_contra hge
      refine hn1 ⟨x, mem_bigBox fun j => ?_, y, hx, hxy, i, not_lt.1 hge⟩
      have h3 : |r * (x j : ℝ)| ≤ N + r := hxN j
      rw [abs_mul, abs_of_pos hr0] at h3
      have h4 := mul_le_mul_of_nonneg_right h3 h2k.le
      have e1 : r * |(x j : ℝ)| * 2 ^ k = |(x j : ℝ)| := by rw [mul_right_comm, hrk, one_mul]
      have e2 : (N + r) * 2 ^ k = N * 2 ^ k + 1 := by rw [add_mul, hrk]
      have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
      rw [e1, e2] at h4; nlinarith
  refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans ((add_le_add p₁ p₂).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), mul_add]
  refine ENNReal.ofReal_le_ofReal (add_le_add ?_ ?_)
  · refine mul_le_mul (mul_le_mul (by rw [hC]; linarith) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by rw [hC]; linarith) hk0)) (Real.exp_pos _).le hC0.le) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
    have := mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) (show 0 ≤ δ * 2 ^ k by positivity)
    linarith
  · rw [sub_eq_add_neg, Real.exp_add, ← mul_assoc]
    refine mul_le_mul (mul_le_mul (by rw [hC]; linarith) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by rw [hC]; linarith) hk0)) (Real.exp_pos _).le hC0.le) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
    have h1 : min c₁ c₂ * u ^ 2 / (k + 1) ≤ c₂ * u ^ 2 / (k + 1) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg u)) (by positivity)
    have e : -min c₁ c₂ * u ^ 2 / ((k : ℝ) + 1) = -(min c₁ c₂ * u ^ 2 / (k + 1)) := by ring
    rw [e]; linarith

/-- the numbers in `tail_strip` -/
theorem numbers {c c₁ C C₁ ξ Λ κ v u X : ℝ} (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) (hξ : 0 < ξ) (hc : 0 < c) (h1 : c ≤ c₁) (h2 : c ≤ c₁ / (16 * ξ ^ 2)) (hC : 6 * C₁ ≤ C) (hΛ : 1 ≤ Λ) (hκ : 0 ≤ κ)
    (hκΛ : κ + 1 ≤ 4 * Λ) (hv : 0 ≤ v) (hX : (v + 2) ^ 2 ≤ X) (hu : u = v / (2 * ξ)) :
    C₁ * Real.exp (C₁ * κ) * (Real.exp (-c₁ * X) + Real.exp (-c₁ * u ^ 2 / (κ + 1))) ≤ C * Real.exp (C * Λ - c * v ^ 2 / Λ) := by
  have hΛ0 : 0 < Λ := by linarith
  have a1 : Real.exp (-c₁ * X) ≤ Real.exp (-(c * v ^ 2 / Λ)) := Real.exp_le_exp.2 (by
    have h3 : c * v ^ 2 / Λ ≤ c * v ^ 2 := div_le_self (by positivity) hΛ
    have h4 : c * v ^ 2 ≤ c₁ * X := mul_le_mul h1 (by nlinarith) (sq_nonneg v) hc₁.le
    linarith)
  have a2 : Real.exp (-c₁ * u ^ 2 / (κ + 1)) ≤ Real.exp (-(c * v ^ 2 / Λ)) := Real.exp_le_exp.2 (by
    have h3 : c₁ * u ^ 2 / (4 * Λ) ≤ c₁ * u ^ 2 / (κ + 1) := div_le_div_of_nonneg_left (by positivity) (by positivity) hκΛ
    have h4 : c₁ * u ^ 2 / (4 * Λ) = c₁ / (16 * ξ ^ 2) * v ^ 2 / Λ := by rw [hu]; field_simp; ring
    have h5 : c * v ^ 2 / Λ ≤ c₁ / (16 * ξ ^ 2) * v ^ 2 / Λ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (sq_nonneg v)) hΛ0.le
    have e : -c₁ * u ^ 2 / (κ + 1) = -(c₁ * u ^ 2 / (κ + 1)) := by ring
    rw [e]; linarith)
  have a3 : Real.exp (C₁ * κ) ≤ Real.exp (C * Λ) := Real.exp_le_exp.2 (by
    have h4 : C₁ * κ ≤ C₁ * (4 * Λ) := mul_le_mul_of_nonneg_left (by linarith) hC₁.le
    have h5 : 4 * C₁ * Λ ≤ C * Λ := mul_le_mul_of_nonneg_right (by linarith) hΛ0.le
    linarith)
  calc _ ≤ C₁ * Real.exp (C * Λ) * (2 * Real.exp (-(c * v ^ 2 / Λ))) := mul_le_mul (mul_le_mul_of_nonneg_left a3 hC₁.le) (by linarith) (by positivity) (by positivity)
    _ = 2 * C₁ * Real.exp (C * Λ - c * v ^ 2 / Λ) := by rw [sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-- **The tail of the stripped crossing, uniform in the shell** -/
theorem tail_strip (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsExponentialMetric ξ q ρ D) (b₀ : ℝ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (a δ v : ℝ), 0 < a → 0 < δ → δ ≤ 1 → a + δ ≤ b₀ → 0 ≤ v →
      P {ω | shCross (strip ξ q ρ D S 1 ω) 0 1 a (a + δ) < ENNReal.ofReal (Real.exp (-v))} ≤ ENNReal.ofReal (rate c C δ v) := by
  obtain ⟨b, c₁, C₁, hb, hc₁, hC₁, h⟩ := level_bound K hd hξ hD b₀
  set B : ℝ := |Real.log b| + 4 * |ξ * q| with hB
  have hB0 : 0 ≤ B := by positivity
  set c : ℝ := min c₁ (c₁ / (16 * ξ ^ 2)) with hc
  have hc0 : 0 < c := by positivity
  set C : ℝ := 6 * C₁ + 4 * c * B ^ 2 + 1 with hC
  have hC0 : 0 < C := by positivity
  refine ⟨c, C, hc0, hC0, fun {Ω _ P} S a δ v ha hδ hδ1 hab hv => ?_⟩
  have := isProb S
  have hΛ1 := one_le_lg hδ hδ1 hv
  set Λ : ℝ := lg δ v with hΛ
  have hΛ0 : 0 < Λ := by linarith
  have hlδ := log_inv_nonneg hδ hδ1
  rcases lt_or_ge v (2 * B * Λ) with hlt | hge
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : c * v ^ 2 / Λ ≤ C * Λ := by
      rw [div_le_iff₀ hΛ0]
      have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hlt.le 2) hc0.le
      have h3 : 4 * c * B ^ 2 * Λ ^ 2 ≤ C * Λ ^ 2 := mul_le_mul_of_nonneg_right (by rw [hC]; linarith) (sq_nonneg Λ)
      nlinarith
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ _ := mul_le_mul (by rw [hC]; nlinarith [mul_nonneg hc0.le (sq_nonneg B)]) (Real.one_le_exp (by linarith)) zero_le_one hC0.le
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl2' : 1 / 2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hl2'' : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hlv := Real.log_nonneg (show (1 : ℝ) ≤ v + 2 by linarith)
  set y : ℝ := (Real.log (1 / δ) + 2 * Real.log (v + 2)) / Real.log 2 with hy
  set k : ℕ := ⌈y⌉₊ with hk
  have hy0 : 0 ≤ y := by positivity
  have hky : y ≤ k := Nat.le_ceil y
  have hky' : (k : ℝ) < y + 1 := Nat.ceil_lt_add_one hy0
  have hyΛ : y ≤ 4 * Λ - 4 := by
    rw [hy, div_le_iff₀ hl2]
    have h1 : Real.log (1 / δ) + 2 * Real.log (v + 2) ≤ 2 * (Λ - 1) := by rw [hΛ, lg]; linarith
    nlinarith
  have hkΛ : (k : ℝ) + 1 ≤ 4 * Λ := by linarith
  have h2k : (v + 2) ^ 2 ≤ δ * 2 ^ k := by
    have h1 : Real.log ((v + 2) ^ 2 / δ) ≤ Real.log ((2 : ℝ) ^ k) := by
      rw [Real.log_pow, div_eq_mul_one_div, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have := (div_le_iff₀ hl2).1 (hy ▸ hky)
      push_cast; linarith
    have h2 := (Real.log_le_log_iff (by positivity) (by positivity)).1 h1
    rw [div_le_iff₀ hδ] at h2; linarith
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  set u : ℝ := v / (2 * ξ) with hu
  have hu0 : 0 ≤ u := by positivity
  have hξu : ξ * u = v / 2 := by rw [hu]; field_simp
  have hthr : Real.exp (-v) ≤ (2⁻¹ ^ k) ^ (ξ * q) * Real.exp (-(ξ * u)) * b := by
    have e1 : ((2 : ℝ)⁻¹ ^ k) ^ (ξ * q) = Real.exp (-(k * Real.log 2) * (ξ * q)) := by
      rw [Real.rpow_def_of_pos (by positivity), Real.log_pow, Real.log_inv]; ring_nf
    rw [e1, hξu, ← Real.exp_log hb, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 := neg_abs_le (Real.log b)
    have h2 : k * Real.log 2 * (ξ * q) ≤ 4 * Λ * |ξ * q| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans (mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) k]) (abs_nonneg _))
    have h3 : |Real.log b| ≤ |Real.log b| * Λ := le_mul_of_one_le_right (abs_nonneg _) hΛ1
    have h4 : B * Λ = |Real.log b| * Λ + 4 * Λ * |ξ * q| := by rw [hB]; ring
    linarith
  refine (measure_mono fun ω hω => ?_).trans ((h S k a δ u ha hδ hab hu0).trans (ENNReal.ofReal_le_ofReal ?_))
  · rw [mem_ofPred_eq] at hω ⊢
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact hω.trans_le (ENNReal.ofReal_le_ofReal hthr)
  · exact numbers hc₁ hC₁ hξ hc0 (min_le_left _ _) (min_le_right _ _) (by rw [hC]; linarith [show 0 ≤ 4 * c * B ^ 2 by positivity]) hΛ1 hk0 hkΛ hv h2k hu

end StrongConfluence.Crs
