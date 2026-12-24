import ChargeContinuity.D8Det
import ChargeContinuity.P4

/-!
# `StD8`: the optimizer is regular

`main : Skel.StD8 d` from the statements of `StD1` (clause `exit` of `LocEv`), `StD4` (part (a), `K' = 8`) and `StD7` (`CalEv`).

Let `x = γ(s)`, `k ≥ C₀N`, `u = 2^{-k/8}`. The clearance is `≥ e^{-CN}`, so the weight varies by a factor `≤ 2` in `B(x,u)`.
* Both ends at distance `≥ u` from `x`: in `B(x,u)` the path is guarded with `K' = 8` for `(2/w(x))∫w ds`; `StD4`(a) and the exit bound (`DSeam.reg_of_span` at the single level `k`): margin `c₁/(16b)`.
* An end at distance `< u`: by (4.10) an exit along the path costs `≤ e^{CN} 2^{-k/8}`; `DSeam.reg_of_exit` with `c' = 1/8`: margin `1/(16b)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.D8
variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- a larger constant in the local estimates -/
theorem locEv_mono {M : ExtMetric (Space d)} {φ : PinDensity (Space d)} {g : Distr d} {χ : ℝ → ℝ} {t b₁ c₁ ρ L w₀ C C' N : ℝ} {Φ : ℝ → ℝ} (h : LocEv M φ g χ t b₁ c₁ ρ L w₀ C N Φ) (hC : C ≤ C') (hN : 0 ≤ N) :
    LocEv M φ g χ t b₁ c₁ ρ L w₀ C' N Φ where
  low x hx y hy := (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hC hN))) (Real.rpow_nonneg (le_min (norm_nonneg _) zero_le_one) _))).trans (h.low x hx y hy)
  avg k hk x hx := (h.avg k hk x hx).trans (mul_le_mul_of_nonneg_right hC k.cast_nonneg)
  exit ε h0 h1 k hk := h.exit ε h0 h1 k (le_trans (by linarith [mul_le_mul_of_nonneg_right hC hN]) hk)
  join δ H k₀ h0 h1 h2 k hk x hx y hy h3 h4 h5 := (h.join δ H k₀ h0 h1 h2 k (le_trans (by linarith [mul_le_mul_of_nonneg_right hC (add_nonneg hN h2)]) hk) x hx y hy h3 h4 h5).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le))
  reach δ H k₀ h0 h1 h2 k hk x hx h3 := by
    obtain ⟨y, h4, h5⟩ := h.reach δ H k₀ h0 h1 h2 k (le_trans (by linarith [mul_le_mul_of_nonneg_right hC (add_nonneg hN h2)]) hk) x hx h3
    exact ⟨y, h4, h5.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le))⟩
  route δ H k₀ h0 h1 h2 σ h3 h4 h5 h6 := (h.route δ H k₀ h0 h1 h2 σ h3 h4 h5 h6).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_right hC (add_nonneg (add_nonneg hN h2) (abs_nonneg H))])))

/-- the assertion of `StD4`(a) for `K' = 8` in the unit ball -/
def Occ (M : ExtMetric (Space d)) (c₁ T : ℝ) : Prop :=
  ∀ x ∈ Metric.closedBall (0 : Space d) 1, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ (γ : ℝ → Space d) (ℓ : ℝ → ℝ) (s₀ s₁ : ℝ), IsRun M (Metric.ball x r) (Metric.ball x r) 8 γ ℓ s₀ s₁ → r ≤ ‖γ s₀ - x‖ → r ≤ ‖γ s₁ - x‖ →
    ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ ≤ Real.exp (-T) → r₁ ^ (7 / 8 : ℝ) ≤ r₂ → r₂ ≤ r → rspan γ ℓ s₀ s₁ (Metric.closedBall x r₁) ≤ (r₁ / r₂) ^ (c₁ / 8) * rspan γ ℓ s₀ s₁ (Metric.closedBall x r₂)

/-- **One level.** `κ = k log 2`; all conditions are lower bounds for `k`. -/
theorem level {φ : PinDensity (Space d)} {g : Distr d} {M : ExtMetric (Space d)} {χ : ℝ → ℝ} {w : Space d → ℝ} {Pl : Set (Space d)} {t b b₁ c₀ c₁ L w₀ C N E B' Pw p : ℝ} {Φ : ℝ → ℝ} {k : ℕ} (hM : Tkt.Reg M) (hw : IsBdyWeight (Metric.ball 0 1) w p Pl) (hP : 1 ≤ Pw)
    (hL : LocEv M φ g χ t b₁ c₀ 1 L w₀ C N Φ) (h4 : Occ M c₁ (C * N)) (hE : CalEv M w Pw E) (ht : 0 < t) (htb : t ≤ b) (hc : 0 < c₁) (hc' : c₁ ≤ 1) (hE0 : 0 ≤ E)
    (hball : ∀ x : Space d, Real.exp (-E) ≤ Metric.infDist x (Metric.ball (0 : Space d) 1)ᶜ → ∀ r : ℝ, r ≤ Real.exp (-B') → Metric.ball x r ⊆ Metric.ball 0 1 ∧ ∀ y ∈ Metric.ball x r, w x / 2 ≤ w y ∧ w y ≤ 2 * w x)
    (k1 : C * N ≤ k * Real.log 2) (k2 : 8 * B' ≤ k * Real.log 2) (k3 : C * N + Φ (1 / (c₁ * Real.log 2 / (4 * 8))) ≤ k) (k4 : C * N + Φ (1 / (1 / 8 * Real.log 2 / 4)) ≤ k)
    (k5 : 64 * (Real.log 2 * (1 + Pw) + E) ≤ c₁ * (k * Real.log 2)) (k6 : 32 * (Real.log (Pw * 2 ^ Pw) + E) ≤ k * Real.log 2)
    {γ : ℝ → Space d} {u v s : ℝ} (h : IsOpt M w Pw γ u v) (hs : s ∈ Icc u v) : smoothAvg φ g k (γ s) ≤ (chg χ t - c₁ / (16 * b)) * (k * Real.log 2) + 0 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl2' : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
  have hκ0 : 0 ≤ (k : ℝ) * Real.log 2 := by positivity
  have hκ1 : 64 * (Real.log 2 * (1 + Pw) + E) ≤ k * Real.log 2 := k5.trans (mul_le_of_le_one_left hκ0 hc')
  have hκ : 0 < (k : ℝ) * Real.log 2 := by nlinarith
  have hb : 0 < b := ht.trans_le htb
  have em : ∀ a : ℝ, ∀ n : ℕ, msh n ^ a = Real.exp (-(a * (n * Real.log 2))) := fun a n => by
    rw [Real.rpow_def_of_pos (msh_pos n), msh, Real.log_pow, Real.log_inv]; congr 1; ring
  have em1 : ∀ n : ℕ, msh n = Real.exp (-(n * Real.log 2)) := fun n => by simpa using em 1 n
  have hx1 : γ s ∈ Metric.closedBall (0 : Space d) 1 := Metric.ball_subset_closedBall (h.mapsTo hs)
  have hZL : wlen M w γ u v ≤ ENNReal.ofReal (Real.exp E * 2 ^ Pw) := by
    rw [h.attained, ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact mul_le_mul' hE.upper (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (sub_pos.2 h.lt).le (width_le h) (by linarith)))
  set r := msh k ^ (1 / 8 : ℝ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos (msh_pos k) _
  have hr1 : r ≤ 1 := by rw [hr, em]; exact Real.exp_le_one_iff.2 (by linarith)
  have hrB : r ≤ Real.exp (-B') := by rw [hr, em]; exact Real.exp_le_exp.2 (by linarith)
  have hmr : msh k < r := by rw [hr, em, em1]; exact Real.exp_lt_exp.2 (by linarith)
  by_cases hn : r ≤ ‖γ u - γ s‖ ∧ r ≤ ‖γ v - γ s‖
  · obtain ⟨hB1, hB2⟩ := hball (γ s) (le_clr (hE.clear γ u v h s hs)) r hrB
    have hwx : 1 ≤ w (γ s) := hw.one_le _ (h.mapsTo hs)
    have hrun := P4.isRun_ball hM (A6.bdy_cont hw) (A6.bdy_pos hw) (isMin_of_isOpt h) (by linarith) hB1 hB2
    have hM1 : 1 ≤ 2 * (Real.exp E * 2 ^ Pw) := by
      have h1 := Real.one_le_exp hE0
      have h2 : (1 : ℝ) ≤ 2 ^ Pw := Real.one_le_rpow one_le_two (by linarith)
      nlinarith
    have h5 := DSeam.reg_of_span (K' := 8) (k₀ := (k : ℝ)) (M := 2 * (Real.exp E * 2 ^ Pw)) hL ht htb hx1 hc hc' (by norm_num) hr0 hrun hn.2
      (h4 (γ s) hx1 r hr0 hr1 γ _ u v hrun hn.1 hn.2) hM1 (P4.lng_le (by positivity) hwx hZL) (mem_image_of_mem γ hs) (fun k' hk' => by
        have hkk : (k : ℝ) * Real.log 2 ≤ k' * Real.log 2 := mul_le_mul_of_nonneg_right hk' hl2.le
        have e1 : Real.log (2 * (Real.exp E * 2 ^ Pw)) = Real.log 2 * (1 + Pw) + E := by
          rw [Real.log_mul two_ne_zero (by positivity), Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_rpow two_pos]; ring
        have e2 : Real.log (1 / r) = 1 / 8 * (k * Real.log 2) := by rw [one_div, Real.log_inv, hr, em, Real.log_exp, neg_neg]
        refine ⟨?_, ?_, ?_, k3.trans hk', ?_⟩
        · rw [em1]; exact Real.exp_le_exp.2 (by linarith)
        · rw [hr, em, em]; exact Real.exp_le_exp.2 (by linarith)
        · refine lt_of_le_of_lt ?_ hmr
          rw [em1, em1]; exact Real.exp_le_exp.2 (by linarith)
        · rw [e1, e2]
          have h7 := mul_le_mul_of_nonneg_left hkk hc.le
          linarith) k le_rfl
    rwa [show c₁ / (2 * 8 * b) = c₁ / (16 * b) by ring] at h5
  · have hn' : ‖γ s - γ u‖ ≤ r ∨ ‖γ v - γ s‖ ≤ r := by
      rw [not_and_or, not_le, not_le, norm_sub_rev (γ u)] at hn
      exact hn.imp le_of_lt le_of_lt
    have h2m : 2 * msh k ≤ ‖γ v - γ u‖ := by
      refine le_trans ?_ ((hE.width γ u v h).trans coord_sub_le)
      calc 2 * msh k = Real.exp (Real.log 2 - k * Real.log 2) := by rw [Real.exp_sub, Real.exp_log two_pos, em1, Real.exp_neg]; rfl
        _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
    obtain ⟨Q, a, e, q1, q2, q3, q4⟩ := exists_exit hM hw h hP hE.upper (Real.exp_pos _).le (hE.between γ u v h) hs (msh_pos k) hmr.le h2m hn'
    have hε : 1 / 8 * Real.log 2 / 4 ≤ 1 := by linarith
    have h6 := (hL.exit _ (by positivity) hε k k4 (γ s) hx1 Q a e q1 q2 q3).trans q4
    have hPw0 : 0 < Pw := by linarith
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h6
    have e3 : Real.exp E * (Pw * 2 ^ (Pw - 1)) * (2 * r) = Real.exp (Real.log (Pw * 2 ^ Pw) + E - 1 / 8 * (k * Real.log 2)) := by
      rw [Real.exp_sub, Real.exp_add, Real.exp_log (by positivity), hr, em, Real.exp_neg, Real.rpow_sub_one two_ne_zero]; field_simp
    rw [e3] at h6
    have h7 := DSeam.reg_of_exit ht htb (by norm_num : (0 : ℝ) < 1 / 8) (by linarith) h6
    refine h7.trans ?_
    have h8 : c₁ / (16 * b) ≤ 1 / 8 / (2 * b) := by rw [div_div, show 8 * (2 * b) = 16 * b by ring]; gcongr
    gcongr

/-- **`StD8`.** Used: `StD1 d` (only the price of an exit), `StD4 d` (only part (a), with `K' = 8`), `StD7 d` (only the event `CalEv`). -/
theorem main (hd : 2 ≤ d) (h1 : StD1 d) (h4 : StD4 d) (h7 : StD7 d) : StD8 d := by
  intro K
  obtain ⟨p₀, p₁, hp₀, hp₁, h1⟩ := h1 K
  obtain ⟨p₀', p₁', hp₀', hp₁', h4⟩ := h4 K
  obtain ⟨p₀'', p₁'', hp₀'', hp₁'', h7⟩ := h7 K
  refine ⟨min p₀ (min p₀' p₀''), min p₁ (min p₁' p₁''), lt_min hp₀ (lt_min hp₀' hp₀''), lt_min hp₁ (lt_min hp₁' hp₁''), fun a b Λ => ?_⟩
  obtain ⟨b₁, hb₁, h7⟩ := h7 a b Λ
  obtain ⟨b₁', c₀, -, -, -, h1⟩ := h1 a b Λ
  refine ⟨b₁, hb₁, fun w Pw p η hcal χ D β θ R hW hΛ => ?_⟩
  obtain ⟨c₁, hc₁, hc₁1, h4⟩ := h4 χ D a b β θ R (hW.mono ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨C₇, c₇, hC₇, hc₇, h7⟩ := h7 w Pw p η hcal χ D β θ R (hW.mono ((min_le_right _ _).trans (min_le_right _ _)) ((min_le_right _ _).trans (min_le_right _ _))) hΛ
  have hb : 0 < b := hW.pos.trans_le hW.le
  have hP : 1 ≤ Pw := by linarith [hcal.lower]
  refine ⟨min (c₁ / (16 * b)) 1, lt_min (by positivity) one_pos, min_le_right _ _, fun φ => ?_⟩
  obtain ⟨C₁, c₁', Φ, hC₁, hc₁', hΦ, h1⟩ := h1 χ D β θ R (hW.mono (min_le_left _ _) (min_le_left _ _)) hΛ (.pin η) φ 1 0 1 one_pos le_rfl one_pos
  obtain ⟨C₄, c₄, Φ', hC₄, hc₄, -, h4⟩ := h4 (.pin η) φ 1 one_pos
  obtain ⟨B, hB, hball⟩ := exists_ball hcal.weight (by linarith [hcal.lower, hcal.upper]) hC₇
  set C := max C₁ C₄ with hC
  have hC0 : 0 < C := lt_max_of_lt_left hC₁
  have hl2 : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2' : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  -- the depth
  set F₁ := Φ (1 / (c₁ * Real.log 2 / (4 * 8)))
  set F₂ := Φ (1 / (1 / 8 * Real.log 2 / 4))
  have hcl : c₁ * Real.log 2 ≤ 1 := (mul_le_of_le_one_left (by linarith) hc₁1).trans hl2'
  have hF₁ : 0 ≤ F₁ := zero_le_one.trans (hΦ.one_le _ (by rw [le_div_iff₀ (by positivity)]; linarith))
  have hF₂ : 0 ≤ F₂ := zero_le_one.trans (hΦ.one_le _ (by rw [le_div_iff₀ (by positivity)]; linarith))
  have hlP : 0 ≤ Real.log (Pw * 2 ^ Pw) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hP (Real.one_le_rpow one_le_two (by linarith)))
  set A₅ := 128 * (Real.log 2 * (1 + Pw) + C₇) / c₁
  set A₆ := 64 * (Real.log (Pw * 2 ^ Pw) + C₇)
  have hA₅ : 0 ≤ A₅ := by positivity
  have hA₆ : 0 ≤ A₆ := by positivity
  set A := 2 * C + 16 * B + F₁ + F₂ + A₅ + A₆ with hA
  have hA0 : 0 < A := by positivity
  set c := min c₁' (min c₄ c₇) with hc
  refine ⟨max A (C₁ + C₄ + C₇), c, lt_max_of_lt_left hA0, lt_min hc₁' (lt_min hc₄ hc₇), fun {Ω _ P} S t ht N hN => ?_⟩
  have := S.isProbabilityMeasure
  have hN0 : 0 ≤ N := by linarith
  have h5 := (((h1 S t ht N hN).and (h4 S t ht N hN) (by positivity) (by positivity)).and ((h7 S t ht).1 N hN) (by positivity) (by positivity)).of_ae
    (B := fun ω => ∀ γ u v, IsOpt (D t (nf S (.pin η) ω)).toExtMetric w Pw γ u v → ∀ s ∈ Icc u v, RegPt φ (nf S (.pin η) ω) (chg χ t) (min (c₁ / (16 * b)) 1) 0 (max A (C₁ + C₄ + C₇) * N) (γ s)) (by
    filter_upwards [A7.ae_reg (hW.fam t (hW.pos_of_mem ht)) P _ (P4.isAdmissible_nf hd S (.pin η))] with ω hreg hω γ u v hO s hs
    obtain ⟨⟨hL, hOcc⟩, hE⟩ := hω
    have hCN : C₄ * N ≤ C * N := mul_le_mul_of_nonneg_right (le_max_right _ _) hN0
    refine RegPt.mono (δ := c₁ / (16 * b)) (H := 0) (k₀ := A * N) (fun k hk => ?_) (min_le_left _ _) le_rfl (mul_le_mul_of_nonneg_right (le_max_left _ _) hN0)
    have hkl : A * N / 2 ≤ k * Real.log 2 := by nlinarith [mul_nonneg hA0.le hN0, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have g1 : 0 ≤ C * N := by positivity
    have g2 : 0 ≤ B * N := by positivity
    have g3 : F₁ ≤ F₁ * N := le_mul_of_one_le_right hF₁ hN
    have g4 : F₂ ≤ F₂ * N := le_mul_of_one_le_right hF₂ hN
    have g5 : 0 ≤ A₅ * N := by positivity
    have g6 : 0 ≤ A₆ * N := by positivity
    have eA : A * N = 2 * (C * N) + 16 * (B * N) + F₁ * N + F₂ * N + A₅ * N + A₆ * N := by rw [hA]; ring
    rw [eA] at hk hkl
    refine level (E := C₇ * N) (B' := B * N) hreg hcal.weight hP (locEv_mono hL (le_max_left _ _) hN0) (fun x hx r hr hr1 γ ℓ s₀ s₁ hrun h0 h1 r₁ r₂ e1 e2 => (hOcc 8 (by norm_num) x hx r hr hr1 γ ℓ s₀ s₁ hrun h0 h1).1 r₁ r₂ e1 (e2.trans (Real.exp_le_exp.2 (neg_le_neg hCN)))) hE
      (hW.pos_of_mem ht) ht.2 hc₁ hc₁1 (by positivity) (hball N hN) (by linarith) (by linarith) (show C * N + F₁ ≤ k by linarith) (show C * N + F₂ ≤ k by linarith) ?_ ?_ hO hs
    · have e5 : c₁ * (A₅ * N / 2) = 64 * (Real.log 2 * (1 + Pw) * N + C₇ * N) := by simp only [A₅]; field_simp; ring
      have e6 : Real.log 2 * (1 + Pw) ≤ Real.log 2 * (1 + Pw) * N := le_mul_of_one_le_right (by positivity) hN
      have e7 : c₁ * (A₅ * N / 2) ≤ c₁ * (k * Real.log 2) := mul_le_mul_of_nonneg_left (by linarith) hc₁.le
      linarith
    · have e5 : A₆ * N / 2 = 32 * (Real.log (Pw * 2 ^ Pw) * N + C₇ * N) := by simp only [A₆]; ring
      have e6 : Real.log (Pw * 2 ^ Pw) ≤ Real.log (Pw * 2 ^ Pw) * N := le_mul_of_one_le_right hlP hN
      linarith)
  refine h5.le ?_
  have e : ∀ c' : ℝ, c ≤ c' → Real.exp (-(c' * N)) ≤ Real.exp (-(c * N)) := fun c' h => Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right h hN0))
  calc C₁ * Real.exp (-(c₁' * N)) + C₄ * Real.exp (-(c₄ * N)) + C₇ * Real.exp (-(c₇ * N))
      ≤ C₁ * Real.exp (-(c * N)) + C₄ * Real.exp (-(c * N)) + C₇ * Real.exp (-(c * N)) := by
        gcongr
        exacts [min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)]
    _ = (C₁ + C₄ + C₇) * Real.exp (-(c * N)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end ChargeContinuity.D8
