import ChargeContinuity.Q5bDet
import ChargeContinuity.D1All
import ChargeContinuity.D4All
import ChargeContinuity.P4

/-!
# The two entrances (paper, page 30, step 4)

`main : StQ5b K`, from `StD1`, `StD4`, `StB7`.

Order: `ρ, p' → N₁, N₄ (probabilities p'/2) → Φ → X → k`. `k ≍ B₁X² + Φ₁(X)`, `ℓ = 2^{-k}/2`, `w₀ = 1/Φ(X) ≤ 2^{-k}/800`. The regularity at `s` is `StD4`(b) with `K' = 1`, `M = 1`, `u = 2^{-k}/122`; at `t` it costs half of the margin, `|q(t) - q(s)| ≤ J|t-s|` (`StB7`(a)).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup)
open ChargeContinuity.Skel
open ChargeContinuity.A1 (InT)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.Q5b

theorem msh_inv (k : ℕ) : (msh k)⁻¹ = 2 ^ k := by rw [msh, inv_pow, inv_inv]

theorem msh_le_inv {k : ℕ} {x : ℝ} (hx : 0 < x) (h : x ≤ k) : msh k ≤ x⁻¹ := by
  rw [← inv_inv (msh k), msh_inv]
  exact inv_anti₀ hx (h.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le))

/-- **The numbers.** `ε₀`: the cost of leaving the entrance ball; `M`: a lower bound of `Φ`; `C₄, N₄, M₄`: the depth in `StD4`(b). -/
theorem numbers {C N c₁ b ε₀ ρ M C₄ N₄ M₄ : ℝ} {Φ₁ : ℝ → ℝ} (hC : 0 < C) (hN : 0 ≤ N) (hc₁ : 0 < c₁) (hb : 0 < b) (hε : 0 < ε₀) (hρ : 0 < ρ) (hC₄ : 0 ≤ C₄) (hN₄ : 0 ≤ N₄) (hΦ₁ : InT Φ₁) :
    ∃ Φ : ℝ → ℝ, InT Φ ∧ (∀ X, 1 ≤ X → M ≤ Φ X) ∧ ∀ X : ℝ, 1 ≤ X → ∃ k : ℕ, C * (N + X) + Φ₁ X ≤ k ∧ msh k ≤ X⁻¹ ∧ msh k ≤ ρ / 96 ∧
      (∀ s ≤ b, C * Real.exp (s * X - c₁ * X⁻¹ * k) ≤ X⁻¹ ∧ C * Real.exp (s * X - c₁ * X⁻¹ * k) < ε₀) ∧ (Φ X)⁻¹ ≤ msh k / 800 ∧ C₄ * (N₄ + Real.log (1 / (msh k / 122))) + M₄ ≤ Φ X := by
  set A : ℝ := |Real.log C| + |Real.log ε₀| + 1 with hA
  have hA0 : 0 < A := by positivity
  set B : ℝ := C * (N + 1) + (b + 1 + A) / c₁ + 96 / ρ + 1 with hB
  have e1 : 0 < C * (N + 1) := by positivity
  have e2 : 0 < (b + 1 + A) / c₁ := by positivity
  have e3 : 0 < 96 / ρ := by positivity
  have hB1 : 1 ≤ B := by linarith
  set G : ℝ → ℝ := fun x => B * x ^ 2 + Φ₁ x with hG
  have hGT : InT G := ((InT.id.pow 2).const_mul hB1).add hΦ₁
  set M' : ℝ := 2400 + |M| + |M₄| + C₄ * (N₄ + 122 + 1) with hM'
  have hM1 : 2400 ≤ M' := by have : 0 ≤ C₄ * (N₄ + 122 + 1) := by positivity
                             linarith [abs_nonneg M, abs_nonneg M₄]
  have hexp : ∀ X, 1 ≤ X → 1 ≤ Real.exp (G X) := fun X hX => Real.one_le_exp (zero_le_one.trans (hGT.one_le X hX))
  refine ⟨fun x => M' * Real.exp (G x), hGT.exp.const_mul (by linarith), fun X hX => ?_, fun X hX => ?_⟩
  · have h0 : 0 ≤ C₄ * (N₄ + 122 + 1) := by positivity
    have h1 : M ≤ M' := by linarith [le_abs_self M, abs_nonneg M₄]
    nlinarith [hexp X hX]
  have hX0 : 0 < X := by linarith
  have hG0 : 0 ≤ G X := zero_le_one.trans (hGT.one_le X hX)
  have hΦ0 := hΦ₁.pos hX
  refine ⟨⌈G X⌉₊, ?_⟩
  set k := ⌈G X⌉₊ with hk
  have k1 : G X ≤ k := Nat.le_ceil _
  have k2 : (k : ℝ) < G X + 1 := Nat.ceil_lt_add_one hG0
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hX3 : 1 ≤ X ^ 2 := by nlinarith
  have hBX : B * X ^ 2 = C * (N + 1) * X ^ 2 + (b + 1 + A) / c₁ * X ^ 2 + 96 / ρ * X ^ 2 + X ^ 2 := by rw [hB]; ring
  have p1 : 0 < C * (N + 1) * X ^ 2 := by positivity
  have p2 : 0 < (b + 1 + A) / c₁ * X ^ 2 := by positivity
  have p3 : 96 / ρ ≤ 96 / ρ * X ^ 2 := le_mul_of_one_le_right e3.le hX3
  have k3 : B * X ^ 2 + Φ₁ X ≤ k := k1
  have hm := msh_pos k
  have hcst : ∀ s ≤ b, C * Real.exp (s * X - c₁ * X⁻¹ * k) < Real.exp (-X) * min 1 ε₀ := fun s hs => by
    have h1 : (b + 1 + A) * X ≤ c₁ * X⁻¹ * k := by
      calc (b + 1 + A) * X = c₁ * X⁻¹ * ((b + 1 + A) / c₁ * X ^ 2) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : s * X ≤ b * X := mul_le_mul_of_nonneg_right hs hX0.le
    have h3 : A ≤ A * X := le_mul_of_one_le_right hA0.le hX
    have h4 : Real.log (min 1 ε₀) ≥ -|Real.log ε₀| := by
      rcases min_choice 1 ε₀ with h | h <;> rw [h]
      · simp
      · exact neg_abs_le _
    calc C * Real.exp (s * X - c₁ * X⁻¹ * k) = Real.exp (Real.log C + (s * X - c₁ * X⁻¹ * k)) := by rw [Real.exp_add, Real.exp_log hC]
      _ < Real.exp (-X + Real.log (min 1 ε₀)) := Real.exp_lt_exp.2 (by linarith [le_abs_self (Real.log C)])
      _ = _ := by rw [Real.exp_add, Real.exp_log (lt_min one_pos hε)]
  have hXe : Real.exp (-X) ≤ X⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ hX0 (by linarith [Real.add_one_le_exp X])
  have hpow : (msh k)⁻¹ ≤ 3 * Real.exp (G X) := by
    rw [msh_inv]
    calc (2 : ℝ) ^ k ≤ Real.exp 1 ^ k := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) k
      _ = Real.exp k := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ Real.exp (1 + G X) := Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := by rw [Real.exp_add]; exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos _).le
  refine ⟨?_, msh_le_inv hX0 (by linarith), ?_, fun s hs => ⟨?_, ?_⟩, ?_, ?_⟩
  · have : C * (N + X) ≤ C * (N + 1) * X ^ 2 := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by nlinarith) hC.le
    linarith
  · have := msh_le_inv (k := k) e3 (by linarith)
    rwa [inv_div] at this
  · exact (hcst s hs).le.trans ((mul_le_of_le_one_right (Real.exp_pos _).le (min_le_left _ _)).trans hXe)
  · refine (hcst s hs).trans_le ((mul_le_of_le_one_left (le_min zero_le_one hε.le) ?_).trans (min_le_right _ _))
    exact Real.exp_le_one_iff.2 (by linarith)
  · rw [show msh k / 800 = (800 * (msh k)⁻¹)⁻¹ by field_simp]
    refine inv_anti₀ (by positivity) ?_
    have := hexp X hX
    nlinarith
  · have hlog : Real.log (1 / (msh k / 122)) ≤ 122 + 1 * Real.exp (G X) := by
      rw [show 1 / (msh k / 122) = 122 * (msh k)⁻¹ by field_simp, msh_inv, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have h1 : Real.log 122 ≤ 122 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      have h2 : (k : ℝ) * Real.log 2 ≤ k := mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])
      linarith [Real.add_one_le_exp (G X)]
    have hE := hexp X hX
    have h1 : C₄ * (N₄ + Real.log (1 / (msh k / 122))) ≤ C₄ * ((N₄ + 122 + 1) * Real.exp (G X)) := by
      refine mul_le_mul_of_nonneg_left ?_ hC₄
      nlinarith
    have h2 : M₄ ≤ |M₄| * Real.exp (G X) := (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hE)
    have h3 : 0 ≤ (2400 + |M|) * Real.exp (G X) := by positivity
    have h4 : M' * Real.exp (G X) = (2400 + |M|) * Real.exp (G X) + |M₄| * Real.exp (G X) + C₄ * ((N₄ + 122 + 1) * Real.exp (G X)) := by rw [hM']; ring
    simp only [h4]
    linarith

/-- a depth `N` with failure probability `≤ p` -/
theorem exists_depth {C c p : ℝ} (hc : 0 < c) (hp : 0 < p) : ∃ N : ℝ, 1 ≤ N ∧ C * Real.exp (-(c * N)) ≤ p := by
  have h : Tendsto (fun N : ℝ => C * Real.exp (-(c * N))) atTop (𝓝 (C * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)).const_mul C
  rw [mul_zero] at h
  obtain ⟨N, h1, h2⟩ := ((h.eventually (gt_mem_nhds hp)).and (eventually_ge_atTop 1)).exists
  exact ⟨N, h2, h1.le⟩

variable {d : ℕ} [NeZero d]

/-- **`StQ5b`** from `StD1`, `StD4`, `StB7`. -/
theorem main_of (hd : 2 ≤ d) (K : NoiseKernel d) (hD1 : StD1 d) (hD4 : StD4 d) (hB7 : StB7 d K) : StQ5b K := by
  obtain ⟨p₀, p₁, hp₀, hp₁, h1⟩ := hD1 K
  obtain ⟨p₀', p₁', hp₀', hp₁', h4⟩ := hD4 K
  refine ⟨min p₀ p₀', min p₁ p₁', lt_min hp₀ hp₀', lt_min hp₁ hp₁', fun χ a b => ⟨0, fun D β θ R hW wB Pw pw η _ _ φ _ p' ρ hp' hρ hρ1 => ?_⟩⟩
  have ha := hW.pos
  have hb : 0 < b := ha.trans_le hW.le
  obtain ⟨b₁, c₁, hb₁, hc₁, -, h1⟩ := h1 a b (|χ a| + √(2 * d) * (b - a))
  obtain ⟨C₁, κ₁, Φ₁, hC₁, hκ₁, hΦ₁, h1⟩ := h1 χ D β θ R (hW.mono (min_le_left _ _) (min_le_left _ _)) (P4.chi_bound hd hB7 hW.fam ha) (.pin (pinA d)) φ 2 0 1 two_pos le_rfl one_pos
  obtain ⟨c₄, hc₄, -, h4⟩ := h4 χ D a b β θ R (hW.mono (min_le_right _ _) (min_le_right _ _))
  obtain ⟨C₄, κ₄, Φ₄, hC₄, hκ₄, hΦ₄, h4⟩ := h4 (.pin (pinA d)) φ 2 two_pos
  obtain ⟨J, hJ, hlip⟩ := P4.chg_lip hd hB7 hW.fam ha hW.le
  obtain ⟨N₁, hN₁, q1⟩ := exists_depth (C := C₁) hκ₁ (half_pos hp')
  obtain ⟨N₄, hN₄, q4⟩ := exists_depth (C := C₄) hκ₄ (half_pos hp')
  obtain ⟨Φ, hΦ, hM, hnum⟩ := numbers (ε₀ := Real.exp (-(C₁ * N₁)) * (ρ / 32) ^ b₁) (M := 100 / ρ + 2 / c₄ + 2 * J / c₄) (N₄ := N₄) (M₄ := Φ₄ 1) hC₁ (zero_le_one.trans hN₁) hc₁ hb (by positivity) hρ hC₄.le
    (zero_le_one.trans hN₄) hΦ₁
  have hj1 : 0 < 100 / ρ := by positivity
  have hj2 : 0 < 2 / c₄ := by positivity
  have hj3 : 0 < 2 * J / c₄ := by positivity
  refine ⟨Φ, hΦ, fun x hx => by linarith [hM x hx], fun X hX t ht s hs hts {Ω} _ μ S => ?_⟩
  have hP := S.isProbabilityMeasure
  have hreg : ∀ᵐ ω ∂μ, Tkt.Reg (D s (gA S ω)).toExtMetric := A7.ae_reg (hW.fam s (hW.pos_of_mem hs)) μ (gA S) (P4.isAdmissible_nf hd S (.pin (pinA d)))
  refine ((((h1 S s hs N₁ hN₁).le q1).and ((h4 S s hs N₄ hN₄).le q4) (half_pos hp').le (half_pos hp').le).le (add_halves p').le).of_ae ?_
  filter_upwards [hreg] with ω hE hω x g e p s₀ c Λ α β h2 h3 hg hα hβ
  obtain ⟨hL, hO⟩ := hω
  obtain ⟨k, k1, k2, k3, k4, k5, k6⟩ := hnum X hX
  have hΦX := hΦ.pos hX
  -- the margins
  have m1 : (Φ X)⁻¹ ≤ c₄ / 2 := by
    rw [← inv_div]; exact inv_anti₀ hj2 (by linarith [hM X hX])
  have m2 : J * (Φ X)⁻¹ ≤ c₄ / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hΦX]
    have h5 := mul_le_mul_of_nonneg_left (by linarith [hM X hX] : 2 * J / c₄ ≤ Φ X) (half_pos hc₄).le
    have e : c₄ / 2 * (2 * J / c₄) = J := by field_simp
    linarith
  have m3 : chg χ s - chg χ t ≤ c₄ / 2 := by
    have h5 := (abs_le.1 (hlip t ht s hs)).1
    have h6 := mul_le_mul_of_nonneg_left hts hJ.le
    linarith
  obtain ⟨τα, τβ, γ, hDoor⟩ := exists_door (R := fun u y => RegPt φ (gA S ω) (chg χ s) c₄ 0 (C₄ * (N₄ + Real.log (1 / u)) + Φ₄ 1) y) hE hL hb₁ hC₁.le (fun y hy u hu hu1 γ ℓ σ₀ σ₁ r1 r2 r3 r4 r5 => by
      have h5 := (hO 1 le_rfl y hy u hu hu1 γ ℓ σ₀ σ₁ r1 r2 r3).2 1 le_rfl r4 r5
      rw [div_one, mul_one, Real.log_one, add_zero] at h5
      exact h5) hX (fun y (hy : Reg2 φ (gA S ω) χ t s X y) => hy.2) hρ hρ1 k1 k2 k3 (k4 s hs.2).1 (k4 s hs.2).2 h2 h3 hg hα hβ k5
  refine ⟨τα, τβ, γ, hDoor.imp fun y hy => ⟨fun j hj => ?_, hy.mono (by linarith) hΦX.le k6⟩⟩
  have h5 := hy j (k6.trans hj)
  have h6 : (0 : ℝ) ≤ j * Real.log 2 := by positivity
  have h7 := mul_le_mul_of_nonneg_right (by linarith : chg χ s - c₄ ≤ chg χ t - (Φ X)⁻¹) h6
  linarith

/-- **`StQ5b`, the entrances** -/
theorem main (hd : 2 ≤ d) (K : NoiseKernel d) : StQ5b K :=
  have h5 : StB5 d K := B5.main (B3.main K)
  main_of hd K (D1.closed hd) (D4.closed hd) (B7.main h5 (B6.main h5))

end ChargeContinuity.Q5b
