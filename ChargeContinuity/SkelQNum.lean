import ChargeContinuity.SkelQ

/-!
# From `StQ1`–`StQ9` to `StQ10`, part 1: frames, numbers, (6.5)

* `QNode.and`, `QNode.to'`: the frames of the steps can be joined (`p₀`, `p₁` the minimum, `b₀` the maximum).
* `num_ok`: the choice of the numbers satisfies `QNum.Ok`. With `x = 1/v`:
  `1/λ = 200 (C₀/a₀) W_m Λ`, `1/λ' = 400 x Λ (1+2T)/λ`, `1/h = 16000 (C₀/a₀) x Λ/λ`.
* `near_of`: (6.5) from `StQ7` with `κ = v/(100(1+b))` and `|t-s| · sup|f| ≤ v/100`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist intSetDist)
open scoped Distributions ENNReal NNReal RealInnerProductSpace

namespace ChargeContinuity.Skel
open A1 (InT)

section Frame
variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

omit [NeZero d] in
theorem IsCal.mono {b₁ b₁' : ℝ} {w : Space d → ℝ} {Pw p : ℝ} {η : PinDensity (Space d)} (h : IsCal b₁ w Pw p η) (hb : b₁' ≤ b₁) : IsCal b₁' w Pw p η :=
  { h with lower := by linarith [h.lower] }

theorem QNode.and {A B : (ℝ → ℝ) → (ℝ → Distr d → LSCMetric (Space d)) → ℝ → ℝ → (Space d → ℝ) → PinDensity (Space d) → Prop} (hA : QNode K A) (hB : QNode K B) :
    QNode K fun χ D a b w φ => A χ D a b w φ ∧ B χ D a b w φ := by
  obtain ⟨p₀, p₁, h0, h1, hA⟩ := hA
  obtain ⟨q₀, q₁, k0, k1, hB⟩ := hB
  refine ⟨min p₀ q₀, min p₁ q₁, lt_min h0 k0, lt_min h1 k1, fun χ a b => ?_⟩
  obtain ⟨b₀, hA⟩ := hA χ a b
  obtain ⟨c₀, hB⟩ := hB χ a b
  exact ⟨max b₀ c₀, fun D β θ R hW wB Pw pw η hC hC' φ hφ =>
    ⟨hA D β θ R (hW.mono (min_le_left _ _) (min_le_left _ _)) wB Pw pw η (hC.mono (le_max_left _ _)) hC' φ hφ, hB D β θ R (hW.mono (min_le_right _ _) (min_le_right _ _)) wB Pw pw η (hC.mono (le_max_right _ _)) hC' φ hφ⟩⟩

/-- A density with support in `B̄_1` exists: the calibration contains one. So `φ` disappears from `StQ10`. -/
theorem QNode.to' {A : (ℝ → ℝ) → (ℝ → Distr d → LSCMetric (Space d)) → ℝ → ℝ → (Space d → ℝ) → PinDensity (Space d) → Prop} {B : (ℝ → ℝ) → (ℝ → Distr d → LSCMetric (Space d)) → ℝ → ℝ → Prop} (hA : QNode K A)
    (h : ∀ χ D a b wB φ (pw : ℝ), 0 < a → a ≤ b → 0 < pw → IsBdyWeight (Metric.ball 0 1) wB pw (Metric.closedBall 0 (1 / 2)) → A χ D a b wB φ → B χ D a b) : QNode' K B := by
  obtain ⟨p₀, p₁, h0, h1, hA⟩ := hA
  refine ⟨p₀, p₁, h0, h1, fun χ a b => ?_⟩
  obtain ⟨b₀, hA⟩ := hA χ a b
  exact ⟨max b₀ 0, fun D β θ R hW wB Pw pw η hC hC' => h χ D a b wB η pw hW.pos hW.le (by linarith [hC.lower, hC.upper, le_max_right b₀ 0]) hC.weight
    (hA D β θ R hW wB Pw pw η (hC.mono (le_max_left _ _)) hC' η (hC.pin.trans Metric.ball_subset_closedBall))⟩

end Frame

theorem num_aux₁ {c Λ W il a₀ C₀ : ℝ} (ha : 0 < a₀) (hC : 0 < C₀) (hcd : c = C₀ / a₀) (hc : 4 ≤ c) (hΛ : 100 ≤ Λ) (hW : 1 ≤ W) (hil : il = 200 * c * (W * Λ)) :
    1 ≤ il ∧ il⁻¹ * W ≤ 1 / 2 ∧ il⁻¹ * Λ ≤ a₀ / (100 * C₀) := by
  have hW0 : 0 < W := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have h1 : W * 1 ≤ W * Λ := mul_le_mul_of_nonneg_left (by linarith) hW0.le
  have h2 : 4 * (W * Λ) ≤ c * (W * Λ) := mul_le_mul_of_nonneg_right hc (by positivity)
  have h3 : 2 * W ≤ il := by rw [hil]; linarith
  have h0 : 0 < il := by linarith
  refine ⟨by linarith, ?_, ?_⟩
  · rw [inv_mul_le_iff₀ h0]; linarith
  · have : il⁻¹ * Λ = a₀ / (200 * C₀ * W) := by rw [hil, hcd]; field_simp
    rw [this]
    refine div_le_div_of_nonneg_left ha.le (by positivity) ?_
    linarith [mul_le_mul_of_nonneg_left hW hC.le]

theorem num_aux₂ {v Λ il : ℝ} (hv : 0 < v) (hv1 : v < 1 / 100) (hΛ : 100 ≤ Λ) (hil : 1 ≤ il) : 0 < v * il⁻¹ * Λ⁻¹ ∧ v * il⁻¹ * Λ⁻¹ < 1 := by
  have h1 : il⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hil
  have h2 : Λ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h0 : 0 < il⁻¹ := inv_pos.2 (by linarith)
  have h0' : 0 < Λ⁻¹ := inv_pos.2 (by linarith)
  refine ⟨by positivity, ?_⟩
  calc v * il⁻¹ * Λ⁻¹ ≤ v * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left h1 hv.le) h2 h0'.le (by linarith)
    _ < 1 := by linarith

theorem num_aux₃ {v Λ T il il' : ℝ} (hv : 0 < v) (hv1 : v < 1 / 100) (hΛ : 100 ≤ Λ) (hT : 1 ≤ T) (hil : 1 ≤ il) (hil' : il' = 400 * (v⁻¹ * (il * (Λ * (1 + 2 * T))))) :
    2 * il < il' ∧ il'⁻¹ < il⁻¹ / 2 ∧ il'⁻¹ * (1 + 2 * T) = v * il⁻¹ * Λ⁻¹ / 400 := by
  have hx : 1 ≤ v⁻¹ := (one_le_inv₀ hv).2 (by linarith)
  have h2 : 1 ≤ Λ * (1 + 2 * T) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have h0 : 0 < il := by linarith
  have h3 : il * 1 ≤ il * (Λ * (1 + 2 * T)) := mul_le_mul_of_nonneg_left h2 h0.le
  have h4 : 1 * (il * (Λ * (1 + 2 * T))) ≤ v⁻¹ * (il * (Λ * (1 + 2 * T))) := mul_le_mul_of_nonneg_right hx (by linarith)
  have h5 : 2 * il < il' := by rw [hil']; linarith
  have hT1 : 0 < 1 + 2 * T := by linarith
  have hΛ0 : 0 < Λ := by linarith
  refine ⟨h5, ?_, ?_⟩
  · calc il'⁻¹ < (2 * il)⁻¹ := inv_strictAnti₀ (by positivity) h5
      _ = il⁻¹ / 2 := by rw [mul_inv]; ring
  · rw [hil']; field_simp

theorem num_aux₄ {v Λ il ih a₀ C₀ : ℝ} (hv : 0 < v) (ha : 0 < a₀) (hC : 0 < C₀) (hac : a₀ / C₀ ≤ 1) (hΛ : 100 ≤ Λ) (hil : 1 ≤ il) (hu : 0 < v * il⁻¹ * Λ⁻¹) (hu1 : v * il⁻¹ * Λ⁻¹ < 1)
    (hih : ih = 16000 * (C₀ / a₀) * (v⁻¹ * (il * Λ))) : 0 < ih ∧ ih⁻¹ < v * il⁻¹ * Λ⁻¹ / 100 ∧ ih⁻¹ < a₀ / (8000 * C₀) := by
  have h0 : 0 < il := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have e2 : ih⁻¹ = v * il⁻¹ * Λ⁻¹ * (a₀ / C₀) / 16000 := by rw [hih]; field_simp
  have e3 : a₀ / (8000 * C₀) = (a₀ / C₀) / 8000 := by field_simp
  have hq : 0 < a₀ / C₀ := by positivity
  have h1 := mul_le_mul_of_nonneg_left hac hu.le
  have h2 := mul_lt_mul_of_pos_right hu1 hq
  refine ⟨by rw [hih]; positivity, ?_, ?_⟩
  · rw [e2]; linarith
  · rw [e2, e3]; linarith

/-- the numbers of the assembly are as in (6.4) -/
theorem num_ok {v A₀ a₀ a₁ C₀ ρ Λ W T il il' ih Fb B X6 Fc R : ℝ} (hv : 0 < v) (hv1 : v < 1 / 100) (hA : 1 ≤ A₀) (ha : 0 < a₀) (ha1 : a₀ ≤ 1) (ha₁ : 0 < a₁) (hC : 4 ≤ C₀) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 100)
    (hΛ : 100 ≤ Λ) (hW : 1 ≤ W) (hT : 1 ≤ T) (hil : il = 200 * (C₀ / a₀) * (W * Λ)) (hil' : il' = 400 * (v⁻¹ * (il * (Λ * (1 + 2 * T))))) (hih : ih = 16000 * (C₀ / a₀) * (v⁻¹ * (il * Λ)))
    (hFb : 100 / ρ ≤ Fb) (hB : 2 < B) (h6 : Fb ≤ X6) (hFc : 10 * X6 ≤ Fc) (hR : 1 ≤ R) :
    QNum.Ok ⟨v, A₀, a₀, a₁, C₀, ρ, Λ, W, T, il⁻¹, il'⁻¹, ih⁻¹, Fb⁻¹, B, Fc⁻¹, R⟩ := by
  have hC0 : 0 < C₀ := by linarith
  have hc : 4 ≤ C₀ / a₀ := by rw [le_div_iff₀ ha]; linarith
  obtain ⟨h1, h2, h3⟩ := num_aux₁ ha hC0 rfl hc hΛ hW hil
  obtain ⟨h4, h5⟩ := num_aux₂ hv hv1 hΛ h1
  obtain ⟨h6', h7, h8⟩ := num_aux₃ hv hv1 hΛ hT h1 hil'
  obtain ⟨h9, h10, h11⟩ := num_aux₄ hv ha hC0 (by rw [div_le_one hC0]; linarith) hΛ h1 h4 h5 hih
  have hFb0 : 0 < Fb := lt_of_lt_of_le (by positivity) hFb
  have hFc0 : 0 < Fc := by linarith
  exact {
    v_pos := hv, v_lt := hv1, A₀_ge := hA, a₀_pos := ha, a₀_le := ha1, a₁_pos := ha₁, C₀_ge := hC, ρ_pos := hρ, ρ_le := hρ1, Λ_ge := hΛ, Wm_ge := hW, T_ge := hT
    lam_pos := inv_pos.2 (by linarith), lam_W := h2, lam_L := h3
    lam'_pos := inv_pos.2 (by linarith), lam'_lt := h7, lam'_T := h8.trans_le (by linarith : v * il⁻¹ * Λ⁻¹ / 400 ≤ v * il⁻¹ * Λ⁻¹ / 100)
    h_pos := inv_pos.2 h9, h_lt := h10, h_lt' := h11
    w₀_pos := inv_pos.2 hFb0
    w₀_le := (inv_anti₀ (by positivity) hFb).trans (by rw [inv_div])
    B_gt := hB, ι_pos := inv_pos.2 hFc0
    ι_le := (inv_anti₀ (by positivity : 0 < 10 * Fb) (by linarith)).trans (by rw [mul_inv]; dsimp only; linarith)
    R_ge := hR }

/-- **(6.5)** -/
theorem near_of {d : ℕ} {t s v b L : ℝ} {m f : Space d → ℝ} (hv : 0 < v) (hv1 : v < 1 / 100) (ht : 0 < t) (htb : t ≤ b) (hm : ∀ z, 0 < m z)
    (h : ∀ z, t⁻¹ * Real.log (m z) ≤ f z ∧ f z ≤ t⁻¹ * Real.log (m z) + 2 * (100 * (1 + b) * v⁻¹)⁻¹) (hL : ∀ z, |f z| ≤ L) (hs : |t - s| * L ≤ v / 100) : IsNear t s v m f := fun z => by
  obtain ⟨h1, h2⟩ := h z
  have h3 : Real.log (m z) ≤ t * f z := by
    have := mul_le_mul_of_nonneg_left h1 ht.le
    rwa [mul_inv_cancel_left₀ ht.ne'] at this
  have h4 : t * f z ≤ Real.log (m z) + v / 50 := by
    have := mul_le_mul_of_nonneg_left h2 ht.le
    rw [mul_add, mul_inv_cancel_left₀ ht.ne'] at this
    have h5 : t * (2 * (100 * (1 + b) * v⁻¹)⁻¹) = t / (1 + b) * (v / 50) := by
      have : 1 + b ≠ 0 := by linarith
      field_simp; ring
    have h6 : t / (1 + b) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith
  have h7 : |(s - t) * f z| ≤ v / 100 := by
    rw [abs_mul, abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left (hL z) (abs_nonneg _)).trans hs
  obtain ⟨h8, h9⟩ := abs_le.1 h7
  have hme : m z = Real.exp (Real.log (m z)) := (Real.exp_log (hm z)).symm
  have up : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → Real.exp y ≤ 1 + y + y ^ 2 := fun y h0 h1 => by
    linarith [(abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := y) (by rwa [abs_of_nonneg h0]))).2]
  have hm0 := hm z
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold ew
  · rw [hme]; exact Real.exp_le_exp.2 h3
  · calc Real.exp (t * f z) ≤ Real.exp (v / 50 + Real.log (m z)) := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp (v / 50) * m z := by rw [Real.exp_add, Real.exp_log hm0]
      _ ≤ _ := mul_le_mul_of_nonneg_right ((up _ (by positivity) (by linarith)).trans (by nlinarith)) hm0.le
  · calc (1 - v / 2) * m z ≤ Real.exp (-(v / 100)) * m z := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-(v / 100))]) hm0.le
      _ = Real.exp (-(v / 100) + Real.log (m z)) := by rw [Real.exp_add, Real.exp_log hm0]
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  · calc Real.exp (s * f z) ≤ Real.exp (v / 25 + Real.log (m z)) := Real.exp_le_exp.2 (by nlinarith)
      _ = Real.exp (v / 25) * m z := by rw [Real.exp_add, Real.exp_log hm0]
      _ ≤ _ := mul_le_mul_of_nonneg_right ((up _ (by positivity) (by linarith)).trans (by nlinarith)) hm0.le

end ChargeContinuity.Skel
