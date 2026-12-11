import ConformalDimension.Radial.PB11Scale

/-!
# PB11 asymptotics: the "`K₀ = log(1/α)` large" conditions of B10.1

Elementary eventual inequalities as `K → ∞` used to choose `α₁` in `ThinBandStatement` (packet PB11):

* `eventually_le_const_mul_exp` — `Λ ≤ b e^{εK}`;
* `eventually_const_mul_exp_neg_le` — `C e^{−(4/δ)(B+1)K} ≤ e^{−(BK + log 2)/(δ/4)}` (mark exceedances);
* `eventually_gauss_le` — `A(1 + gK) e^{−qK²} ≤ e^{−(EK + F)}` (short paddings: Gaussian decay beats exponentials);
* `eventually_lt_mul_exp` — `L₁K < a₀(c₂ e^{sK} − c₃)` (long windows: exponential growth beats linear).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Topology

namespace ConformalDimension.Radial.PB11

/-- Eventually `Λ ≤ b e^{εK}` (`b, ε > 0`). -/
theorem eventually_le_const_mul_exp (Λ : ℝ) {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∀ᶠ K in atTop, Λ ≤ b * Real.exp (ε * K) := by
  have h : Tendsto (fun K : ℝ => b * Real.exp (ε * K)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hε)).const_mul_atTop hb
  exact h.eventually_ge_atTop Λ

/-- Eventually `C e^{−(4/δ)(B+1)K} ≤ e^{−(BK + log 2)/(δ/4)}` (`δ > 0`). -/
theorem eventually_const_mul_exp_neg_le (C B : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ K in atTop, C * Real.exp (-(4 / δ * (B + 1) * K)) ≤ Real.exp (-(B * K + Real.log 2) / (δ / 4)) := by
  have h : Tendsto (fun K : ℝ => Real.exp (4 / δ * (K - Real.log 2))) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop (by positivity))
  filter_upwards [h.eventually_ge_atTop C] with K hK
  calc C * Real.exp (-(4 / δ * (B + 1) * K))
      ≤ Real.exp (4 / δ * (K - Real.log 2)) * Real.exp (-(4 / δ * (B + 1) * K)) :=
        mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le
    _ = Real.exp (-(B * K + Real.log 2) / (δ / 4)) := by
        rw [← Real.exp_add]
        congr 1
        field_simp
        ring

/-- **Gaussian decay beats exponentials**: eventually `A(1 + gK) e^{−qK²} ≤ e^{−(EK + F)}` (`q > 0`, `A, g ≥ 0`). -/
theorem eventually_gauss_le {A g q : ℝ} (E F : ℝ) (hq : 0 < q) (hA : 0 ≤ A) (hg : 0 ≤ g) :
    ∀ᶠ K in atTop, A * (1 + g * K) * Real.exp (-(q * K ^ 2)) ≤ Real.exp (-(E * K + F)) := by
  -- `A(1 + gK)e^{−K} → 0`
  have h0 : Tendsto (fun K : ℝ => A * Real.exp (-K) + A * g * (K ^ 1 * Real.exp (-K))) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul A)
    have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (A * g))
    simpa using h1.add h2
  filter_upwards [h0.eventually (gt_mem_nhds one_pos), eventually_ge_atTop 1,
    eventually_ge_atTop ((|E| + |F| + 1) / q)] with K hK1 hK hKq
  have hK0 : 0 < K := by linarith
  -- `−qK² ≤ −K − (EK + F)`
  have hexp : -(q * K ^ 2) ≤ -K + -(E * K + F) := by
    have h1 : (|E| + |F| + 1) ≤ q * K := by rw [div_le_iff₀ hq] at hKq; linarith
    have h2 : (|E| + |F| + 1) * K ≤ q * K ^ 2 := by nlinarith
    have h3 : E * K ≤ |E| * K := mul_le_mul_of_nonneg_right (le_abs_self E) hK0.le
    have h4 : F ≤ |F| * K := by nlinarith [le_abs_self F, abs_nonneg F]
    nlinarith
  have hpos : 0 ≤ A * (1 + g * K) := by positivity
  calc A * (1 + g * K) * Real.exp (-(q * K ^ 2))
      ≤ A * (1 + g * K) * Real.exp (-K + -(E * K + F)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) hpos
    _ = (A * Real.exp (-K) + A * g * (K ^ 1 * Real.exp (-K))) * Real.exp (-(E * K + F)) := by
        rw [Real.exp_add]; ring
    _ ≤ 1 * Real.exp (-(E * K + F)) := mul_le_mul_of_nonneg_right hK1.le (Real.exp_pos _).le
    _ = Real.exp (-(E * K + F)) := one_mul _

/-- **Exponential growth beats linear**: eventually `L₁K < a₀(c₂ e^{sK} − c₃)` (`a₀, c₂, s > 0`). -/
theorem eventually_lt_mul_exp (L₁ c₃ : ℝ) {a₀ c₂ s : ℝ} (ha₀ : 0 < a₀) (hc₂ : 0 < c₂) (hs : 0 < s) :
    ∀ᶠ K in atTop, L₁ * K < a₀ * (c₂ * Real.exp (s * K) - c₃) := by
  set p := a₀ * c₂ * s ^ 2 / 2 with hp
  have hp0 : 0 < p := by positivity
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ((|L₁| + |a₀ * c₃| + 1) / p)] with K hK hKp
  have hK0 : 0 < K := by linarith
  have hsK : 0 ≤ s * K := by positivity
  have hq := Real.quadratic_le_exp_of_nonneg hsK
  have h1 : p * K ^ 2 ≤ a₀ * c₂ * Real.exp (s * K) := by
    have : (s * K) ^ 2 / 2 ≤ Real.exp (s * K) := by nlinarith
    have h2 : a₀ * c₂ * ((s * K) ^ 2 / 2) ≤ a₀ * c₂ * Real.exp (s * K) :=
      mul_le_mul_of_nonneg_left this (by positivity)
    calc p * K ^ 2 = a₀ * c₂ * ((s * K) ^ 2 / 2) := by rw [hp]; ring
      _ ≤ _ := h2
  have h3 : (|L₁| + |a₀ * c₃| + 1) ≤ p * K := by rw [div_le_iff₀ hp0] at hKp; linarith
  have h4 : (|L₁| + |a₀ * c₃| + 1) * K ≤ p * K ^ 2 := by nlinarith
  have h5 : L₁ * K ≤ |L₁| * K := mul_le_mul_of_nonneg_right (le_abs_self L₁) hK0.le
  have h6 : a₀ * c₃ ≤ |a₀ * c₃| * K := by nlinarith [le_abs_self (a₀ * c₃), abs_nonneg (a₀ * c₃)]
  nlinarith

end ConformalDimension.Radial.PB11
