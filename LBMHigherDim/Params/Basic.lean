import LBMHigherDim.Prototype.Params

/-!
# The parameters (blueprint L0, Definition L0.1, Lemma L0.2; L2, Lemma L2.2)

`Q = coupling d γ = d/γ + γ/2`, `α = alpha d γ = Q − √(Q² − 4)`, `α_c = alphaC d = √(2d) − √(2d − 4)`,
`Q_α = gmcQ d α = d/α + α/2`. Proved here (block PAR; the pattern is GMCTilings' `InRange` proofs, `Prototype/Params.lean`):

* Lemma L0.2(a): `√(2d) < Q`, `2 ≤ √(2d)`, `0 < α < α_c ≤ 2`, `αQ = 2 + α²/2`, `κ_α = α(Q − √(2d)) > 0`, `a_α > d − 2`,
  `α = γ` for `d = 2`, `α² < 2` for `d ≥ 3`;
* Lemma L0.2(b): `Q ≤ Q_α`, with equality iff `d = 2`; `αQ_α = d + α²/2`;
* Lemma L0.2(c): `alpha_surj'` (every `α ∈ (0, α_c)` is `alpha d γ` of a subcritical `γ`), the explicit inverse, injectivity
  and strict monotonicity of `γ ↦ α(d, γ)` on `(0, √(2d))`.

Primed names are the prototype statements of `Prototype/Params.lean` verbatim (the unprimed names are the prototype `sorry`s).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LBMHigherDim

open GMCTilings

/-! ### Elementary facts about `α_c` -/

theorem two_le_sqrt_two_mul {d : ℕ} (hd : 2 ≤ d) : 2 ≤ Real.sqrt (2 * d) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact Real.le_sqrt_of_sq_le (by nlinarith)

/-- `(√(2d) − √(2d−4))(√(2d) + √(2d−4)) = 4`. -/
theorem alphaC_mul {d : ℕ} (hd : 2 ≤ d) :
    alphaC d * (Real.sqrt (2 * d) + Real.sqrt (2 * d - 4)) = 4 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have e1 : Real.sqrt (2 * d) ^ 2 = 2 * d := Real.sq_sqrt (by linarith)
  have e2 : Real.sqrt (2 * d - 4) ^ 2 = 2 * d - 4 := Real.sq_sqrt (by linarith)
  unfold alphaC
  nlinarith

theorem alphaC_pos {d : ℕ} (hd : 2 ≤ d) : 0 < alphaC d := by
  have h := alphaC_mul hd
  have h1 := two_le_sqrt_two_mul hd
  have h2 := Real.sqrt_nonneg (2 * (d : ℝ) - 4)
  by_contra hc
  push Not at hc
  nlinarith

theorem alphaC_le_two {d : ℕ} (hd : 2 ≤ d) : alphaC d ≤ 2 := by
  have h := alphaC_mul hd
  have h1 := two_le_sqrt_two_mul hd
  have h2 := Real.sqrt_nonneg (2 * (d : ℝ) - 4)
  have hp := alphaC_pos hd
  nlinarith

/-- `2/α_c + α_c/2 = √(2d)`. -/
theorem two_div_alphaC_add {d : ℕ} (hd : 2 ≤ d) : 2 / alphaC d + alphaC d / 2 = Real.sqrt (2 * d) := by
  have h := alphaC_mul hd
  have hp := (alphaC_pos hd).ne'
  have e : 2 / alphaC d = (Real.sqrt (2 * d) + Real.sqrt (2 * d - 4)) / 2 := by
    field_simp
    linarith
  rw [e]
  unfold alphaC
  ring

namespace Subcritical

variable {d : ℕ} {γ : ℝ} (h : Subcritical d γ)

include h

theorem two_le_real : (2 : ℝ) ≤ d := by exact_mod_cast h.two_le

theorem sq_lt : γ ^ 2 < 2 * d := by
  have h0 := h.pos
  have h1 := h.lt
  have e : Real.sqrt (2 * d) ^ 2 = 2 * d := Real.sq_sqrt (by linarith [h.two_le_real])
  nlinarith [Real.sqrt_nonneg (2 * (d : ℝ))]

/-- `Q − √(2d) = (γ − √(2d))² / (2γ)`. -/
theorem coupling_sub_sqrt :
    coupling d γ - Real.sqrt (2 * d) = (γ - Real.sqrt (2 * d)) ^ 2 / (2 * γ) := by
  have h0 := h.pos.ne'
  set s := Real.sqrt (2 * d) with hs
  have e : s ^ 2 = 2 * d := Real.sq_sqrt (by linarith [h.two_le_real])
  rw [eq_div_iff (by positivity)]
  have : (coupling d γ - s) * (2 * γ) = 2 * d + γ ^ 2 - 2 * γ * s := by
    unfold coupling; field_simp
  rw [this]
  nlinarith

/-- Lemma L0.2(a): `Q > √(2d)` (prototype `Subcritical.sqrt_lt_coupling`). -/
theorem sqrt_lt_coupling' : Real.sqrt (2 * d) < coupling d γ := by
  have e := h.coupling_sub_sqrt
  have hne : γ - Real.sqrt (2 * d) ≠ 0 := sub_ne_zero.2 h.lt.ne
  have : 0 < (γ - Real.sqrt (2 * d)) ^ 2 / (2 * γ) := div_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))) (by linarith [h.pos])
  linarith

theorem coupling_gt_two : 2 < coupling d γ := by
  have := h.sqrt_lt_coupling'
  have := two_le_sqrt_two_mul h.two_le
  linarith

theorem sq_sub_four_pos : 0 < coupling d γ ^ 2 - 4 := by nlinarith [h.coupling_gt_two]

theorem sqrt_lt_coupling_sq : Real.sqrt (coupling d γ ^ 2 - 4) < coupling d γ := by
  have hQ := h.coupling_gt_two
  rw [Real.sqrt_lt' (by linarith)]
  linarith

theorem alpha_pos : 0 < alpha d γ := by
  unfold alpha; linarith [h.sqrt_lt_coupling_sq]

/-- Lemma L0.2(a), B–G (2.8): `αQ − α²/2 = 2`. -/
theorem alpha_identity : alpha d γ * coupling d γ - alpha d γ ^ 2 / 2 = 2 := by
  have hs : Real.sqrt (coupling d γ ^ 2 - 4) ^ 2 = coupling d γ ^ 2 - 4 :=
    Real.sq_sqrt h.sq_sub_four_pos.le
  unfold alpha
  nlinarith

/-- Lemma L0.2(a), B–G (2.8): `αQ = 2 + α²/2` (prototype `Subcritical.alpha_mul_coupling`). -/
theorem alpha_mul_coupling' : alpha d γ * coupling d γ = 2 + alpha d γ ^ 2 / 2 := by
  linarith [h.alpha_identity]

/-- `α (Q + √(Q² − 4)) = 4`. -/
theorem alpha_mul_add : alpha d γ * (coupling d γ + Real.sqrt (coupling d γ ^ 2 - 4)) = 4 := by
  have hs : Real.sqrt (coupling d γ ^ 2 - 4) ^ 2 = coupling d γ ^ 2 - 4 :=
    Real.sq_sqrt h.sq_sub_four_pos.le
  unfold alpha
  nlinarith

/-- Lemma L0.2(a): `α < α_c`. -/
theorem alpha_lt_alphaC : alpha d γ < alphaC d := by
  have hd := h.two_le_real
  have hQ := h.sqrt_lt_coupling'
  have h4 : Real.sqrt (2 * d - 4) < Real.sqrt (coupling d γ ^ 2 - 4) := by
    apply Real.sqrt_lt_sqrt (by linarith)
    have h2 := two_le_sqrt_two_mul h.two_le
    have e : Real.sqrt (2 * d) ^ 2 = 2 * d := Real.sq_sqrt (by linarith)
    nlinarith
  have h1 := h.alpha_mul_add
  have h2 := alphaC_mul h.two_le
  have hα := h.alpha_pos
  have hc := alphaC_pos h.two_le
  have hs : 0 ≤ Real.sqrt (2 * (d : ℝ) - 4) := Real.sqrt_nonneg _
  have hs2 := two_le_sqrt_two_mul h.two_le
  -- `α (Q + √(Q²−4)) = 4 = α_c (√(2d) + √(2d−4))` and the second bracket is smaller
  by_contra hcon
  push Not at hcon
  nlinarith [mul_le_mul_of_nonneg_right hcon (by linarith : (0 : ℝ) ≤ Real.sqrt (2 * d) + Real.sqrt (2 * d - 4))]

/-- Lemma L0.2(a): `0 < α < α_c` (prototype `Subcritical.alpha_mem`). -/
theorem alpha_mem' : alpha d γ ∈ Set.Ioo 0 (alphaC d) := ⟨h.alpha_pos, h.alpha_lt_alphaC⟩

theorem alpha_lt_two : alpha d γ < 2 := h.alpha_lt_alphaC.trans_le (alphaC_le_two h.two_le)

/-- Lemma L0.2(a): `Q = 2/α + α/2`. -/
theorem coupling_eq : coupling d γ = 2 / alpha d γ + alpha d γ / 2 := by
  have hα := h.alpha_pos.ne'
  have := h.alpha_mul_coupling'
  field_simp
  linarith

/-- Lemma L0.2(a): `κ_α = 2 + α²/2 − √(2d) α = α (Q − √(2d)) > 0`. -/
theorem kappaAlpha_eq :
    2 + alpha d γ ^ 2 / 2 - Real.sqrt (2 * d) * alpha d γ = alpha d γ * (coupling d γ - Real.sqrt (2 * d)) := by
  have := h.alpha_mul_coupling'
  linarith

theorem kappaAlpha_pos : 0 < 2 + alpha d γ ^ 2 / 2 - Real.sqrt (2 * d) * alpha d γ := by
  rw [h.kappaAlpha_eq]
  exact mul_pos h.alpha_pos (sub_pos.2 h.sqrt_lt_coupling')

/-- Lemma L0.2(a): `a_α = d + α²/2 − √(2d) α > d − 2`. -/
theorem sub_two_lt_aAlpha : (d : ℝ) - 2 < d + alpha d γ ^ 2 / 2 - Real.sqrt (2 * d) * alpha d γ := by
  linarith [h.kappaAlpha_pos]

/-- Lemma L0.2(a): for `d = 2`, `α = γ` (prototype `Subcritical.alpha_eq_of_two`). -/
theorem alpha_eq_of_two' (hd : d = 2) : alpha d γ = γ := by
  subst hd
  have h0 := h.pos
  have hsq := h.sq_lt
  push_cast at hsq
  have hlt : γ / 2 < 2 / γ := by
    rw [div_lt_div_iff₀ (by norm_num) h0]; nlinarith
  have hQ : coupling 2 γ = 2 / γ + γ / 2 := by unfold coupling; push_cast; ring
  have e : coupling 2 γ ^ 2 - 4 = (2 / γ - γ / 2) ^ 2 := by
    rw [hQ]; field_simp; ring
  unfold alpha
  rw [e, Real.sqrt_sq (by linarith), hQ]
  ring

/-- Lemma L0.2(a): for `d ≥ 3`, `α² < 2 ≤ d` (indeed `α < α_c(3) = √6 − √2`). -/
theorem alpha_sq_lt_two (hd : 3 ≤ d) : alpha d γ ^ 2 < 2 := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hc := h.alpha_lt_alphaC
  have hα := h.alpha_pos
  have hm := alphaC_mul h.two_le
  have hs1 : Real.sqrt 6 ≤ Real.sqrt (2 * d) := Real.sqrt_le_sqrt (by linarith)
  have hs2 : Real.sqrt 2 ≤ Real.sqrt (2 * d - 4) := Real.sqrt_le_sqrt (by linarith)
  have e6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have e2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h6 : (2.4 : ℝ) ≤ Real.sqrt 6 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : (1.4 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  -- `α_c ≤ 4 / (√6 + √2) ≤ 4 / 3.8 < √2`
  have hcpos := alphaC_pos h.two_le
  have hb : alphaC d * 3.8 ≤ 4 := by nlinarith
  nlinarith

/-- Lemma L0.2(b): `αQ_α = d + α²/2`. -/
theorem alpha_mul_gmcQ : alpha d γ * gmcQ d (alpha d γ) = d + alpha d γ ^ 2 / 2 := by
  have hα := h.alpha_pos.ne'
  unfold gmcQ
  field_simp

/-- Lemma L0.2(b): `Q_α − Q = (d − 2)/α`. -/
theorem gmcQ_sub_coupling : gmcQ d (alpha d γ) - coupling d γ = ((d : ℝ) - 2) / alpha d γ := by
  have hα := h.alpha_pos.ne'
  rw [h.coupling_eq]
  unfold gmcQ
  field_simp
  ring

/-- Lemma L0.2(b): `Q ≤ Q_α`. -/
theorem coupling_le_gmcQ : coupling d γ ≤ gmcQ d (alpha d γ) := by
  have := h.gmcQ_sub_coupling
  have : 0 ≤ ((d : ℝ) - 2) / alpha d γ := div_nonneg (by linarith [h.two_le_real]) h.alpha_pos.le
  linarith

/-- Lemma L0.2(b): `Q_α = Q` iff `d = 2`. -/
theorem gmcQ_eq_coupling_iff : gmcQ d (alpha d γ) = coupling d γ ↔ d = 2 := by
  have e := h.gmcQ_sub_coupling
  have hα := h.alpha_pos
  constructor
  · intro heq
    have : ((d : ℝ) - 2) / alpha d γ = 0 := by linarith
    rcases div_eq_zero_iff.1 this with h1 | h1
    · exact_mod_cast (show (d : ℝ) = 2 by linarith)
    · exact absurd h1 hα.ne'
  · intro hd
    subst hd
    have : ((((2 : ℕ) : ℝ)) - 2) / alpha 2 γ = 0 := by norm_num
    linarith

end Subcritical

/-! ### Lemma L0.2(c): `γ ↦ α(d, γ)` is a bijection of `(0, √(2d))` onto `(0, α_c)` -/

/-- The inverse map `α ↦ Q − √(Q² − 2d)` with `Q = 2/α + α/2` (Lemma L0.2(c)). -/
noncomputable def gammaOfAlpha (d : ℕ) (α : ℝ) : ℝ :=
  (2 / α + α / 2) - Real.sqrt ((2 / α + α / 2) ^ 2 - 2 * d)

/-- For `0 < α < α_c`: `2/α + α/2 > √(2d)`. -/
theorem sqrt_lt_two_div_add {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα : α ∈ Set.Ioo 0 (alphaC d)) :
    Real.sqrt (2 * d) < 2 / α + α / 2 := by
  obtain ⟨h0, h1⟩ := hα
  have hc := alphaC_pos hd
  have hc2 := alphaC_le_two hd
  rw [← two_div_alphaC_add hd]
  -- `x ↦ 2/x + x/2` is strictly decreasing on `(0, 2]`
  have key : 2 / alphaC d + alphaC d / 2 - (2 / α + α / 2) = (alphaC d - α) * (α * alphaC d - 4) / (2 * α * alphaC d) := by
    field_simp
    ring
  have hneg : (alphaC d - α) * (α * alphaC d - 4) / (2 * α * alphaC d) < 0 := by
    apply div_neg_of_neg_of_pos
    · apply mul_neg_of_pos_of_neg (by linarith)
      nlinarith
    · positivity
  linarith

/-- Lemma L0.2(c): the inverse map lands in the subcritical range and inverts `alpha`. -/
theorem subcritical_gammaOfAlpha {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα : α ∈ Set.Ioo 0 (alphaC d)) :
    Subcritical d (gammaOfAlpha d α) ∧ coupling d (gammaOfAlpha d α) = 2 / α + α / 2 ∧
      alpha d (gammaOfAlpha d α) = α := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨h0, h1⟩ := hα
  set Q := 2 / α + α / 2 with hQ
  have hQs : Real.sqrt (2 * d) < Q := sqrt_lt_two_div_add hd ⟨h0, h1⟩
  have hs2 := two_le_sqrt_two_mul hd
  have e2d : Real.sqrt (2 * d) ^ 2 = 2 * d := Real.sq_sqrt (by linarith)
  have hpos : 0 < Q ^ 2 - 2 * d := by nlinarith
  have eQ : Real.sqrt (Q ^ 2 - 2 * d) ^ 2 = Q ^ 2 - 2 * d := Real.sq_sqrt hpos.le
  have hsq0 : 0 ≤ Real.sqrt (Q ^ 2 - 2 * d) := Real.sqrt_nonneg _
  have hsqQ : Real.sqrt (Q ^ 2 - 2 * d) < Q := by
    rw [Real.sqrt_lt' (by linarith)]; nlinarith
  set γ := gammaOfAlpha d α with hγ
  have hγe : γ = Q - Real.sqrt (Q ^ 2 - 2 * d) := rfl
  have hγ0 : 0 < γ := by rw [hγe]; linarith
  -- `γ < √(2d)`: `(Q − √(2d))² < (Q − √(2d))(Q + √(2d)) = Q² − 2d`
  have hγlt : γ < Real.sqrt (2 * d) := by
    rw [hγe]
    have : Q - Real.sqrt (2 * d) < Real.sqrt (Q ^ 2 - 2 * d) := by
      apply Real.lt_sqrt_of_sq_lt
      nlinarith
    linarith
  -- `γ² − 2Qγ + 2d = 0`
  have hroot : γ ^ 2 - 2 * Q * γ + 2 * d = 0 := by rw [hγe]; nlinarith
  have hcoup : coupling d γ = Q := by
    unfold coupling
    field_simp
    nlinarith
  refine ⟨⟨hd, hγ0, hγlt⟩, hcoup, ?_⟩
  have hc2 := alphaC_le_two hd
  have hlt : α / 2 < 2 / α := by
    rw [div_lt_div_iff₀ (by norm_num) h0]; nlinarith
  have e : Q ^ 2 - 4 = (2 / α - α / 2) ^ 2 := by
    rw [hQ]; field_simp; ring
  unfold alpha
  rw [hcoup, e, Real.sqrt_sq (by linarith), hQ]
  ring

/-- Lemma L0.2(c): every `α ∈ (0, α_c)` is `alpha d γ` for a subcritical `γ` (prototype `alpha_surj`). -/
theorem alpha_surj' {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα : α ∈ Set.Ioo 0 (alphaC d)) :
    ∃ γ, Subcritical d γ ∧ GMCTilings.alpha d γ = α :=
  ⟨gammaOfAlpha d α, (subcritical_gammaOfAlpha hd hα).1, (subcritical_gammaOfAlpha hd hα).2.2⟩

/-- Lemma L0.2(c): on the subcritical range, `γ ↦ Q` is strictly decreasing. -/
theorem coupling_lt_coupling {d : ℕ} {γ γ' : ℝ} (h : Subcritical d γ) (h' : Subcritical d γ') (hlt : γ < γ') :
    coupling d γ' < coupling d γ := by
  have hd := h.two_le_real
  have h0 := h.pos
  have h0' := h'.pos
  have hs := h'.sq_lt
  have hs' := h.sq_lt
  -- `Q(γ) − Q(γ') = (γ' − γ)(2d − γγ')/(2γγ')` and `γγ' < 2d`
  have key : coupling d γ - coupling d γ' = (γ' - γ) * (2 * d - γ * γ') / (2 * γ * γ') := by
    unfold coupling
    field_simp
    ring
  have hprod : γ * γ' < 2 * d := by nlinarith
  have : 0 < (γ' - γ) * (2 * d - γ * γ') / (2 * γ * γ') :=
    div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
  linarith

/-- Lemma L0.2(c): `γ ↦ α(d, γ)` is strictly increasing on the subcritical range. -/
theorem alpha_lt_alpha {d : ℕ} {γ γ' : ℝ} (h : Subcritical d γ) (h' : Subcritical d γ') (hlt : γ < γ') :
    alpha d γ < alpha d γ' := by
  have hQ := coupling_lt_coupling h h' hlt
  have e := h.coupling_eq
  have e' := h'.coupling_eq
  have ha := h.alpha_pos
  have ha' := h'.alpha_pos
  have hb := h.alpha_lt_two
  have hb' := h'.alpha_lt_two
  -- `x ↦ 2/x + x/2` is strictly decreasing on `(0, 2)`
  by_contra hcon
  push Not at hcon
  have key : (2 / alpha d γ' + alpha d γ' / 2) - (2 / alpha d γ + alpha d γ / 2) =
      (alpha d γ - alpha d γ') * (4 - alpha d γ * alpha d γ') / (2 * alpha d γ * alpha d γ') := by
    field_simp
    ring
  have : 0 ≤ (alpha d γ - alpha d γ') * (4 - alpha d γ * alpha d γ') / (2 * alpha d γ * alpha d γ') :=
    div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by positivity)
  linarith

/-- Lemma L0.2(c): `γ ↦ α(d, γ)` is injective on the subcritical range. -/
theorem alpha_injOn {d : ℕ} {γ γ' : ℝ} (h : Subcritical d γ) (h' : Subcritical d γ')
    (he : alpha d γ = alpha d γ') : γ = γ' := by
  rcases lt_trichotomy γ γ' with hl | hl | hl
  · exact absurd he (alpha_lt_alpha h h' hl).ne
  · exact hl
  · exact absurd he.symm (alpha_lt_alpha h' h hl).ne

end LBMHigherDim
