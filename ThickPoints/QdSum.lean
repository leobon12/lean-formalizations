import ThickPoints.QdDefs

/-!
# Step M5: sums with small balls

`E e^{-β(X-δN)}` with `δ = 1/(2β)` is at most `½(t E e^{-2βX} + t^{-1} E e^N)` for every `t > 0`, and `E e^{-2βX} ≤ B x + e^{-2βx}` for every `x > 0`; both are made small by the choice of `t`, `x`, `β`. Then Markov.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ThickPoints.Qd

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- `E e^{-bX} ≤ P(X ≤ x) + e^{-bx}` for `X ≥ 0`. -/
theorem lintegral_exp_neg_le {X : Ω → ℝ} (hX : Measurable X) (h0 : ∀ ω, 0 ≤ X ω) {b x : ℝ} (hb : 0 ≤ b) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-(b * X ω))) ∂P ≤ ENNReal.ofReal (P.real {ω | X ω ≤ x} + Real.exp (-(b * x))) := by
  have hs : MeasurableSet {ω | X ω ≤ x} := measurableSet_le hX measurable_const
  calc _ ≤ ∫⁻ ω, ({ω | X ω ≤ x}.indicator 1 ω + ENNReal.ofReal (Real.exp (-(b * x)))) ∂P := by
        refine lintegral_mono fun ω => ?_
        by_cases h : X ω ≤ x
        · rw [Set.indicator_of_mem (by exact h), Pi.one_apply]
          refine le_add_right (ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 ?_))
          have := mul_nonneg hb (h0 ω); linarith
        · refine le_add_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_)))
          exact mul_le_mul_of_nonneg_left (not_le.1 h).le hb
    _ = _ := by
        rw [lintegral_add_right _ measurable_const, lintegral_indicator_one hs, lintegral_const, measure_univ, mul_one,
          ENNReal.ofReal_add measureReal_nonneg (Real.exp_pos _).le, ofReal_measureReal]

omit [IsProbabilityMeasure P] in
/-- Markov's inequality for a sum of independent variables, the exponential moments all `≤ κ`. -/
theorem measure_sum_le {ι : Type*} [Fintype ι] {Y : ι → Ω → ℝ} (hY : ∀ l, Measurable (Y l)) (hi : iIndepFun Y P) {β κ : ℝ} (hβ : 0 ≤ β) (hκ : 0 ≤ κ)
    (h : ∀ l, ∫⁻ ω, ENNReal.ofReal (Real.exp (-(β * Y l ω))) ∂P ≤ ENNReal.ofReal κ) (z : ℝ) :
    P.real {ω | ∑ l, Y l ω ≤ z} ≤ Real.exp (β * z) * κ ^ Fintype.card ι := by
  have hm : ∀ l, Measurable fun ω => ENNReal.ofReal (Real.exp (-(β * Y l ω))) := fun l => by have := hY l; fun_prop
  have hprod : ∫⁻ ω, ∏ l, ENNReal.ofReal (Real.exp (-(β * Y l ω))) ∂P ≤ ENNReal.ofReal (κ ^ Fintype.card ι) := by
    have hi' : iIndepFun (fun l ω => ENNReal.ofReal (Real.exp (-(β * Y l ω)))) P :=
      hi.comp (fun _ y => ENNReal.ofReal (Real.exp (-(β * y)))) fun _ => by fun_prop
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hi' hm, ENNReal.ofReal_pow hκ]
    exact (Finset.prod_le_prod fun l _ => h l).trans (by rw [Finset.prod_const, Finset.card_univ])
  have key : P {ω | ∑ l, Y l ω ≤ z} ≤ ENNReal.ofReal (Real.exp (β * z) * κ ^ Fintype.card ι) := by
    calc P {ω | ∑ l, Y l ω ≤ z} = ∫⁻ ω, {ω | ∑ l, Y l ω ≤ z}.indicator 1 ω ∂P :=
          (lintegral_indicator_one (measurableSet_le (Finset.measurable_sum _ fun l _ => hY l) measurable_const)).symm
      _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (β * z)) * ∏ l, ENNReal.ofReal (Real.exp (-(β * Y l ω))) ∂P := by
          refine lintegral_mono fun ω => ?_
          by_cases hω : ∑ l, Y l ω ≤ z
          · rw [Set.indicator_of_mem (by exact hω), Pi.one_apply, ← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum,
              ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, Finset.sum_neg_distrib, ← Finset.mul_sum]
            refine ENNReal.one_le_ofReal.2 (Real.one_le_exp ?_)
            have := mul_le_mul_of_nonneg_left hω hβ; linarith
          · rw [Set.indicator_of_notMem (by exact hω)]; exact zero_le
      _ ≤ _ := by
          rw [lintegral_const_mul _ (Finset.measurable_prod _ fun l _ => hm l), ENNReal.ofReal_mul (Real.exp_pos _).le]
          gcongr
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) key

/-- **M5 for every finite index set, in every universe, and for every smaller `δ`.** -/
theorem sum_small_balls (B Γ : ℝ) (hB : 0 < B) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] (X N : ι → Ω → ℝ),
      (∀ l, Measurable (X l)) → (∀ l, Measurable (N l)) → (∀ l ω, 0 ≤ X l ω) → (∀ l ω, 0 ≤ N l ω) → iIndepFun (fun l ω => (X l ω, N l ω)) P →
      (∀ l x, 0 < x → P.real {ω | X l ω ≤ x} ≤ B * x) → (∀ l, ∫⁻ ω, ENNReal.ofReal (Real.exp (N l ω)) ∂P ≤ ENNReal.ofReal B) →
      ∀ δ' ≤ δ, P.real {ω | ∑ l, (X l ω - δ' * N l ω) ≤ c * Fintype.card ι} ≤ Real.exp (-Γ * Fintype.card ι) := by
  set κ : ℝ := Real.exp (-Γ - 1) with hκ
  have hκ0 : 0 < κ := Real.exp_pos _
  set η : ℝ := κ ^ 2 / B with hη
  have hη0 : 0 < η := by positivity
  set x : ℝ := η / (2 * B) with hx
  have hx0 : 0 < x := by positivity
  set β : ℝ := max 1 (-Real.log (η / 2) / (2 * x)) with hβ
  have hβ0 : 0 < β := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hexp : Real.exp (-(2 * β * x)) ≤ η / 2 := by
    rw [← Real.le_log_iff_exp_le (by positivity)]
    have := (div_le_iff₀ (by positivity)).1 (le_max_right 1 (-Real.log (η / 2) / (2 * x)))
    rw [← hβ] at this; linarith
  refine ⟨1 / β, 1 / (2 * β), by positivity, by positivity, ?_⟩
  intro Ω _ P _ ι _ X N hX hN hX0 hN0 hi hball hmom δ' hδ'
  have hone : ∀ l, ∫⁻ ω, ENNReal.ofReal (Real.exp (-(β * (X l ω - δ' * N l ω)))) ∂P ≤ ENNReal.ofReal κ := by
    intro l
    have h1 : ∫⁻ ω, ENNReal.ofReal (Real.exp (-(2 * β * X l ω))) ∂P ≤ ENNReal.ofReal η := by
      refine (lintegral_exp_neg_le (x := x) (hX l) (hX0 l) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
      have h2 : B * x = η / 2 := by rw [hx]; field_simp
      linarith [hball l x hx0]
    have hpt : ∀ ω, Real.exp (-(β * (X l ω - δ' * N l ω))) ≤ B / κ / 2 * Real.exp (-(2 * β * X l ω)) + κ / B / 2 * Real.exp (N l ω) := by
      intro ω
      have e1 : Real.exp (-(β * (X l ω - δ' * N l ω))) ≤ Real.exp (-(β * X l ω)) * Real.exp (N l ω / 2) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
        have h3 : δ' * N l ω ≤ 1 / (2 * β) * N l ω := mul_le_mul_of_nonneg_right hδ' (hN0 l ω)
        have h4 : β * (1 / (2 * β) * N l ω) = N l ω / 2 := by field_simp
        have := mul_le_mul_of_nonneg_left h3 hβ0.le
        linarith
      have e2 : Real.exp (-(2 * β * X l ω)) = Real.exp (-(β * X l ω)) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have e3 : Real.exp (N l ω) = Real.exp (N l ω / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [e2, e3]
      refine e1.trans ?_
      set p := Real.exp (-(β * X l ω)); set q := Real.exp (N l ω / 2)
      have : B / κ / 2 * p ^ 2 + κ / B / 2 * q ^ 2 - p * q = (B * p - κ * q) ^ 2 / (2 * κ * B) := by field_simp; ring
      have h5 : 0 ≤ (B * p - κ * q) ^ 2 / (2 * κ * B) := by positivity
      linarith
    have mX := hX l
    have mN := hN l
    calc _ ≤ ∫⁻ ω, (ENNReal.ofReal (B / κ / 2) * ENNReal.ofReal (Real.exp (-(2 * β * X l ω))) + ENNReal.ofReal (κ / B / 2) * ENNReal.ofReal (Real.exp (N l ω))) ∂P := by
          refine lintegral_mono fun ω => (ENNReal.ofReal_le_ofReal (hpt ω)).trans ?_
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (B / κ / 2) * ENNReal.ofReal η + ENNReal.ofReal (κ / B / 2) * ENNReal.ofReal B := by
          rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop)]
          gcongr
          exact hmom l
      _ = ENNReal.ofReal κ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; rw [hη]; field_simp; ring
  have hY : ∀ l, Measurable fun ω => X l ω - δ' * N l ω := fun l => (hX l).sub ((hN l).const_mul _)
  have hi' : iIndepFun (fun l ω => X l ω - δ' * N l ω) P := hi.comp (fun _ p => p.1 - δ' * p.2) fun _ => by fun_prop
  refine (measure_sum_le hY hi' hβ0.le hκ0.le hone _).trans (le_of_eq ?_)
  rw [hκ, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1; field_simp; ring

/-- **M5.** -/
theorem main_M5 : StM5 := by
  intro B Γ hB _
  obtain ⟨c, δ, hc, hδ, h⟩ := sum_small_balls B Γ hB
  refine ⟨c, δ, hc, hδ, fun {Ω} _ P _ r X N hX hN hX0 hN0 hi hb hm => ?_⟩
  have := h P X N hX hN hX0 hN0 hi (fun l x hx => ENNReal.toReal_le_of_le_ofReal (by positivity) (hb l x hx)) hm δ le_rfl
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (by simpa using this)

end ThickPoints.Qd
