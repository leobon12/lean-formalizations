import Mathlib.Tactic

/-!
# SV-21.12 and SV-21.16: the one-sided counting constants

Theorem 13.46, paper p. 97, text lines 5101–5106 and 5119–5125.
These are the numerical consequences of the displayed geometric ledgers.
They do not supply the hybrid-curve restoration that proves those ledgers.
The survivor constant is exactly the blueprint's `Cg/(4A*)`.
-/

set_option autoImplicit false
namespace PositiveQMetric

/-- SV-21.12's explicit positive surviving and active fractions. -/
theorem s21_survival_fractions {C g A ε₀ δ q : ℝ} {k m active : ℕ}
    (hC : 0 < C) (hg : 0 < g) (hA : C * g ≤ A)
    (hε₀ : ε₀ < C * g / 16) (hk : 1 ≤ k) (hm : m ≤ k) (ha : active ≤ m)
    (herror : δ / q ≤ C * g / 4)
    (hledger : C * g * (k : ℝ) - δ / q ≤
      2 * A * active + 2 * ε₀ * ((m : ℝ) - active)) :
    let κ : ℝ := C * g / (4 * A)
    0 < κ ∧ κ ≤ 1 / 4 ∧ κ * k ≤ m ∧ κ * m ≤ active := by
  have hCg : 0 < C * g := mul_pos hC hg
  have hApos : 0 < A := hCg.trans_le hA
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm' : (m : ℝ) ≤ k := by exact_mod_cast hm
  have ha' : (active : ℝ) ≤ m := by exact_mod_cast ha
  have ha0 : 0 ≤ (active : ℝ) := Nat.cast_nonneg _
  have hdiff : 0 ≤ (m : ℝ) - active := sub_nonneg.mpr ha'
  have hinactive : 2 * ε₀ * ((m : ℝ) - active) ≤ C * g / 8 * k := by
    calc
      _ ≤ 2 * (C * g / 16) * ((m : ℝ) - active) := by gcongr
      _ ≤ _ := by
        have hn : 0 ≤ (k : ℝ) - (m - active) := by linarith
        nlinarith [mul_nonneg hCg.le hn]
  have hactive : C * g / 4 * (k : ℝ) ≤ A * active := by
    have h := mul_nonneg hCg.le (sub_nonneg.mpr hk1)
    nlinarith
  have hfrac : C * g / (4 * A) * (k : ℝ) ≤ active := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 4 * A)]
    nlinarith
  refine ⟨div_pos hCg (by positivity), ?_, hfrac.trans ha', ?_⟩
  · rw [div_le_iff₀ (by positivity : 0 < 4 * A)]
    nlinarith
  · exact (mul_le_mul_of_nonneg_left hm' (by positivity)).trans hfrac

/-- SV-21.16's active-universe estimate after dividing the proved hybrid
ledger. The extra `k` accounts for labels in the fixed target output. -/
theorem s21_active_universe_bound {C c₁ b A n q S δ : ℝ} {k : ℕ}
    (hc : c₁ < C) (hb : 0 < b) (_hA : 0 ≤ A) (hq : 0 < q) (hS : 0 < S)
    (hk : 1 ≤ k) (herror : δ / q ≤ 1)
    (hledger : ((C - c₁) * b / 5) * n * q * S ≤
      2 * A * k * q * S + δ * S) :
    n + k ≤ (1 + 5 * (2 * A + 1) / ((C - c₁) * b)) * k := by
  have hden : 0 < (C - c₁) * b := mul_pos (sub_pos.mpr hc) hb
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hδ : δ ≤ q := (div_le_one hq).mp herror
  have hdivS : ((C - c₁) * b / 5) * n * q ≤ 2 * A * k * q + δ := by
    exact (mul_le_mul_iff_left₀ hS).mp (by nlinarith [hledger])
  have hdivq : ((C - c₁) * b / 5) * n ≤ 2 * A * k + 1 := by
    exact (mul_le_mul_iff_left₀ hq).mp (by nlinarith)
  have hn : n ≤ 5 * (2 * A + 1) / ((C - c₁) * b) * k := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hden]
    nlinarith
  nlinarith

end PositiveQMetric

#print axioms PositiveQMetric.s21_survival_fractions
#print axioms PositiveQMetric.s21_active_universe_bound
