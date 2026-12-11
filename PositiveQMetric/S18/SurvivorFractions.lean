import Mathlib.Tactic

/-!
# SV-18.18: the two positive fractions forced by restoration

Proposition 13.31, display (13.28), paper text lines 4437–4448. This is the
ordered-field consequence of the restoration ledger, with integer survivor and
active counts. The geometric ledger itself is the separate obligation SV-18.17
and Proposition 13.19; it is not proved by this numerical lemma.
-/

set_option autoImplicit false
namespace PositiveQMetric

/-- SV-18.18: the restoration inequality forces both a positive survivor
fraction and a positive active fraction, with the same conservative constant. -/
theorem survivor_active_fractions {C g H Arest inactive δ q : ℝ} {k m active : ℕ}
    (hC : 0 < C) (hg : 0 < g) (hH : 1 ≤ H)
    (hrest : Arest ≤ H) (hinactiveH : inactive ≤ H)
    (hinactive : inactive < C * g / 16)
    (hk : 1 ≤ k) (hm : m ≤ k) (ha : active ≤ m)
    (herror : δ / q ≤ C * g / 4)
    (hledger : C * g * (k : ℝ) - δ / q ≤
      2 * Arest * active + 2 * inactive * ((m : ℝ) - active)) :
    let κ : ℝ := min (1 / 2) (C * g / (8 * H))
    0 < κ ∧ κ * k ≤ m ∧ κ * m ≤ active := by
  have hCg : 0 < C * g := mul_pos hC hg
  have hH0 : 0 < H := lt_of_lt_of_le zero_lt_one hH
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm' : (m : ℝ) ≤ k := by exact_mod_cast hm
  have ha' : (active : ℝ) ≤ m := by exact_mod_cast ha
  have hma : 0 ≤ (m : ℝ) - active := sub_nonneg.mpr ha'
  have hlower : 3 * (C * g) * (k : ℝ) / 4 ≤
      2 * Arest * active + 2 * inactive * ((m : ℝ) - active) := by
    nlinarith [mul_nonneg hCg.le (sub_nonneg.mpr hk1)]
  have hupper : 2 * Arest * active + 2 * inactive * ((m : ℝ) - active) ≤
      2 * H * m := by
    calc
      _ ≤ 2 * H * active + 2 * H * ((m : ℝ) - active) := by
        gcongr
      _ = _ := by ring
  have hupperActive : 2 * Arest * active + 2 * inactive * ((m : ℝ) - active) ≤
      2 * H * active + (C * g / 8) * k := by
    calc
      _ ≤ 2 * H * active + 2 * (C * g / 16) * ((m : ℝ) - active) := by
        gcongr
      _ ≤ 2 * H * active + (C * g / 8) * k := by
        nlinarith [mul_nonneg hCg.le (by linarith : 0 ≤ (k : ℝ) - (m - active))]
  have hmass : C * g / (8 * H) * (k : ℝ) ≤ m := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < 8 * H)).mpr
    nlinarith [hlower.trans hupper, mul_nonneg hCg.le (Nat.cast_nonneg k)]
  have hactive : C * g / (8 * H) * (m : ℝ) ≤ active := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < 8 * H)).mpr
    nlinarith [hlower.trans hupperActive, mul_nonneg hCg.le (sub_nonneg.mpr hm'),
      mul_nonneg hCg.le (Nat.cast_nonneg k)]
  dsimp
  refine ⟨lt_min (by norm_num) (div_pos hCg (by positivity)), ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg k)).trans hmass
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg m)).trans hactive

end PositiveQMetric

#print axioms PositiveQMetric.survivor_active_fractions
