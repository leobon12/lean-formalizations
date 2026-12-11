import Mathlib

/-!
# Identification of a Stieltjes integral by its increments

`IncrementBound g F L`: on every interval `[a, b]`, `L(b) - L(a) = g(a) (F(b) - F(a))` up to the oscillation of `g` on `[a, b]` times
`F(b) - F(a)`. If `g` is continuous and `F` nondecreasing, two functions with this property have the same increments
(`eq_of_incrementBound`): this is the uniqueness of `∫_0^· g dF`. It replaces weak convergence of Stieltjes measures in the proof of
T5 Lemma 6.F(d) (`LBMOccupation.lean`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology
open scoped NNReal

namespace GMCTilings.Environment

/-- The increments of `L` are `g dF` up to the oscillation of `g`. -/
def IncrementBound (g F L : ℝ≥0 → ℝ) : Prop :=
  ∀ a b : ℝ≥0, a ≤ b → ∀ η : ℝ, (∀ u ∈ Icc a b, |g u - g a| ≤ η) →
    |L b - L a - g a * (F b - F a)| ≤ η * (F b - F a)

theorem incrementBound_sub {g F L K : ℝ≥0 → ℝ} (hL : IncrementBound g F L) (hK : IncrementBound g F K) {a b : ℝ≥0} (hab : a ≤ b)
    {η : ℝ} (hη : ∀ u ∈ Icc a b, |g u - g a| ≤ η) :
    |(L b - K b) - (L a - K a)| ≤ 2 * η * (F b - F a) := by
  have h1 := hL a b hab η hη
  have h2 := hK a b hab η hη
  have e : (L b - K b) - (L a - K a) = (L b - L a - g a * (F b - F a)) - (K b - K a - g a * (F b - F a)) := by ring
  rw [e]
  calc _ ≤ |L b - L a - g a * (F b - F a)| + |K b - K a - g a * (F b - F a)| := abs_sub _ _
    _ ≤ η * (F b - F a) + η * (F b - F a) := add_le_add h1 h2
    _ = 2 * η * (F b - F a) := by ring

/-- **Uniqueness of `∫ g dF`.** -/
theorem eq_of_incrementBound {g F L K : ℝ≥0 → ℝ} (hg : Continuous g) (hF : Monotone F) (hL : IncrementBound g F L)
    (hK : IncrementBound g F K) (T : ℝ≥0) : L T - L 0 = K T - K 0 := by
  set D : ℝ≥0 → ℝ := fun t => L t - K t with hD
  suffices h : ∀ η : ℝ, 0 < η → |D T - D 0| ≤ 2 * η * (F T - F 0) by
    have hFT : 0 ≤ F T - F 0 := sub_nonneg.2 (hF (zero_le (a := T)))
    have h0 : |D T - D 0| ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hc : 0 < 2 * (F T - F 0) + 1 := by linarith
      have := h (ε / (2 * (F T - F 0) + 1)) (div_pos hε hc)
      calc |D T - D 0| ≤ 2 * (ε / (2 * (F T - F 0) + 1)) * (F T - F 0) := this
        _ ≤ ε := by
          rw [mul_comm 2, mul_assoc, div_mul_eq_mul_div, div_le_iff₀ hc]
          nlinarith
        _ = 0 + ε := (zero_add ε).symm
    have := abs_nonpos_iff.1 h0
    simp only [hD] at this
    linarith
  intro η hη
  have hcpt : IsCompact (Icc (0 : ℝ≥0) T) := isCompact_Icc
  obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuousOn_iff.1 (hcpt.uniformContinuousOn_of_continuous hg.continuousOn) η hη
  obtain ⟨n, hn⟩ := exists_nat_gt ((T : ℝ) / δ)
  have hn0 : 0 < n := by
    have : (0 : ℝ) ≤ (T : ℝ) / δ := div_nonneg T.2 hδ.le
    exact_mod_cast this.trans_lt hn
  set h : ℝ≥0 := T / n with hh
  have hstep : (h : ℝ) < δ := by
    rw [hh, NNReal.coe_div, NNReal.coe_natCast, div_lt_iff₀ (by exact_mod_cast hn0)]
    rw [div_lt_iff₀ hδ] at hn
    linarith
  have hT : (n : ℝ≥0) * h = T := by
    rw [hh, mul_div_cancel₀]
    exact_mod_cast hn0.ne'
  have key : ∀ k : ℕ, k ≤ n → |D ((k : ℝ≥0) * h) - D 0| ≤ 2 * η * (F ((k : ℝ≥0) * h) - F 0) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      set a : ℝ≥0 := (k : ℝ≥0) * h with ha
      set b : ℝ≥0 := ((k + 1 : ℕ) : ℝ≥0) * h with hb
      have hab : a ≤ b := by
        rw [ha, hb]; gcongr; linarith
      have hbT : b ≤ T := by
        rw [hb, ← hT]; gcongr
      have hba : (b : ℝ) - a = h := by
        rw [ha, hb]; push_cast; ring
      have hosc : ∀ u ∈ Icc a b, |g u - g a| ≤ η := by
        intro u hu
        have hu0 : u ∈ Icc (0 : ℝ≥0) T := ⟨zero_le (a := u), hu.2.trans hbT⟩
        have ha0 : a ∈ Icc (0 : ℝ≥0) T := ⟨zero_le (a := a), hab.trans hbT⟩
        have hdist : dist u a < δ := by
          rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hu.1))]
          have : (u : ℝ) ≤ b := NNReal.coe_le_coe.2 hu.2
          linarith
        have := hU u hu0 a ha0 hdist
        rw [Real.dist_eq] at this
        exact this.le
      have hinc := incrementBound_sub hL hK hab hosc
      calc |D b - D 0| = |(D b - D a) + (D a - D 0)| := by ring_nf
        _ ≤ |D b - D a| + |D a - D 0| := abs_add_le _ _
        _ ≤ 2 * η * (F b - F a) + 2 * η * (F a - F 0) := add_le_add hinc ih'
        _ = 2 * η * (F b - F 0) := by ring
  have := key n le_rfl
  rwa [hT] at this

end GMCTilings.Environment
