import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# SV-19.5: identification of the deterministic rescaling character

Proposition 13.33, paper p. 86, text lines 4532–4553. This file proves the
scalar argument from multiplicativity and the all-radius comparison (13.2).
The metric construction of the character is a separate step, SV-19.4.
-/

noncomputable section
open Set Filter Topology

namespace PositiveQMetric

/-- A fixed multiplicative constant disappears from bounds on every power.
This is the elementary logarithmic argument used in SV-19.5. -/
theorem s19_le_of_pow_le_mul_pow {a b C : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hC : 0 < C)
    (h : ∀ n : ℕ, a ^ n ≤ C * b ^ n) : a ≤ b := by
  by_contra hab
  have hlog : 0 < Real.log a - Real.log b := by
    have := Real.strictMonoOn_log hb ha (lt_of_not_ge hab)
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.log C / (Real.log a - Real.log b))
  have hn' : Real.log C < (n : ℝ) * (Real.log a - Real.log b) :=
    (div_lt_iff₀ hlog).mp hn
  have hl := Real.log_le_log (pow_pos ha n) (h n)
  rw [Real.log_mul hC.ne' (pow_pos hb n).ne', Real.log_pow, Real.log_pow] at hl
  nlinarith

/-- SV-19.5: a positive multiplicative function trapped, at all radii below
one, between every pair of nearby powers is precisely the indicated power.
The constants in the comparison may depend on the exponent tolerance. -/
theorem s19_character_eq_rpow
    (k : ℝ → ℝ) (α : ℝ)
    (hkpos : ∀ r, 0 < r → 0 < k r)
    (hkmul : ∀ r s, 0 < r → 0 < s → k (r * s) = k r * k s)
    (hbound : ∀ η : ℝ, 0 < η → ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ r : ℝ, 0 < r → r ≤ 1 →
        A * r ^ (α + η) ≤ k r ∧ k r ≤ B * r ^ (α - η)) :
    ∀ r : ℝ, 0 < r → k r = r ^ α := by
  have hkone : k 1 = 1 := by
    have h := hkmul 1 1 zero_lt_one zero_lt_one
    rw [one_mul] at h
    nlinarith [hkpos 1 zero_lt_one]
  have hkpow (r : ℝ) (hr : 0 < r) (n : ℕ) : k (r ^ n) = k r ^ n := by
    induction n with
    | zero => simpa using hkone
    | succ n ih => rw [pow_succ, hkmul _ _ (pow_pos hr n) hr, ih, pow_succ]
  have hsmall (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) : k r = r ^ α := by
    have hsandwich (η : ℝ) (hη : 0 < η) :
        r ^ (α + η) ≤ k r ∧ k r ≤ r ^ (α - η) := by
      obtain ⟨A, B, hA, hB, hb⟩ := hbound η hη
      constructor
      · apply s19_le_of_pow_le_mul_pow (Real.rpow_pos_of_pos hr _) (hkpos r hr)
          (inv_pos.mpr hA)
        intro n
        have hh := (hb (r ^ n) (pow_pos hr n) (pow_le_one₀ hr.le hr1)).1
        rw [hkpow r hr n, ← Real.rpow_pow_comm hr.le] at hh
        exact (le_inv_mul_iff₀ hA).mpr hh
      · apply s19_le_of_pow_le_mul_pow (hkpos r hr) (Real.rpow_pos_of_pos hr _) hB
        intro n
        have hh := (hb (r ^ n) (pow_pos hr n) (pow_le_one₀ hr.le hr1)).2
        rwa [hkpow r hr n, ← Real.rpow_pow_comm hr.le] at hh
    have hc : Continuous (fun η : ℝ => r ^ (α + η)) :=
      (Real.continuous_const_rpow hr.ne').comp (continuous_const.add continuous_id)
    have hd : Continuous (fun η : ℝ => r ^ (α - η)) :=
      (Real.continuous_const_rpow hr.ne').comp (continuous_const.sub continuous_id)
    have hlimc : Tendsto (fun η : ℝ => r ^ (α + η)) (𝓝[>] 0) (𝓝 (r ^ α)) := by
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have hlimd : Tendsto (fun η : ℝ => r ^ (α - η)) (𝓝[>] 0) (𝓝 (r ^ α)) := by
      simpa using (hd.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have hl : r ^ α ≤ k r := by
      have hh := le_of_tendsto hlimc (eventually_nhdsWithin_of_forall
        (fun η (hη : η ∈ Ioi (0 : ℝ)) => (hsandwich η hη).1))
      simpa using hh
    have hu : k r ≤ r ^ α := by
      have hh := ge_of_tendsto hlimd (eventually_nhdsWithin_of_forall
        (fun η (hη : η ∈ Ioi (0 : ℝ)) => (hsandwich η hη).2))
      simpa using hh
    exact le_antisymm hu hl
  intro r hr
  rcases le_total r 1 with hr1 | h1r
  · exact hsmall r hr hr1
  · have hi := hsmall r⁻¹ (inv_pos.mpr hr) (inv_le_one_of_one_le₀ h1r)
    have hm := hkmul r r⁻¹ hr (inv_pos.mpr hr)
    rw [mul_inv_cancel₀ hr.ne', hkone, hi, Real.inv_rpow hr.le] at hm
    have hp := Real.rpow_pos_of_pos hr α
    apply (mul_right_cancel₀ (inv_ne_zero hp.ne'))
    rw [← hm, mul_inv_cancel₀ hp.ne']

#print axioms s19_le_of_pow_le_mul_pow
#print axioms s19_character_eq_rpow

end PositiveQMetric
