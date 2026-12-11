import PositiveQMetric.S19.Character
import PositiveQMetric.S19.Inputs

/-!
# SV-19.5: apply the raw profile bound to the character

Proposition 13.33, paper p. 86, text lines 4532–4553. The comparison retains
`c₁`, as required by the corrected blueprint. The named input is precisely
SV-13.3 / (13.2). Multiplicativity and the scale-independent comparison are
the output of SV-19.4 and remain explicit in this scalar theorem.
-/

noncomputable section
namespace PositiveQMetric

/-- SV-19.5: identify the positive rescaling character from (13.2) and its
comparison with `c_r/c_1`. This proof does not use regular variation of LFPP. -/
theorem s19_character_eq_rpow_of_raw_profile
    (k c : ℝ → ℝ) (ξ Q : ℝ)
    (hkpos : ∀ r, 0 < r → 0 < k r)
    (hkmul : ∀ r s, 0 < r → 0 < s → k (r * s) = k r * k s)
    (hprofile : S19RawScaleComparisonInput c ξ Q)
    (hcompare : ∃ m M : ℝ, 0 < m ∧ 0 < M ∧
      ∀ r, 0 < r → m * (c r / c 1) ≤ k r ∧ k r ≤ M * (c r / c 1)) :
    ∀ r, 0 < r → k r = r ^ (ξ * Q) := by
  obtain ⟨m, M, hm, hM, hcomp⟩ := hcompare
  apply s19_character_eq_rpow k (ξ * Q) hkpos hkmul
  intro η hη
  obtain ⟨C, hC, hbound⟩ := hprofile η hη
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  refine ⟨m * C⁻¹, M * C, mul_pos hm (inv_pos.mpr hCpos), mul_pos hM hCpos, ?_⟩
  intro r hr hr1
  have hl := (hbound r 1 hr hr1).1
  have hu := (hbound r 1 hr hr1).2
  simp only [div_one] at hl hu
  constructor
  · calc
      m * C⁻¹ * r ^ (ξ * Q + η) = m * (C⁻¹ * r ^ (ξ * Q + η)) := by ring
      _ ≤ m * (c r / c 1) := mul_le_mul_of_nonneg_left hl hm.le
      _ ≤ k r := (hcomp r hr).1
  · calc
      k r ≤ M * (c r / c 1) := (hcomp r hr).2
      _ ≤ M * (C * r ^ (ξ * Q - η)) := mul_le_mul_of_nonneg_left hu hM.le
      _ = M * C * r ^ (ξ * Q - η) := by ring

#print axioms s19_character_eq_rpow_of_raw_profile
end PositiveQMetric
