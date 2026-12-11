import HigherDimLQGMetric.DGZ.Lemma36Chain

/-! # Consecutive shrunken copies of a bounded point geometry

The deterministic geometric construction in the reverse comparison of
Lemma 2.7, pp. 10–11. A single integer M works for a family with common
diameter and endpoint-separation bounds. All image domains lie in B₂(0).
-/

set_option autoImplicit false

noncomputable section

open Set
open HigherDimLFPP

namespace PositiveQMetric

/-- Rotating and shrinking U gives M consecutive copies from 0 to e₁,
with a scale in a fixed positive interval and all copies inside B₂(0). -/
theorem e22_reverse_similarity_copies
    {d M : ℕ} (hd : 0 < d) (hM : 0 < M)
    {U : Set (Rd d)} {x y : Rd d} {R s S : ℝ}
    (hs : 0 < s) (hsep : s ≤ ‖y - x‖) (hsep' : ‖y - x‖ ≤ S)
    (hbound : ∀ z ∈ U, ‖z - x‖ ≤ R) (hlarge : R < (M : ℝ) * s) :
    ∃ (O : Rd d ≃ₗᵢ[ℝ] Rd d) (r : ℝ),
      0 < r ∧ 1 / ((M : ℝ) * S) ≤ r ∧ r ≤ 1 / ((M : ℝ) * s) ∧
      (∀ i : ℕ,
        ((i : ℝ) / M) • e₁ d + r • O (x - x) = ((i : ℝ) / M) • e₁ d) ∧
      (∀ i : ℕ,
        ((i : ℝ) / M) • e₁ d + r • O (y - x) = (((i : ℝ) + 1) / M) • e₁ d) ∧
      (∀ i : ℕ, i < M →
        (fun z => ((i : ℝ) / M) • e₁ d + r • O (z - x)) '' U ⊆ cube d) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hl : 0 < ‖y - x‖ := hs.trans_le hsep
  let O := HigherDimLQGMetric.DGZ.reflTo (y - x) (‖y - x‖ • e₁ d)
  have hO : O (y - x) = ‖y - x‖ • e₁ d := by
    apply HigherDimLQGMetric.DGZ.reflTo_apply
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_e₁ hd, mul_one]
  let r : ℝ := 1 / ((M : ℝ) * ‖y - x‖)
  have hr : 0 < r := by dsimp [r]; positivity
  have hrS : 1 / ((M : ℝ) * S) ≤ r := by
    exact one_div_le_one_div_of_le (mul_pos hMr hl)
      (mul_le_mul_of_nonneg_left hsep' hMr.le)
  have hrs : r ≤ 1 / ((M : ℝ) * s) := by
    exact one_div_le_one_div_of_le (mul_pos hMr hs)
      (mul_le_mul_of_nonneg_left hsep hMr.le)
  have hrR : r * R < 1 := by
    dsimp [r]
    rw [one_div_mul_eq_div, div_lt_one (mul_pos hMr hl)]
    exact hlarge.trans_le (mul_le_mul_of_nonneg_left hsep hMr.le)
  refine ⟨O, r, hr, hrS, hrs, ?_, ?_, ?_⟩
  · intro i
    simp only [sub_self, map_zero, smul_zero, add_zero]
  · intro i
    rw [hO, smul_smul, ← add_smul]
    congr 1
    dsimp [r]
    field_simp
  · intro i hi z hz
    obtain ⟨w, hw, rfl⟩ := hz
    have hi0 : (0 : ℝ) ≤ (i : ℝ) / M := div_nonneg (Nat.cast_nonneg _) hMr.le
    have hi1 : (i : ℝ) / M ≤ 1 := by
      rw [div_le_one hMr]
      exact_mod_cast hi.le
    have hnorm : ‖((i : ℝ) / M) • e₁ d + r • O (w - x)‖ < 2 := by
      calc
        _ ≤ ‖((i : ℝ) / M) • e₁ d‖ + ‖r • O (w - x)‖ := norm_add_le _ _
        _ = (i : ℝ) / M + r * ‖w - x‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hi0,
            norm_e₁ hd, mul_one, Real.norm_eq_abs, abs_of_pos hr, O.norm_map]
        _ ≤ 1 + r * R := add_le_add hi1 (mul_le_mul_of_nonneg_left (hbound w hw) hr.le)
        _ < 2 := by linarith
    intro j
    exact (HigherDimLFPP.DGZ.abs_apply_le_norm _ j).trans_lt hnorm

end PositiveQMetric

#print axioms PositiveQMetric.e22_reverse_similarity_copies
