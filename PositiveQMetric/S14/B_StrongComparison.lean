import PositiveQMetric.S14.B_Inputs
import Mathlib.Tactic

/-!
# SV-14.21: the final profile specialization

Corollary 13.9, paper p. 60, text lines 3230–3240. Once Proposition 13.33
and the fine estimates make `r^(ξQ)` admissible for the canonical metric, both
profiles may be this same power. This module consumes SV-14.18 explicitly;
it does not supply the forward covariance gate or the earlier density proof.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace PositiveQMetric.S14

/-- All dyadic scales qualify if the profile ratio is bounded at every radius.
This is the last specialization of SV-14.18 used in SV-14.21. -/
theorem comparison_of_bounded_profile_ratio
    {Ω X : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (D E : Ω → ExtMetric X) (cD cE : ℝ → ℝ)
    (hDensity : ProfileDenseComparisonInput μ D E cD cE)
    {Rstar : ℝ} (hRstar : 0 < Rstar)
    (hRatio : ∀ r : ℝ, 0 < r → cE r / cD r ≤ Rstar) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ ω ∂μ, ∀ x y : X,
      E ω (x, y) ≤ ENNReal.ofReal C * D ω (x, y) := by
  classical
  obtain ⟨Cδ, hCδ, hcompare⟩ := hDensity 1 zero_lt_one le_rfl
  refine ⟨Cδ * Rstar, mul_pos hCδ hRstar, hcompare Rstar hRstar ?_⟩
  intro N
  refine ⟨N, le_rfl, ?_⟩
  have hf : (Finset.Icc N (2 * N)).filter (fun m : ℕ =>
      cE ((2 : ℝ) ^ (-(m : ℝ))) / cD ((2 : ℝ) ^ (-(m : ℝ))) ≤ Rstar) =
      Finset.Icc N (2 * N) := by
    apply Finset.filter_eq_self.mpr
    intro m _
    exact hRatio _ (Real.rpow_pos_of_pos (by norm_num) _)
  rw [hf]
  have hc : (Finset.Icc N (2 * N)).card = N + 1 := by
    rw [Nat.card_Icc]
    omega
  rw [hc]
  push_cast
  linarith

/-- SV-14.21, conditional on SV-14.18 instantiated with the covariance profile.
Exact covariance of canonical `E` (Proposition 13.33) and the strong axioms of
`D` are the prerequisites for that instantiation; this theorem proves its
remaining, deterministic specialization. No deterministic-point finiteness of
`D`, upper `D` moments, or rational density is assumed. -/
theorem canonical_le_strong_of_profile_density
    {Ω X : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (D E : Ω → ExtMetric X) (ξ Q : ℝ)
    (hDensity : ProfileDenseComparisonInput μ D E
      (fun r => r ^ (ξ * Q)) (fun r => r ^ (ξ * Q))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ ω ∂μ, ∀ x y : X,
      E ω (x, y) ≤ ENNReal.ofReal C * D ω (x, y) := by
  apply comparison_of_bounded_profile_ratio μ D E _ _ hDensity zero_lt_one
  intro r hr
  rw [div_self (Real.rpow_pos_of_pos hr _).ne']

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.comparison_of_bounded_profile_ratio
#print axioms PositiveQMetric.S14.canonical_le_strong_of_profile_density
