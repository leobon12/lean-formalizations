import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The exact strong scale profile

Blueprint SV-13.3, paper (13.2), text lines 2765–2772: the literal profile
`c r = r^(ξQ)` has the stated ratio bound with constant one. This does not
identify the raw canonical profile before §13.8.
-/

set_option autoImplicit false

namespace PositiveQMetric.S13

/-- SV-13.3, strong-profile clause of (13.2), with the exact constant one. -/
theorem strongProfile_ratio (ξ Q η : ℝ) (hη : 0 < η) {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) :
    (r / R) ^ (ξ * Q + η) ≤ r ^ (ξ * Q) / R ^ (ξ * Q) ∧
      r ^ (ξ * Q) / R ^ (ξ * Q) ≤ (r / R) ^ (ξ * Q - η) := by
  have hR : 0 < R := hr.trans_le hrR
  rw [← Real.div_rpow hr.le hR.le]
  have hpos : 0 < r / R := div_pos hr hR
  have hone : r / R ≤ 1 := (div_le_one hR).mpr hrR
  exact ⟨Real.rpow_le_rpow_of_exponent_ge hpos hone (by linarith),
    Real.rpow_le_rpow_of_exponent_ge hpos hone (by linarith)⟩

/-- SV-13.3, in the exact quantified form of the blueprint. -/
theorem strongProfile_ratio_bound (ξ Q : ℝ) :
    ∀ η > 0, ∃ C : ℝ, 1 ≤ C ∧ ∀ r R : ℝ, 0 < r → r ≤ R →
      C⁻¹ * (r / R) ^ (ξ * Q + η) ≤ r ^ (ξ * Q) / R ^ (ξ * Q) ∧
        r ^ (ξ * Q) / R ^ (ξ * Q) ≤ C * (r / R) ^ (ξ * Q - η) := by
  intro η hη
  refine ⟨1, le_rfl, fun r R hr hrR => ?_⟩
  simpa only [inv_one, one_mul] using strongProfile_ratio ξ Q η hη hr hrR

end PositiveQMetric.S13

#print axioms PositiveQMetric.S13.strongProfile_ratio
#print axioms PositiveQMetric.S13.strongProfile_ratio_bound
