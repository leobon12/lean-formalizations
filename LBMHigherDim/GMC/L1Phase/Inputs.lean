import LBMHigherDim.GMC.L1Phase.NoAtoms

/-!
# The `L¹`-phase input of GMC2B (packet LBM-GMC1): assembly

GMC2B's named input `CanonL1PhaseInput d α = (N1) ∧ (N3) ∧ (N4)` (`GMC/Ident/Inputs.lean`). This packet proves (N3) and
(N4) on the whole subcritical range `α² < 2d` (`canonNoAtomsInput_of_sq_lt_two_mul`, `canonFullSupportInput_of_sq_lt_two_mul`),
so `CanonL1PhaseInput d α` reduces to (N1) `CanonIsGMCOfInput d α` (`canonL1PhaseInput_of_isGMCOfInput`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LBMHigherDim

universe u

variable {d : ℕ}

/-- **`CanonL1PhaseInput` from (N1) alone** (`α² < 2d`): (N3) and (N4) are proved. -/
theorem canonL1PhaseInput_of_isGMCOfInput (hd : 2 ≤ d) {α : ℝ} (hα : α ^ 2 < 2 * d)
    (hN1 : CanonIsGMCOfInput.{u} d α) : CanonL1PhaseInput.{u} d α :=
  ⟨hN1, canonNoAtomsInput_of_sq_lt_two_mul hd hα, canonFullSupportInput_of_sq_lt_two_mul hd hα⟩

/-- (N3) on the whole subcritical range, no input. -/
theorem canonNoAtomsInput_of_lt_sqrt (hd : 2 ≤ d) {α : ℝ} (hα0 : 0 ≤ α) (hα : α < Real.sqrt (2 * d)) :
    CanonNoAtomsInput.{u} d α := by
  refine canonNoAtomsInput_of_sq_lt_two_mul hd ?_
  have h2 : (0 : ℝ) ≤ 2 * d := by positivity
  calc α ^ 2 < Real.sqrt (2 * d) ^ 2 := pow_lt_pow_left₀ hα hα0 two_ne_zero
    _ = 2 * d := Real.sq_sqrt h2

/-- (N4) on the whole subcritical range, no input. -/
theorem canonFullSupportInput_of_lt_sqrt (hd : 2 ≤ d) {α : ℝ} (hα0 : 0 ≤ α) (hα : α < Real.sqrt (2 * d)) :
    CanonFullSupportInput.{u} d α := by
  refine canonFullSupportInput_of_sq_lt_two_mul hd ?_
  have h2 : (0 : ℝ) ≤ 2 * d := by positivity
  calc α ^ 2 < Real.sqrt (2 * d) ^ 2 := pow_lt_pow_left₀ hα hα0 two_ne_zero
    _ = 2 * d := Real.sq_sqrt h2

end LBMHigherDim
