import LBMHigherDim.Frozen.HasSpecDim

/-!
# Uniqueness of the spectral dimension (blueprint L3, remark after Definition 2.8)

`HasSpecDim.unique'`: at most one `D ≥ 2` is the spectral dimension of `ν` at `x`. If `D < D'`, any
`χ ∈ ((D − 2)/2, (D' − 2)/2)` has `specMoment ν χ x x < ⊤` (the second clause for `D`) and `= ⊤` (the first clause for `D'`;
`χ ≥ 0` because `D ≥ 2`). Packet LBM-TIDY; provider of the support anchor `HasSpecDim.unique`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory
open scoped ENNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-- If `D < D'` and `2 ≤ D`, then `ν` cannot have spectral dimension both `D` and `D'` at `x`. -/
theorem HasSpecDim.not_lt_of_two_le {ν : Measure (Euc d)} {x : Euc d} {D D' : ℝ} (hD : 2 ≤ D)
    (h : HasSpecDim ν x D) (h' : HasSpecDim ν x D') : ¬ D < D' := by
  intro hlt
  set χ := ((D - 2) / 2 + (D' - 2) / 2) / 2 with hχ
  have h1 : (D - 2) / 2 < χ := by rw [hχ]; linarith
  have h2 : χ < (D' - 2) / 2 := by rw [hχ]; linarith
  have h0 : 0 ≤ χ := by rw [hχ]; linarith
  exact (h.2.1 χ h1).ne (h'.1 χ ⟨h0, h2⟩)

/-- At most one `D ≥ 2` is the spectral dimension of `ν` at `x` (blueprint L3, remark after Definition 2.8). -/
theorem HasSpecDim.unique' {ν : Measure (Euc d)} {x : Euc d} {D D' : ℝ} (hD : 2 ≤ D) (hD' : 2 ≤ D')
    (h : HasSpecDim ν x D) (h' : HasSpecDim ν x D') : D = D' :=
  le_antisymm (_root_.not_lt.1 (h'.not_lt_of_two_le hD' h)) (_root_.not_lt.1 (h.not_lt_of_two_le hD h'))

end LBMHigherDim
