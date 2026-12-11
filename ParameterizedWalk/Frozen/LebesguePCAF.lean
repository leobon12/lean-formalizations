import ParameterizedWalk.Frozen.PathExitTime

/-!
# Frozen definition: `lebesguePCAF`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, `A_t = t ∧ τ_D` for `µ = λ`: blueprint W1 §1.3 (last sentence of "The time change"); ruling W17. Not used by
the statements (proof-side witness, `ParameterizedWalk/NonVacuity/`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory
open scoped ENNReal NNReal

open BouRabeeGwynne

namespace ParameterizedWalk

/-- The Lebesgue PCAF `A_t = t ∧ τ_D` (Revuz measure `λ|_D`); used for non-vacuity checks. -/
noncomputable def lebesguePCAF {d : ℕ} (D : Set (Euc d)) (f : BrownianPath d) (t : ℝ≥0) : ℝ≥0 :=
  if (t : ℝ≥0∞) ≤ pathExitTime D f then t else (pathExitTime D f).toNNReal

end ParameterizedWalk
