import ParameterizedWalk.Frozen.StartAt

/-!
# Frozen definition: `brownianLIntegral`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, `E_x`: ruling W8; blueprint W5 Convention 9.0(a).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory
open scoped ENNReal NNReal

open BouRabeeGwynne

namespace ParameterizedWalk

/-- `E_x[F(B)]` for a nonnegative functional of the absolute path of `B`, under BRG's Wiener law. -/
noncomputable def brownianLIntegral {d : ℕ} (x : Euc d) (F : BrownianPath d → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ ω, F (startAt x ω) ∂(euclideanWienerLaw d)

end ParameterizedWalk
