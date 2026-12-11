import ParameterizedWalk.Frozen.BrownianLIntegral
import ParameterizedWalk.Frozen.OccupationIntegral

/-!
# Frozen definition: `IsGreenFunction`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, `G_E`: blueprint W1 §1.3 ("the occupation density of `B` before leaving `E`"), W5 Convention 9.0(d); ruling
W8. Characterised without constants (ARCHITECTURE §2.7).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory
open scoped ENNReal NNReal

open BouRabeeGwynne

namespace ParameterizedWalk

/-- `G` is the Green function of `-Δ` on `W`: for every `x ∈ W`, `G x` is continuous on `W \ {x}` and is the
density of the expected occupation measure of `B` (speed 2) from `x` killed on leaving `W`. (This pins `G`
uniquely; no explicit constants are needed.) -/
def IsGreenFunction {d : ℕ} (W : Set (Euc d)) (G : Euc d → Euc d → ℝ≥0∞) : Prop :=
  ∀ x ∈ W, ContinuousOn (G x) (W \ {x}) ∧
    ∀ g : Euc d → ℝ≥0∞, Measurable g →
      brownianLIntegral x (occupationIntegral W g) = ∫⁻ y in W, G x y * g y

end ParameterizedWalk
