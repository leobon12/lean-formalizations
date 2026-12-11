import ParameterizedWalk.Frozen.PathExitTime
import BouRabeeGwynne.EuclideanWienerLaw

/-!
# Frozen definition: `occupationIntegral`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, the occupation functional in (1.14′) with `A_t = t`: blueprint W1 §1.3 (Green function = occupation density of
`B`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory
open scoped ENNReal NNReal

open BouRabeeGwynne

namespace ParameterizedWalk

/-- `∫_0^{τ_W} g(f t) dt`, the occupation integral of a path up to its exit time from `W`. -/
noncomputable def occupationIntegral {d : ℕ} (W : Set (Euc d)) (g : Euc d → ℝ≥0∞) (f : BrownianPath d) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioi (0 : ℝ), Set.indicator {t : ℝ | (t.toNNReal : ℝ≥0∞) < pathExitTime W f}
    (fun t => g (f t.toNNReal)) t

end ParameterizedWalk
