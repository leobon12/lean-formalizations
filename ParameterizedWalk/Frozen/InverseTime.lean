import ParameterizedWalk.Frozen.PathExitTime

/-!
# Frozen definition: `inverseTime`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, `τ_t := inf{s ≥ 0 : A_s > t} ∧ τ_D`: PDF p. 4, txt l. 187; blueprint W1 §1.3 (the time change).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory
open scoped ENNReal NNReal

open BouRabeeGwynne

namespace ParameterizedWalk

/-- The continuous inverse `τ_t = inf{s : A_s > t} ∧ τ_D` (§1.3). -/
noncomputable def inverseTime {d : ℕ} (D : Set (Euc d)) (A : BrownianPath d → ℝ≥0 → ℝ≥0) (f : BrownianPath d)
    (t : ℝ≥0) : ℝ≥0∞ :=
  min (⨅ s ∈ {s : ℝ≥0 | t < A f s}, (s : ℝ≥0∞)) (pathExitTime D f)

end ParameterizedWalk
