import ParameterizedWalk.Frozen.PathSpace

/-!
# Frozen definition: `PathSpace.windowDist`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, blueprint W1 Setup 1.4(h) (W1#06; the paper's Notation 9.17 leaves the metric of `d^Pr` open).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped ENNReal NNReal Topology

open BouRabeeGwynne

namespace ParameterizedWalk

/-- The truncated window distance `min(1, sup_{t ∈ [0,k]} ‖f t - g t‖)` (in `ℝ≥0∞`). -/
noncomputable def PathSpace.windowDist {d : ℕ} (k : ℕ) (f g : PathSpace d) : ℝ≥0∞ :=
  min 1 (⨆ (t : ℝ≥0) (_ : t ≤ k), edist (f.path t) (g.path t))

end ParameterizedWalk
