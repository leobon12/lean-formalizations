import BouRabeeGwynne.PaperObjects
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Frozen definition: `affinePiece`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, `X_η + (t-τ_η)/T_η (X_η̂ - X_η)`: blueprint W1 Setup 1.4(d).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped NNReal

open BouRabeeGwynne

namespace ParameterizedWalk

/-- The affine piece from `a` (time `s`) to `b` (time `t`). -/
noncomputable def affinePiece {d : ℕ} (a b : Euc d) (s t r : ℝ≥0) : Euc d :=
  AffineMap.lineMap a b (((r : ℝ) - s) / ((t : ℝ) - s))

end ParameterizedWalk
