import ParameterizedWalk.Frozen.IsHoldingInterval
import ParameterizedWalk.Frozen.AffinePiece

/-!
# Frozen definition: `interpolatedPosition`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, `X^n_r` off the `∞`-times: blueprint W1 Setup 1.4(d).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped NNReal

open BouRabeeGwynne

namespace ParameterizedWalk

open Classical in
/-- The interpolated position `X^n_r` at a time `r` lying in a holding interval (junk `0` elsewhere, in
particular at `∞`-times). -/
noncomputable def interpolatedPosition {d : ℕ} {V : Type*} (pos : V → Euc d) (x : ℝ≥0 → Option V) (r : ℝ≥0) :
    Euc d :=
  if h : ∃ p : V × V × ℝ≥0 × ℝ≥0, IsHoldingInterval x p.1 p.2.1 p.2.2.1 p.2.2.2 ∧
      r ∈ Set.Ico p.2.2.1 p.2.2.2 then
    affinePiece (pos h.choose.1) (pos h.choose.2.1) h.choose.2.2.1 h.choose.2.2.2 r
  else 0

end ParameterizedWalk
