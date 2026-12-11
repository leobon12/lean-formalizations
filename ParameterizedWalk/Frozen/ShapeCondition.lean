import ParameterizedWalk.Frozen.StarCell

/-!
# Frozen definition: `ShapeCondition`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, Definition 1.6: PDF p. 4, txt l. 205–206; blueprint W1 Def 1.6.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory

open BouRabeeGwynne

namespace ParameterizedWalk

/-- Definition 1.6 (shape condition): `diam(Q_v) ≤ C Vol_d(Q_v)^α` for all `n` and `v`. Stated in `ℝ≥0∞` so
that an unbounded `Q_v` cannot satisfy it through a junk diameter. -/
def ShapeCondition {d : ℕ} (G : ℕ → OrthogonalTiling d) : Prop :=
  ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ n (v : (G n).V),
    Metric.ediam (starCell (G n) v) ≤ ENNReal.ofReal C * volume (starCell (G n) v) ^ α

end ParameterizedWalk
