-- FROZEN_ANCHOR_PREFIX_BEGIN
import ParameterizedWalk.Frozen.Theorem110Statement
import ParameterizedWalk.Assembly.WalkCouplingShapeCondition

/-!
# Frozen theorem: `walkCoupling_shapeCondition`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, Theorem 1.10: PDF p. 5, txt l. 241–247; blueprint W1 Thm 1.10, W4 Thm 7.1, Thm 7.D(a),(c).

State `DRAFT_SORRY`: the body is exactly `by sorry` until it is sealed as
`by exact ParameterizedWalk.walkCoupling_shapeCondition_impl` (provider `ParameterizedWalk.Assembly.WalkCouplingShapeCondition`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ParameterizedWalk

/-- Paper Theorem 1.10. -/
theorem walkCoupling_shapeCondition : Theorem110Statement :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ParameterizedWalk.walkCoupling_shapeCondition_impl
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ParameterizedWalk
-- FROZEN_ANCHOR_SUFFIX_END
