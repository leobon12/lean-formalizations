-- FROZEN_ANCHOR_PREFIX_BEGIN
import ParameterizedWalk.Frozen.Theorem18Statement
import ParameterizedWalk.Assembly.WalkConvergenceFiniteTilings

/-!
# Frozen theorem: `walkConvergence_finiteTilings`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, Theorem 1.8: PDF p. 5, txt l. 220–226; blueprint W1 Thm 1.8, W4 Thm 7.D(b),(c).

State `DRAFT_SORRY`: the body is exactly `by sorry` until it is sealed as
`by exact ParameterizedWalk.walkConvergence_finiteTilings_impl` (provider `ParameterizedWalk.Assembly.WalkConvergenceFiniteTilings`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ParameterizedWalk

/-- Paper Theorem 1.8. -/
theorem walkConvergence_finiteTilings : Theorem18Statement :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ParameterizedWalk.walkConvergence_finiteTilings_impl
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ParameterizedWalk
-- FROZEN_ANCHOR_SUFFIX_END
