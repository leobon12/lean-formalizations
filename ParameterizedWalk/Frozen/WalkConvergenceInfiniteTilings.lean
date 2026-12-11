-- FROZEN_ANCHOR_PREFIX_BEGIN
import ParameterizedWalk.Frozen.Theorem19Statement
import ParameterizedWalk.Assembly.WalkConvergenceInfiniteTilings

/-!
# Frozen theorem: `walkConvergence_infiniteTilings`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, Theorem 1.9: PDF p. 5, txt l. 229–235; blueprint W1 Thm 1.9, W4 Thm 7.D(b),(c).

State `DRAFT_SORRY`: the body is exactly `by sorry` until it is sealed as
`by exact ParameterizedWalk.walkConvergence_infiniteTilings_impl` (provider `ParameterizedWalk.Assembly.WalkConvergenceInfiniteTilings`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ParameterizedWalk

/-- Paper Theorem 1.9. -/
theorem walkConvergence_infiniteTilings : Theorem19Statement :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ParameterizedWalk.walkConvergence_infiniteTilings_impl
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ParameterizedWalk
-- FROZEN_ANCHOR_SUFFIX_END
