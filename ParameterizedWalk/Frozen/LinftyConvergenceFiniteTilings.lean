-- FROZEN_ANCHOR_PREFIX_BEGIN
import ParameterizedWalk.Frozen.Theorem113Statement
import ParameterizedWalk.Assembly.LinftyConvergenceFiniteTilings

/-!
# Frozen theorem: `linftyConvergence_finiteTilings`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, Theorem 1.13: PDF p. 6, txt l. 273–295; blueprint W1 Thm 1.13, W3 Prop 5.2, Thms 5.4, 5.5.

State `DRAFT_SORRY`: the body is exactly `by sorry` until it is sealed as
`by exact ParameterizedWalk.linftyConvergence_finiteTilings_impl` (provider `ParameterizedWalk.Assembly.LinftyConvergenceFiniteTilings`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ParameterizedWalk

/-- Paper Theorem 1.13. -/
theorem linftyConvergence_finiteTilings : Theorem113Statement :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ParameterizedWalk.linftyConvergence_finiteTilings_impl
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ParameterizedWalk
-- FROZEN_ANCHOR_SUFFIX_END
