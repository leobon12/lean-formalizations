-- FROZEN_ANCHOR_PREFIX_BEGIN
import ParameterizedWalk.Frozen.Theorem114Statement
import ParameterizedWalk.Assembly.LinftyConvergenceInfiniteTilings

/-!
# Frozen theorem: `linftyConvergence_infiniteTilings`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, Theorem 1.14: PDF p. 6, txt l. 300–315; blueprint W1 Thm 1.14, W3 Prop 5.2, Thm 5.4.

State `DRAFT_SORRY`: the body is exactly `by sorry` until it is sealed as
`by exact ParameterizedWalk.linftyConvergence_infiniteTilings_impl` (provider `ParameterizedWalk.Assembly.LinftyConvergenceInfiniteTilings`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ParameterizedWalk

/-- Paper Theorem 1.14. -/
theorem linftyConvergence_infiniteTilings : Theorem114Statement :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ParameterizedWalk.linftyConvergence_infiniteTilings_impl
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ParameterizedWalk
-- FROZEN_ANCHOR_SUFFIX_END
