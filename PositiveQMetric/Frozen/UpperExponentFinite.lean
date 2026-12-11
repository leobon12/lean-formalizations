/- Paper p.7, lines 361–369, display (2.9) and the following sentence:
elementary Gaussian supremum bounds make the upper exponent a finite real. -/
import PositiveQMetric.Frozen.UpperExponent
import PositiveQMetric.StatementProvider.UpperExponentFinite

set_option autoImplicit false

namespace PositiveQMetric.STMTREC

/-- Preliminary finiteness, without assuming a positive exponent or an exponent limit.
This is an unproved frozen goal and is unavailable to production code. -/
-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem upperExponent_finite (p : Assembly.Parameters) :
    ∃! q : ℝ, upperExponent p = (q : EReal) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PositiveQMetric.StatementProvider.upperExponent_finite
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PositiveQMetric.STMTREC
-- FROZEN_ANCHOR_SUFFIX_END
