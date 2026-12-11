/- Paper p.3, lines 108–115, and p.7, lines 352–369, display (2.9):
the upper point-distance exponent, before any existence-of-limit assertion. -/
import PositiveQMetric.Assembly.Vocab

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace PositiveQMetric.STMTREC

/-- The complete-order version of the literal upper exponent (2.9).
The real normalizer is strictly positive by `internalPointMedian_pos`;
no conversion of an infinite exponent to a real number is used. -/
def upperExponent (p : Assembly.Parameters) : EReal :=
  (p.ξ.1⁻¹ : ℝ) * (1 + limsup
    (fun ε : Scale => ((Real.log (Assembly.a p ε) / Real.log (1 / ε.1) : ℝ) : EReal))
    Assembly.smallScales)

end PositiveQMetric.STMTREC
