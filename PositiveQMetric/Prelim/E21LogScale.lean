import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false

open Filter Topology

namespace PositiveQMetric

/-- The logarithmic variance scale of a polynomial enlargement is
sublinear in the dyadic depth. -/
theorem log_add_div_tendsto_zero (c : ℝ) :
    Tendsto (fun m : ℝ => Real.log (m + c) / m) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-c) 1 one_ne_zero).comp
    (tendsto_atTop_add_const_right atTop c tendsto_id)
  simpa only [Function.comp_def, id_eq, pow_one, one_mul, add_neg_cancel_right] using h

end PositiveQMetric

#print axioms PositiveQMetric.log_add_div_tendsto_zero
