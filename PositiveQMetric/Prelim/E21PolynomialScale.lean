import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false

open Filter Topology

namespace PositiveQMetric

/-- A polynomially enlarged dyadic cutoff tends to zero, for any fixed
real enlargement exponent. -/
theorem polynomial_cutoff_tendsto_zero (A : ℝ) :
    Tendsto (fun m : ℝ => (1 + m) ^ A * (2 : ℝ) ^ (-m)) atTop (𝓝 0) := by
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero A (Real.log 2)
    (Real.log_pos (by norm_num : (1 : ℝ) < 2))).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_id)).const_mul (Real.exp (Real.log 2))
  have hfun : (fun m : ℝ => (1 + m) ^ A * (2 : ℝ) ^ (-m)) =
      fun m => Real.exp (Real.log 2) * ((m + 1) ^ A * Real.exp (-Real.log 2 * (m + 1))) := by
    funext m
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hexp : Real.exp (Real.log 2 * -m) =
        Real.exp (Real.log 2) * Real.exp (-Real.log 2 * (m + 1)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp, add_comm 1 m]
    ring
  rw [hfun]
  simpa only [Function.comp_def, id_eq, mul_zero] using h

end PositiveQMetric

#print axioms PositiveQMetric.polynomial_cutoff_tendsto_zero
