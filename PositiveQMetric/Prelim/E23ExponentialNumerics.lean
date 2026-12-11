import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.ENNReal.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Converting the lattice geometric tail into the paper's exponential form. -/

open scoped ENNReal

namespace PositiveQMetric

/-- The loss from rounding the diameter to a quarter-integer changes only the
constant in the exponential tail. -/
theorem e23_geometric_le_exponential (k m : ℕ)
    (hm : m ≤ 4 * k + 4) :
    (2⁻¹ : ℝ≥0∞) ^ k ≤
      ENNReal.ofReal (2 * Real.exp (-(Real.log 2 / 4) * (m : ℝ))) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm' : (m : ℝ) ≤ 4 * (k : ℝ) + 4 := by exact_mod_cast hm
  have he : -(Real.log 2) * (k : ℝ) ≤
      Real.log 2 + -(Real.log 2 / 4) * (m : ℝ) := by nlinarith
  have hrepr : (2⁻¹ : ℝ≥0∞) ^ k =
      ENNReal.ofReal (Real.exp (-(Real.log 2) * (k : ℝ))) := by
    rw [show -(Real.log 2) * (k : ℝ) = (k : ℝ) * (-Real.log 2) by ring,
      Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num)]
    rw [ENNReal.ofReal_pow (by norm_num)]
    congr 1
    norm_num [ENNReal.ofReal_div_of_pos]
  rw [hrepr]
  calc
    ENNReal.ofReal (Real.exp (-(Real.log 2) * (k : ℝ))) ≤
        ENNReal.ofReal (Real.exp (Real.log 2 + -(Real.log 2 / 4) * (m : ℝ))) :=
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr he)
    _ = _ := by rw [Real.exp_add, Real.exp_log (by norm_num)]

end PositiveQMetric
