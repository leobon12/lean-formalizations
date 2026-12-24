import ThickPoints.SkelRT8
import ThickPoints.QfMain
import ThickPoints.QgMain
import ThickPoints.QmRot

/-!
# Step M15: the steps M11 and M12, and the bound for the flat vectors

The theorem M15 is proved in `QkStep.lean`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open PositiveQMetric
open scoped RealInnerProductSpace

namespace ThickPoints.Qm
open RT8

variable {m : ℕ}

theorem abs_ver_le (y : Space (m + 1)) : |ver m y| ≤ ‖y‖ := by
  simpa [ver] using PiLp.norm_apply_le (p := 2) y (Fin.last m)

/-- M11. -/
theorem m11 : StM11 := Qg.main_M11
/-- M12. -/
theorem m12 : StM12 := Qf.main_M12

/-- `log (lam/S) ≤ A η²`. -/
theorem flat_le {S lam A η C₁ x : ℝ} (hS : 0 < S) (h1 : S ≤ lam) (h2 : lam ≤ S * (1 + A * η ^ 2)) (hx : x ≤ C₁ * Real.log (lam / S)) : x ≤ |C₁| * A * η ^ 2 := by
  have h3 := Real.log_le_sub_one_of_pos (div_pos (hS.trans_le h1) hS)
  have h4 : lam / S ≤ 1 + A * η ^ 2 := (div_le_iff₀ hS).2 (by linarith)
  have h5 : 0 ≤ Real.log (lam / S) := Real.log_nonneg ((one_le_div hS).2 h1)
  have h6 := mul_le_mul_of_nonneg_right (le_abs_self C₁) h5
  have h7 := mul_le_mul_of_nonneg_left (show Real.log (lam / S) ≤ A * η ^ 2 by linarith) (abs_nonneg C₁)
  linarith

end ThickPoints.Qm
