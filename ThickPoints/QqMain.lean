import ThickPoints.QqTrace
import ThickPoints.QgMain

/-!
# M20: `α_c(d-1) < α_c(d)` for `d ≥ 3` (Theorem 12.1), from M18

The slope of dimension `d` is `α_c(d)` for every `d ≥ 2` (`bandSlope_alphaC`) and the trace on a hyperplane has the slope `α_c(d-1)` for `d - 1 ≥ 2` (`traceSlope_alphaC`). So M18 gives all cases, also `d = 3`; G10, G12, P14, P18 are not used.
-/

set_option autoImplicit false
noncomputable section
open Set

namespace ThickPoints.Qq

theorem isBandKernel_kern {d : ℕ} (hd : 1 ≤ d) : IsBandKernel (RT8.kern d) := (Qg.main_M11.1 d hd).1

theorem alphaC_lt_succ (h18 : RT8.StM18) {m : ℕ} (hm : 2 ≤ m) : alphaC m < alphaC (m + 1) :=
  have hK := isBandKernel_kern (d := m + 1) (by omega)
  h18 m _ _ (by omega) (alphaC_nonneg hm) (bandSlope_alphaC (by omega) hK) (traceSlope_alphaC hm hK)

/-- **M20**, from M18. -/
theorem main_M20 (h18 : RT8.StM18) : RT8.StM20 := by
  refine ⟨fun d hd => ?_, strictMonoOn_of_lt_succ ordConnected_Ici fun m _ hm _ => alphaC_lt_succ h18 hm⟩
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  exact alphaC_lt_succ h18 (by omega)

/-- `0 < α_c(d)` for `d ≥ 3`, from M18 instead of G10. -/
theorem alphaC_pos (h18 : RT8.StM18) {d : ℕ} (hd : 3 ≤ d) : 0 < alphaC d :=
  (alphaC_nonneg (d := d - 1) (by omega)).trans_lt ((main_M20 h18).1 d hd)

/-- G12 (Proposition 4.4) from M18: a second proof, without G10. -/
theorem G12_of_M18 (h18 : RT8.StM18) : RT2.StG12 := fun _ _ _ hd hK ha => alphaC_eq_slope (by omega) hK ha ▸ alphaC_pos h18 hd

end ThickPoints.Qq
