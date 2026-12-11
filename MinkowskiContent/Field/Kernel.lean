import ConformalDimension.Field.Kernel

/-!
# The kernel `k = K ⋆ K` and the quadratic bound (3.1) (blueprint A §A3.1)

Source: `source/minkowski-content-2026-11-24.pdf` ([MC]) §3, (3.1); blueprint `blueprint/A.md` §A3.1.

The paper's kernel `K` is ConformalDimension's `κ₀ = HigherDimLQGMetric.kappa0 d` (CD ruling C11: radial, smooth,
`≥ 0`, supported in `B̄(0, 1)`, `∫ K² = 1`) and `k = K ⋆ K = ConformalDimension.Field.kk d`. Already available:
`kk_zero : k(0) = 1`, `kk_nonneg`, `kk_le_one`, `kk_eq_zero` (`k = 0` off `B(0, 2)`). Here:

* `exists_one_sub_kk_le`: `0 ≤ 1 − k(x) ≤ C min(‖x‖², 1)` (the quadratic bound of (3.1)).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open HigherDimLFPP (Rd)

namespace MinkowskiContent.Field

variable {d : ℕ}

/-- **(3.1), quadratic bound**: there is `C ≥ 0` with `0 ≤ 1 − k(x) ≤ C min(‖x‖², 1)` for every `x`. -/
theorem exists_one_sub_kk_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Rd d, 0 ≤ 1 - ConformalDimension.Field.kk d x ∧
      1 - ConformalDimension.Field.kk d x ≤ C * min (‖x‖ ^ 2) 1 := by
  obtain ⟨L, hL0, hL⟩ :=
    HigherDimLFPP.exists_one_sub_autoCorr_le (ConformalDimension.Field.isLFPPKernel_kappa0 (d := d))
  refine ⟨max L 1, le_trans zero_le_one (le_max_right _ _), fun x => ⟨(hL x).1, ?_⟩⟩
  have h1 : 1 - ConformalDimension.Field.kk d x ≤ L * ‖x‖ ^ 2 := (hL x).2
  have h2 : 1 - ConformalDimension.Field.kk d x ≤ 1 := by
    linarith [ConformalDimension.Field.kk_nonneg (d := d) x]
  rcases le_total (‖x‖ ^ 2) 1 with h | h
  · rw [min_eq_left h]
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · rw [min_eq_right h, mul_one]
    exact h2.trans (le_max_right _ _)

end MinkowskiContent.Field
