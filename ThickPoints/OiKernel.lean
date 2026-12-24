import ThickPoints.StatementDefs
import HigherDimLFPP.Field.Exists
import HigherDimLFPP.Field.Kernel

/-! A smooth kernel of Section 2.

`exists_smooth_bandKernel`: for `d ≥ 1` there is a function which is at the same time a kernel of the libraries (`IsLFPPKernel`: smooth, radial, compact support) and a kernel of the paper (`IsBandKernel`: support in the unit ball, (2.1) with `ν = 1`):
`x ↦ λ^{d/2} κ(λ x)`, `λ` a support radius of any library kernel `κ`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Module
open PositiveQMetric
open HigherDimLFPP (IsLFPPKernel autoCorr)

namespace ThickPoints.Oi

variable {d : ℕ}

/-- `x ↦ λ^{d/2} κ(λ x)`. -/
def shrink (lam : ℝ) (κ : Space d → ℝ) (x : Space d) : ℝ := √(lam ^ d) * κ (lam • x)

theorem isLFPPKernel_shrink {κ : Space d → ℝ} (hκ : IsLFPPKernel κ) {lam : ℝ} (hl : 0 < lam) : IsLFPPKernel (shrink lam κ) where
  contDiff := contDiff_const.mul (hκ.contDiff.comp (contDiff_const_smul lam))
  nonneg z := mul_nonneg (Real.sqrt_nonneg _) (hκ.nonneg _)
  hasCompactSupport := (hκ.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero lam hl.ne')).mul_left
  radial z w h := by
    unfold shrink
    rw [hκ.radial (lam • z) (lam • w) (by rw [norm_smul, norm_smul, h])]
  integral_sq := by
    have hp : 0 < lam ^ d := pow_pos hl d
    have e : ∀ x : Space d, shrink lam κ x ^ 2 = lam ^ d * (fun y => κ y ^ 2) (lam • x) := fun x => by
      simp only [shrink, mul_pow, Real.sq_sqrt hp.le]
    simp_rw [e]
    rw [integral_const_mul, Measure.integral_comp_smul volume (fun y : Space d => κ y ^ 2) lam, hκ.integral_sq, finrank_euclideanSpace_fin, abs_of_pos (inv_pos.2 hp), smul_eq_mul,
      mul_one, mul_inv_cancel₀ hp.ne']

/-- A library kernel with support in the unit ball is a kernel of Section 2. -/
theorem isBandKernel_of_support {K : Space d → ℝ} (hK : IsLFPPKernel K) (h : ∀ x, 1 < ‖x‖ → K x = 0) : IsBandKernel K where
  measurable := hK.continuous.measurable
  radial := hK.radial
  nonneg := hK.nonneg
  support := h
  norm_sq := hK.integral_sq
  modulus := by
    obtain ⟨L, hL0, hL⟩ := HigherDimLFPP.exists_one_sub_autoCorr_le hK
    refine ⟨1, 2 * max L 1, one_pos, le_rfl, fun z => ?_⟩
    have e : ∫ x, (K (x + z) - K x) ^ 2 = 2 * (1 - autoCorr K z) := by rw [HigherDimLFPP.one_sub_autoCorr_eq hK z]; ring
    have hn : 0 ≤ autoCorr K z := HigherDimLFPP.autoCorr_nonneg hK z
    have h2 : ‖z‖ ^ (2 * (1 : ℝ)) = ‖z‖ ^ 2 := by rw [mul_one, ← Real.rpow_natCast]; norm_num
    rw [e, h2, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    rcases le_total 1 (‖z‖ ^ 2) with h1 | h1
    · rw [min_eq_left h1, mul_one]
      linarith [le_max_right L 1]
    · rw [min_eq_right h1]
      exact (hL z).2.trans (mul_le_mul_of_nonneg_right (le_max_left L 1) (sq_nonneg _))

theorem exists_smooth_bandKernel (d : ℕ) : ∃ K : Space d → ℝ, IsLFPPKernel K ∧ IsBandKernel K := by
  obtain ⟨κ, hκ⟩ := HigherDimLFPP.exists_isLFPPKernel d
  obtain ⟨r, hr, h⟩ := hκ.exists_radius
  have hK := isLFPPKernel_shrink hκ hr
  refine ⟨_, hK, isBandKernel_of_support hK fun x hx => ?_⟩
  unfold shrink
  rw [h (r • x) (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]; nlinarith), mul_zero]

end ThickPoints.Oi
