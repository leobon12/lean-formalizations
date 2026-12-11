import PositiveQMetric.Field.WhiteNoise

/-! # The covariance kernel in the proof of Lemma 2.1 -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory

namespace PositiveQMetric

/-- `C_K` from the proof of Lemma 2.1, reused as the library autocorrelation. -/
abbrev kernelCovariance {d : ℕ} (K : NoiseKernel d) : Space d → ℝ :=
  HigherDimLFPP.autoCorr K.1

/-- The source uses `w-v` where the library uses `w+v`; autocorrelation is even. -/
theorem kernelCovariance_eq_integral {d : ℕ} (K : NoiseKernel d) (v : Space d) :
    kernelCovariance K v = ∫ w, K.1 w * K.1 (w - v) := by
  unfold kernelCovariance
  rw [← HigherDimLFPP.autoCorr_neg K.1 v]
  simp only [HigherDimLFPP.autoCorr, sub_eq_add_neg]

theorem kernelCovariance_zero {d : ℕ} (K : NoiseKernel d) : kernelCovariance K 0 = 1 :=
  HigherDimLFPP.autoCorr_zero K.2

theorem kernelCovariance_radial {d : ℕ} (K : NoiseKernel d) {v w : Space d}
    (hvw : ‖v‖ = ‖w‖) : kernelCovariance K v = kernelCovariance K w :=
  HigherDimLFPP.autoCorr_eq_of_norm_eq K.2 hvw

theorem kernelCovariance_hasCompactSupport {d : ℕ} (K : NoiseKernel d) :
    HasCompactSupport (kernelCovariance K) := HigherDimLFPP.hasCompactSupport_autoCorr K.2

/-- The quantitative form of `1-C_K(v) = O(|v|²)` at zero. -/
theorem kernelCovariance_quadraticBound {d : ℕ} (K : NoiseKernel d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Space d, 0 ≤ 1 - kernelCovariance K v ∧
      1 - kernelCovariance K v ≤ C * ‖v‖ ^ 2 :=
  HigherDimLFPP.exists_one_sub_autoCorr_le K.2

end PositiveQMetric
