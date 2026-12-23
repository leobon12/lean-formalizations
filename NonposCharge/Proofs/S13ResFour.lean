import NonposCharge.Defs.S13
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Cosine transforms (for Lemma 13.1)

`cosHat f ζ = ∫ f(y) cos(y·ζ) dy` for even `f`: relation with Mathlib's `𝓕`, inversion, and the autocorrelation of `K`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped FourierTransform RealInnerProductSpace

namespace NonposCharge.Proofs.S13Res

variable {d : ℕ}

theorem cosHat_neg (f : Space d → ℝ) (ζ : Space d) : cosHat f (-ζ) = cosHat f ζ := by simp [cosHat, inner_neg_right]

theorem integrable_mul_cos {f : Space d → ℝ} (hf : Integrable f) (ζ : Space d) : Integrable fun y => f y * Real.cos ⟪y, ζ⟫ :=
  hf.mul_bdd (c := 1) (Real.continuous_cos.comp (continuous_id.inner continuous_const)).aestronglyMeasurable
    (Eventually.of_forall fun _ => Real.abs_cos_le_one _)

theorem integrable_mul_sin {f : Space d → ℝ} (hf : Integrable f) (ζ : Space d) : Integrable fun y => f y * Real.sin ⟪y, ζ⟫ :=
  hf.mul_bdd (c := 1) (Real.continuous_sin.comp (continuous_id.inner continuous_const)).aestronglyMeasurable
    (Eventually.of_forall fun _ => Real.abs_sin_le_one _)

theorem integral_mul_sin_of_even {f : Space d → ℝ} (he : ∀ y, f (-y) = f y) (ζ : Space d) : ∫ y, f y * Real.sin ⟪y, ζ⟫ = 0 := by
  have h := integral_neg_eq_self (fun y : Space d => f y * Real.sin ⟪y, ζ⟫) volume
  simp only [he, inner_neg_left, Real.sin_neg, mul_neg, integral_neg] at h
  linarith

/-- Mathlib's Fourier transform of an even function. -/
theorem fourier_eq_cosHat {f : Space d → ℝ} (hf : Integrable f) (he : ∀ y, f (-y) = f y) (ξ : Space d) :
    𝓕 (fun y => (f y : ℂ)) ξ = (cosHat f ((2 * Real.pi) • ξ) : ℂ) := by
  rw [Real.fourier_eq']
  have h : ∀ y : Space d, Complex.exp (↑(-2 * Real.pi * ⟪y, ξ⟫) * Complex.I) • (f y : ℂ) =
      ((f y * Real.cos ⟪y, (2 * Real.pi) • ξ⟫ : ℝ) : ℂ) - ((f y * Real.sin ⟪y, (2 * Real.pi) • ξ⟫ : ℝ) : ℂ) * Complex.I := by
    intro y
    rw [show -2 * Real.pi * ⟪y, ξ⟫ = -⟪y, (2 * Real.pi) • ξ⟫ by rw [inner_smul_right]; ring, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, smul_eq_mul]
    push_cast; ring
  simp_rw [h]
  rw [integral_sub (integrable_mul_cos hf _).ofReal ((integrable_mul_sin hf _).ofReal.mul_const _), integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal, integral_mul_sin_of_even he]
  simp [cosHat]

/-- The constant `(2π)^{-d}`. -/
def cpi (d : ℕ) : ℝ := ((2 * Real.pi) ^ d)⁻¹

theorem cpi_pos (d : ℕ) : 0 < cpi d := by unfold cpi; positivity

theorem integral_comp_two_pi (g : Space d → ℝ) : ∫ ξ, g ((2 * Real.pi) • ξ) = cpi d * ∫ ζ, g ζ := by
  rw [Measure.integral_comp_smul_of_nonneg volume g _ (hR := by positivity), finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, cpi]

theorem continuous_cosHat {f : Space d → ℝ} (hf : Integrable f) : Continuous (cosHat f) := by
  refine continuous_of_dominated (bound := fun y => ‖f y‖) (fun ζ => (integrable_mul_cos hf ζ).aestronglyMeasurable) (fun ζ => Eventually.of_forall fun y => ?_)
    hf.norm (Eventually.of_forall fun y => continuous_const.mul (Real.continuous_cos.comp (continuous_const.inner continuous_id)))
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)

/-- **Inversion.** -/
theorem cosHat_inversion {f : Space d → ℝ} (hc : Continuous f) (hf : Integrable f) (he : ∀ y, f (-y) = f y) (hh : Integrable (cosHat f)) (w : Space d) :
    cpi d * cosHat (cosHat f) w = f w := by
  have h2 : (0 : ℝ) < 2 * Real.pi := by positivity
  have h3 : Integrable fun ξ : Space d => cosHat f ((2 * Real.pi) • ξ) := hh.comp_smul h2.ne'
  have hF : 𝓕 (fun y => (f y : ℂ)) = fun ξ => (cosHat f ((2 * Real.pi) • ξ) : ℂ) := funext (fourier_eq_cosHat hf he)
  have h1 := Continuous.fourierInv_fourier_eq (f := fun y => (f y : ℂ)) (Complex.continuous_ofReal.comp hc) hf.ofReal (by rw [hF]; exact h3.ofReal)
  have h4 := congrFun h1 w
  rw [hF, Real.fourierInv_eq_fourier_neg, fourier_eq_cosHat h3 (fun y => by rw [smul_neg, cosHat_neg]), smul_neg, cosHat_neg] at h4
  have h5 := Complex.ofReal_injective h4
  rw [← h5]
  simp only [cosHat]
  rw [← integral_comp_two_pi (fun ζ => (∫ y, f y * Real.cos ⟪y, ζ⟫) * Real.cos ⟪ζ, w⟫)]
  simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real]

end NonposCharge.Proofs.S13Res
