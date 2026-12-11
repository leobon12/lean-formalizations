import PositiveQMetric.Prelim.E21StationaryIncrement
import PositiveQMetric.Prelim.E21StationaryComparison

/-! The difference `X_t − H_t` of the stationary convolution and sharp fields at
the same cutoff `a = 2^(-t)`: its white-noise integrand
`cv_t z − bandVec K a 1 z` has bounded squared norm (P3) and cutoff-scale
squared increments (P2 together with the sharp increment bound). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory
open scoped NNReal

namespace PositiveQMetric

/-- Bounded variance and cutoff-scale increments of the integrand of `X_t − H_t`. -/
theorem stationary_sharp_difference_bounds {d : ℕ} [NeZero d] (K : NoiseKernel d)
    (ρ : Mollifier d) :
    ∃ V₁ L' : ℝ, 0 < V₁ ∧ 0 < L' ∧ ∀ t : ℝ≥0, ∀ z w : Space d,
      ‖convolutionVector K ⟨1, zero_lt_one⟩ ρ (dyadicScale t) z -
          HigherDimLFPP.bandVec K.1 (dyadicScale t).1 1 z‖ ^ 2 ≤ V₁ ∧
      ‖(convolutionVector K ⟨1, zero_lt_one⟩ ρ (dyadicScale t) z -
          HigherDimLFPP.bandVec K.1 (dyadicScale t).1 1 z) -
        (convolutionVector K ⟨1, zero_lt_one⟩ ρ (dyadicScale t) w -
          HigherDimLFPP.bandVec K.1 (dyadicScale t).1 1 w)‖ ^ 2 ≤
        L' * ‖z - w‖ ^ 2 / (dyadicScale t).1 ^ 2 := by
  obtain ⟨L, hL, hincX⟩ := convolutionVector_sub_norm_sq_le K ρ
  obtain ⟨V₁, hV₁, hdiff⟩ := convolutionVector_sub_bandVec_norm_sq_le K ρ
  obtain ⟨L₀, hL₀, hband⟩ := HigherDimLFPP.exists_norm_bandVec_sub_sq_le K.2
  let L' := 2 * L + 2 * L₀ + 1
  refine ⟨V₁, L', hV₁, by positivity, fun t z w => ⟨?_, ?_⟩⟩
  · have ha1 := dyadicScale_le_one t
    have ha := (dyadicScale t).2
    exact hdiff (dyadicScale t) (dyadicScale t) ha1 le_rfl (by linarith) z
  · let a := (dyadicScale t).1
    have ha : 0 < a := (dyadicScale t).2
    have hsq : ∀ x y : WhiteNoiseIndex d, ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
      intro x y
      nlinarith [norm_sub_le x y, norm_nonneg (x - y), sq_nonneg (‖x‖ - ‖y‖),
        norm_nonneg x, norm_nonneg y]
    rw [show (convolutionVector K ⟨1, zero_lt_one⟩ ρ (dyadicScale t) z -
          HigherDimLFPP.bandVec K.1 a 1 z) -
        (convolutionVector K ⟨1, zero_lt_one⟩ ρ (dyadicScale t) w -
          HigherDimLFPP.bandVec K.1 a 1 w) =
        (convolutionVector K ⟨1, zero_lt_one⟩ ρ (dyadicScale t) z -
          convolutionVector K ⟨1, zero_lt_one⟩ ρ (dyadicScale t) w) -
        (HigherDimLFPP.bandVec K.1 a 1 z - HigherDimLFPP.bandVec K.1 a 1 w) by abel]
    refine (hsq _ _).trans ?_
    have h1 := hincX (dyadicScale t) (dyadicScale_le_one t) z w
    have h2 := hband a ha 1 z w
    have hq : 0 ≤ ‖z - w‖ ^ 2 / a ^ 2 := by positivity
    have e1 : L * ‖z - w‖ ^ 2 / a ^ 2 = L * (‖z - w‖ ^ 2 / a ^ 2) := by ring
    have e2 : L₀ * ‖z - w‖ ^ 2 / a ^ 2 = L₀ * (‖z - w‖ ^ 2 / a ^ 2) := by ring
    have e3 : L' * ‖z - w‖ ^ 2 / a ^ 2 = L' * (‖z - w‖ ^ 2 / a ^ 2) := by ring
    change _ ≤ L' * ‖z - w‖ ^ 2 / a ^ 2
    rw [e1] at h1; rw [e2] at h2; rw [e3]
    dsimp [L']
    nlinarith

end PositiveQMetric

#print axioms PositiveQMetric.stationary_sharp_difference_bounds
