import PositiveQMetric.Field.WholeSpace
import HigherDimLQGMetric.Sphere.Avg
import HigherDimLQGMetric.Sphere.Var
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Exact Gaussian laws of sphere-average increments (Lemma 2.1, (2.5))

Shared by the F-0 bridges for §§11, 12. For every whole-space LGF `h` (in particular every copy
of the sphere-pinned field `h` of (2.3)) and positive radii, the increment
`h_r(z) − h_R(w)` is centred Gaussian with the **deterministic** variance
`sphereIncrementVariance d r R z w` (it does not depend on the copy), and
`|sphereIncrementVariance d r R z w − log(R/r)|` is bounded uniformly for
`0 < r ≤ R`, `‖z − w‖ ≤ L R`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace PositiveQMetric.Bridges

open HigherDimLQGMetric

/-- The exact variance of `h_r(z) − h_R(w)` for a whole-space LGF (`HigherDimLQGMetric`'s
closed formula). -/
def sphereIncrementVariance (d : ℕ) (r R : ℝ) (z w : Space d) : ℝ :=
  Real.log (R / r) + 2 * sphEnergy d -
    2 * ∫ u, sphPot d (R⁻¹ • (z + r • u - w)) ∂(unitSphereProb d)

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Distribution d}

/-- `h_r(z) − h_R(w) ~ N(0, sphereIncrementVariance d r R z w)` for every whole-space LGF. -/
theorem hasLaw_sphereAvg_sub (hd : 2 ≤ d) (hh : IsWholeSpaceLGF h P) {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) (z w : Space d) :
    HasLaw (fun ω => sphereAvg (h ω) r z - sphereAvg (h ω) R w)
      (gaussianReal 0 (sphereIncrementVariance d r R z w).toNNReal) P := by
  have := hh.gaussian.isProbabilityMeasure
  obtain ⟨hG, h0⟩ := hh.hasGaussianLaw_sphereAvg_sub hd hr hR z w
  refine ⟨hG.aemeasurable, ?_⟩
  rw [hG.map_eq_gaussianReal, h0, hh.variance_sphereAvg_sub_eq hd hr hR z w]
  rfl

/-- The uniform comparison of the exact increment variance with `log(R/r)`. -/
theorem exists_abs_sphereIncrementVariance_sub_log_le (hd : 2 ≤ d) (L : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {r R : ℝ}, 0 < r → r ≤ R → ∀ z w : Space d, ‖z - w‖ ≤ L * R →
      |sphereIncrementVariance d r R z w - Real.log (R / r)| ≤ K := by
  obtain ⟨K, hK⟩ := exists_abs_variance_sphereAvg_sub_sub_log_le (d := d) hd L
  have hh := (normLGFLaw_spec d hd).2.1
  have := (normLGFLaw_spec d hd).1
  refine ⟨max K 0, le_max_right _ _, fun {r R} hr hrR z w hzw => ?_⟩
  have hb := hK hh.1 hr hrR z w hzw
  rw [hh.1.variance_sphereAvg_sub_eq hd hr (hr.trans_le hrR) z w] at hb
  exact hb.trans (le_max_left _ _)

end PositiveQMetric.Bridges
