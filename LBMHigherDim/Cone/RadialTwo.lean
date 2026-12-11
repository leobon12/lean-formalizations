import GMCTilings.Cone.Discharged
import GMCTilings.Field.ConeInput
import GMCTilings.Rerooting.TwoSided
import LBMHigherDim.Sphere.TwoDim
import Mathlib

/-!
# `RadialInput` of the radial law in every dimension `d ≥ 2` (blueprint L5, Lemma L5.11, proof; Lemma L4.8(e))

GMCTilings proves `Cone.RadialInput (lgfRadialLaw d)` for `d ≥ 3` (`radialInput_lgfRadialLaw`). For `d = 2` the radial law is the
two-sided Wiener law (`lgfRadialLaw_two'`), and its `RadialInput` is checked here: shift invariance (GMCTilings
`Rerooting.map_pathShift_wiener`), sublinearity, Gaussian marginals of variance `|t|`, and `E sup_{[-1,0]} S² ≤ 4` (Doob, through
GMCTilings' `lintegral_iSupSq_le_of_preBrownian` for the reversed increments).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open GMCTilings

/-- The two-sided Wiener law satisfies GMCTilings' `RadialInput`. -/
theorem radialInput_twoSidedWienerLaw : Cone.RadialInput twoSidedWienerLaw := by
  have hB := isBMPath_id
  have hprob : IsProbabilityMeasure twoSidedWienerLaw := hB.isProbabilityMeasure
  have hev : ∀ t : ℝ, Measurable fun f : C(ℝ, ℝ) => f t := fun t => (continuous_eval_const t).measurable
  refine ⟨hprob, ?_, Rerooting.map_pathShift_wiener, ?_, ⟨0, fun t => ?_⟩, ?_⟩
  · simpa using hB.zero
  · filter_upwards [hB.ae_sublinear] with S hS
    exact (Cone.isSublinear_iff_tendsto S).2 (Sublinear.tendsto_cocompact hS)
  · refine ⟨(|t|).toNNReal, ?_, by simp⟩
    have hG : HasGaussianLaw (fun f : C(ℝ, ℝ) => f t) twoSidedWienerLaw := by
      simpa using hB.gaussian.hasGaussianLaw_eval t
    have := hG.map_eq_gaussianReal
    have hm : ∫ f : C(ℝ, ℝ), f t ∂twoSidedWienerLaw = 0 := by simpa using hB.centered t
    have hv : Var[fun f : C(ℝ, ℝ) => f t; twoSidedWienerLaw] = |t| := by
      have h1 := hB.covariance_eq t t
      simp only [id, sub_self, abs_zero, sub_zero] at h1
      rw [← covariance_self (hev t).aemeasurable, h1]
      ring
    rw [hm, hv] at this
    exact this
  · refine ⟨supBack, continuous_supBack.measurable, fun S u hu => abs_le_supBack S hu, ?_⟩
    rw [memLp_two_iff_integrable_sq continuous_supBack.measurable.aestronglyMeasurable]
    refine ⟨(continuous_supBack.measurable.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun S => sq_nonneg _)]
    -- the reversed increments `τ ↦ S(-τ) - S(0)` form a pre-Brownian motion
    have hpre := isPreBrownianReal_incrProc hB 0 (σ := -1) (by simp)
    have hmeas := measurable_incrProc hB 0 (-1)
    have hR := lintegral_iSupSq_le_of_preBrownian hpre hmeas (continuous_incrProc _ (-1)) 1
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) (lt_of_le_of_lt hR (by norm_num))
    filter_upwards [hB.zero] with S h0
    refine (ofReal_supBack_sq_le S).trans (iSup₂_le fun t ht => ?_)
    let τ : ℝ≥0 := ⟨t, ht.1⟩
    have hτ : τ ≤ 1 := by rw [← NNReal.coe_le_coe]; exact ht.2
    have := ParameterizedWalk.ofReal_sq_le_iSupSq (incrProc id 0 (-1)) hτ S
    have e : incrProc id 0 (-1) τ S = -pathRev S t := by
      simp only [id] at h0
      show S (0 + -1 * t) - S 0 = - -S (-t)
      rw [h0]; ring_nf
    rw [e, neg_sq] at this
    exact this

/-- `RadialInput (lgfRadialLaw d)` for every `d ≥ 2`. -/
theorem radialInput_lgfRadialLaw' {d : ℕ} (hd : 2 ≤ d) : Cone.RadialInput (lgfRadialLaw d) := by
  rcases eq_or_lt_of_le hd with rfl | hd3
  · rw [lgfRadialLaw_two', Copy.twoSidedWienerLaw_eq]
    exact radialInput_twoSidedWienerLaw
  · exact radialInput_lgfRadialLaw (by omega)

/-- `RecordLaw (lgfRadialLaw d) κ` for every `d ≥ 2` and `κ > 0`. -/
theorem recordLaw_lgfRadialLaw {d : ℕ} (hd : 2 ≤ d) {κ : ℝ} (hκ : 0 < κ) : Cone.RecordLaw (lgfRadialLaw d) κ :=
  (radialInput_lgfRadialLaw' hd).recordLaw hκ

end LBMHigherDim
