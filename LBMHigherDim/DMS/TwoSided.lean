import LBMHigherDim.DMS.Unique
import GMCTilings.Cone.Discharged
import GMCTilings.Field.ConeInput
import GMCTilings.Rerooting.TwoSided
import LBMHigherDim.Sphere.TwoDim

/-!
# The two-sided Wiener law: record law, reflection, product form (block DMS)

Blueprint L5B, Definition L5B.1(b),(c), Lemma L5B.11(a). `P⋆_{2,κ} = coneRadialLaw 2 κ` is GMCTilings' Palm law of the
two-sided Wiener law (`lgfRadialLaw_two'`, block SPHERE).

* `radialInput_twoSidedWienerLaw_dms`, `recordLaw_twoSidedWienerLaw`: GMCTilings' `RadialInput`/`RecordLaw` of
  `twoSidedWienerLaw`. (This duplicates LBM-CONE's `radialInput_twoSidedWienerLaw` of the not yet landed
  `Cone/RadialTwo.lean`, under another name; it can be replaced by it at landing.)
* `coneRadialLaw_two_eq`: `coneRadialLaw 2 κ = palmLaw twoSidedWienerLaw κ`;
* `map_pathRev_twoSidedWienerLaw`: the point reflection `𝖨ω(t) = −ω(−t)` (GMCTilings' `pathRev`) preserves the law;
* `lintegral_twoSidedWienerLaw`: `∫ G dW₂ = ∫∫ G(twoSidedPath (w₁, w₂)) dW(w₁) dW(w₂)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim
namespace DMS

open GMCTilings BouRabeeGwynne

/-- The two-sided Wiener law satisfies GMCTilings' `RadialInput` (copy of LBM-CONE's `radialInput_twoSidedWienerLaw`). -/
theorem radialInput_twoSidedWienerLaw_dms : Cone.RadialInput twoSidedWienerLaw := by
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

theorem recordLaw_twoSidedWienerLaw {κ : ℝ} (hκ : 0 < κ) : Cone.RecordLaw twoSidedWienerLaw κ :=
  radialInput_twoSidedWienerLaw_dms.recordLaw hκ

/-- `P⋆_{2,κ}` is the Palm law of the two-sided Wiener law. -/
theorem coneRadialLaw_two_eq (κ : ℝ) : coneRadialLaw 2 κ = Cone.palmLaw twoSidedWienerLaw κ := by
  rw [Cone.coneRadialLaw_eq_palmLaw, lgfRadialLaw_two', Copy.twoSidedWienerLaw_eq]

theorem measurable_pathRev : Measurable (pathRev : C(ℝ, ℝ) → C(ℝ, ℝ)) :=
  ContinuousMap.measurable_iff_eval.2 fun t => (ContinuousMap.measurable_eval (-t)).neg

theorem pathRev_twoSidedPath (w : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) :
    pathRev (GMCTilings.twoSidedPath w) = GMCTilings.twoSidedPath (negPath w.2, negPath w.1) := by
  ext t
  simp only [pathRev, ContinuousMap.coe_mk, GMCTilings.twoSidedPath_apply, negPath_apply, neg_neg]
  ring

/-- **Lemma L5B.11(a)** (blueprint L5B): `𝖨_# W₂ = W₂`. -/
theorem map_pathRev_twoSidedWienerLaw : twoSidedWienerLaw.map pathRev = twoSidedWienerLaw := by
  have hsn : Measurable fun p : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) => (negPath p.2, negPath p.1) :=
    (measurable_negPath.comp measurable_snd).prodMk (measurable_negPath.comp measurable_fst)
  rw [twoSidedWienerLaw, Measure.map_map measurable_pathRev GMCTilings.measurable_twoSidedPath]
  have e : pathRev ∘ GMCTilings.twoSidedPath = GMCTilings.twoSidedPath ∘ fun p : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) => (negPath p.2, negPath p.1) :=
    funext pathRev_twoSidedPath
  rw [e, ← Measure.map_map GMCTilings.measurable_twoSidedPath hsn]
  congr 1
  have e2 : (fun p : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) => (negPath p.2, negPath p.1)) =
      Prod.map negPath negPath ∘ Prod.swap := rfl
  rw [e2, ← Measure.map_map (measurable_negPath.prodMap measurable_negPath) measurable_swap, Measure.prod_swap,
    ← Measure.map_prod_map _ _ measurable_negPath measurable_negPath, map_negPath_realWienerLaw]

/-- `∫ G dW₂ = ∫∫ G(GMCTilings.twoSidedPath (w₁, w₂)) dW(w₁) dW(w₂)`. -/
theorem lintegral_twoSidedWienerLaw {G : C(ℝ, ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, G ω ∂twoSidedWienerLaw =
      ∫⁻ w₂, ∫⁻ w₁, G (GMCTilings.twoSidedPath (w₁, w₂)) ∂realWienerLaw ∂realWienerLaw := by
  rw [twoSidedWienerLaw, lintegral_map hG GMCTilings.measurable_twoSidedPath]
  exact lintegral_prod_symm (fun a => G (GMCTilings.twoSidedPath a))
    (hG.comp GMCTilings.measurable_twoSidedPath).aemeasurable

end DMS
end LBMHigherDim
