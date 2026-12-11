import LBMHigherDim.DMS.PalmPast

/-!
# The radial identification: `𝐐_κ = P⋆_{2,κ}` (block DMS; target LBM-F (F2))

Blueprint L5B, Proposition L5B.13 ((C1), (C2)) and Theorem L5B.14. Under `P⋆`, the reversed past `Z_s = ω(−s) + κs`
satisfies (C1)–(C3) (`isDMSConditionedLaw_palm`), so it has the law `𝐂_κ` (Theorem L5B.8(a)); the future is a Brownian
motion independent of it (Lemma L5B.12); and `ω = 𝗀_κ(ω|_{[0,∞)}, Z)` when `ω(0) = 0`. Hence
`P⋆ = (𝗀_κ)_#(W ⊗ 𝐂_κ) = 𝐐_κ`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim
namespace DMS

open GMCTilings GMCTilings.Cone BouRabeeGwynne

variable {κ : ℝ}

/-- **Proposition L5B.13** (blueprint L5B): under `P⋆`, `Z_s = ω(−s) + κs` satisfies (C1)–(C3). -/
theorem isDMSConditionedLaw_palm (hκ : 0 < κ) : IsDMSConditionedLaw κ ((palmStar κ).map (zPath κ)) := by
  have hR := recordLaw_twoSidedWienerLaw hκ
  have hP : IsProbabilityMeasure (palmStar κ) := hR.isProbabilityMeasure_palmLaw
  have hZ := (measurable_zPath κ).aemeasurable (μ := palmStar κ)
  refine ⟨(Measure.isProbabilityMeasure_map_iff hZ).2 hP, ?_, ?_, fun ε _ => (measurable_shiftAtHit ε).aemeasurable,
    fun ε hε => ?_⟩
  · rw [ae_map_iff hZ measurableSet_startPos]
    filter_upwards [hR.ae_zero_palmLaw, hR.ae_pos_palmLaw] with ω h0 hpos
    refine ⟨by simp [h0], fun s hs => ?_⟩
    have := hpos (-(s : ℝ)) (by simp only [Left.neg_neg_iff, NNReal.coe_pos]; exact hs)
    simp only [zPath_apply]
    linarith
  · intro ε hε
    rw [ae_map_iff hZ (measurableSet_lt (measurable_hitTime ε) measurable_const)]
    filter_upwards [hR.ae_zero_palmLaw, hR.ae_sublinear_palmLaw] with ω h0 hsub
    obtain ⟨C, hC⟩ := hsub (κ / 2) (by linarith)
    set s : ℝ≥0 := (2 * (|C| + ε) / κ + 1).toNNReal
    have hs : (s : ℝ) = 2 * (|C| + ε) / κ + 1 := Real.coe_toNNReal _ (by positivity)
    have hZ0 : zPath κ ω 0 = 0 := by simp [h0]
    have hZs : ε < zPath κ ω s := by
      have h1 := hC (-(s : ℝ))
      rw [abs_neg, abs_of_nonneg (NNReal.coe_nonneg s)] at h1
      have h2 := neg_abs_le (ω (-(s : ℝ)))
      have h3 : κ * (s : ℝ) = 2 * (|C| + ε) + κ := by rw [hs]; field_simp
      simp only [zPath_apply]
      nlinarith [le_abs_self C]
    exact lt_of_le_of_lt (hitTime_le_of_lt hZ0 hε hZs) ENNReal.coe_lt_top
  · ext Γ hΓ
    rw [Measure.map_apply (measurable_shiftAtHit ε) hΓ, Measure.map_apply (measurable_zPath κ)
      ((measurable_shiftAtHit ε) hΓ)]
    exact palm_shiftAtHit hκ hε hΓ

/-- `Law_{P⋆}(Z) = 𝐂_κ` (Proposition L5B.13 and Theorem L5B.8(a)). -/
theorem map_zPath_palm (hκ : 0 < κ) : (palmStar κ).map (zPath κ) = dmsCondLaw κ :=
  isDMSConditionedLaw_unique (isDMSConditionedLaw_palm hκ) (isDMSConditionedLaw_dmsCondLaw hκ)

/-- `Law_{P⋆}(ω|_{[0,∞)}, Z) = W ⊗ 𝐂_κ` (Lemma L5B.12 and Proposition L5B.13). -/
theorem map_fwd_zPath_palm (hκ : 0 < κ) :
    (palmStar κ).map (fun ω => (fwdPath ω, zPath κ ω)) = realWienerLaw.prod (dmsCondLaw κ) := by
  have hC : IsProbabilityMeasure (dmsCondLaw κ) := (isDMSConditionedLaw_dmsCondLaw hκ).isProb
  have hm : Measurable fun ω => (fwdPath ω, zPath κ ω) := measurable_fwdPath.prodMk (measurable_zPath κ)
  refine (Measure.prod_eq fun A B hA hB => ?_).symm
  rw [Measure.map_apply hm (hA.prod hB), ← map_zPath_palm hκ, Measure.map_apply (measurable_zPath κ) hB]
  exact palm_fwd_indep hκ hA hB

/-- `𝗀_κ(ω|_{[0,∞)}, Z^ω) = ω` when `ω(0) = 0` (proof of Theorem L5B.14). -/
theorem dmsGlue_fwd_zPath {ω : C(ℝ, ℝ)} (h0 : ω 0 = 0) : dmsGlue κ (fwdPath ω, zPath κ ω) = ω := by
  ext t
  simp only [dmsGlue, ContinuousMap.coe_mk, fwdPath_apply, zPath_apply, NNReal.coe_zero, neg_zero, h0, mul_zero,
    add_zero, sub_zero]
  rcases le_total 0 t with ht | ht
  · rw [Real.coe_toNNReal _ ht, Real.toNNReal_of_nonpos (by linarith : -t ≤ 0), min_eq_right ht]
    simp [h0]
  · rw [Real.toNNReal_of_nonpos ht, Real.coe_toNNReal _ (by linarith : 0 ≤ -t), min_eq_left ht]
    simp only [NNReal.coe_zero, h0, neg_neg]
    ring

/-- **Theorem L5B.14** (blueprint L5B; target LBM-F, (F2)): `𝐐_κ = P⋆_{2,κ}`, i.e. `dmsRadialLaw κ = coneRadialLaw 2 κ`. -/
theorem dmsRadialLaw_eq_coneRadialLaw (hκ : 0 < κ) : dmsRadialLaw κ = coneRadialLaw 2 κ := by
  have hR := recordLaw_twoSidedWienerLaw hκ
  have hm : Measurable fun ω => (fwdPath ω, zPath κ ω) := measurable_fwdPath.prodMk (measurable_zPath κ)
  rw [coneRadialLaw_two_eq, dmsRadialLaw, ← map_fwd_zPath_palm hκ, Measure.map_map (measurable_dmsGlue κ) hm]
  conv_rhs => rw [← Measure.map_id (μ := palmLaw twoSidedWienerLaw κ)]
  refine Measure.map_congr ?_
  filter_upwards [hR.ae_zero_palmLaw] with ω h0
  exact dmsGlue_fwd_zPath h0

end DMS
end LBMHigherDim
