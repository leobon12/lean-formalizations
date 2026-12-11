import LBMHigherDim.DMS.LastZero

/-!
# The conditioned law of [DMS21, Remark 4.4]: existence (block DMS)

Blueprint L5B, Theorem L5B.8(b): [DMS21]'s last-zero construction `dmsCondLaw κ` satisfies (C1)–(C3) of Definition L5B.2.

* `ae_exists_last`: `W`-a.s., for every `ε > 0`, the path `−w` (level `0`) has a last downcrossing;
* `ae_bddAbove_lastZero`: the last zero is a.s. finite ((F1), second conjunct);
* `map_postY_negPath`: `Law(Ŷ) = Law(B − κ· | B − κ· < ε)` (Lemma L5B.7(b) with `A = 1`);
* `map_reflectE_cond`: `ε − ·` maps it to `𝐂^ε_κ`;
* **`isDMSConditionedLaw_dmsCondLaw`**.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim
namespace DMS

open BouRabeeGwynne

variable {κ ε : ℝ}

theorem upT_zero_ne_top_of_zero {y ε : ℝ} (hy : y ≤ 0) {w : C(ℝ≥0, ℝ)} (hw : w 0 = 0) :
    upT κ y ε 0 w ≠ ⊤ := by
  refine (lt_of_le_of_lt (hitLeAfter_le (V := ndrPath κ) (S := fun _ => 0) (u := 0) le_rfl ?_)
    ENNReal.coe_lt_top).ne
  simp [hw, hy]

/-- `W`-a.s.: `w_0 = 0`, `−w − κ· → −∞`, and for every `ε > 0` the path `−w` has a last downcrossing at level `0`. -/
theorem ae_exists_last (hκ : 0 < κ) :
    ∀ᵐ w ∂realWienerLaw, w 0 = 0 ∧ Tendsto (drPath κ (negPath w)) atTop atBot ∧ ∀ ε, 0 < ε →
      ∃ k, downT κ 0 ε k (negPath w) ≠ ⊤ ∧ upT κ 0 ε (k + 1) (negPath w) = ⊤ := by
  filter_upwards [ae_realWiener_zero, ae_tendsto_div_realWiener] with w h0 hw
  have hX : Tendsto (drPath κ (negPath w)) atTop atBot := by
    refine tendsto_drPath_of_div hκ ?_
    simpa [neg_div] using hw.neg
  refine ⟨h0, hX, fun ε hε => exists_last hε hX (upT_zero_ne_top_of_zero le_rfl (by simp [h0]))⟩

/-- (F1), second conjunct: the last zero of `B̃ + κ·` is a.s. finite. -/
theorem ae_bddAbove_lastZero (hκ : 0 < κ) :
    ∀ᵐ w ∂realWienerLaw, BddAbove {t : ℝ≥0 | w t + κ * t = 0} := by
  filter_upwards [ae_exists_last hκ] with w hw
  obtain ⟨k, hk⟩ := hw.2.2 1 one_pos
  exact (lastZeroDrift_eq one_pos hk).1

/-- **Lemma L5B.7(b) with `A = 1`, `y = 0`**: the increments after the first passage at `−ε` following the last exit from
`[0, ∞)` have the law of `B − κ·` conditioned to stay below `ε`. -/
theorem map_postY (hκ : 0 < κ) (hε : 0 < ε) :
    realWienerLaw.map (postY κ 0 ε) = ProbabilityTheory.cond (realWienerLaw.map (drPath κ)) (belowPaths ε) := by
  have hE : ∀ᵐ w ∂realWienerLaw, w ∈ {w : C(ℝ≥0, ℝ) | upT κ 0 ε 0 w ≠ ⊤} := by
    filter_upwards [ae_realWiener_zero] with w hw
    exact upT_zero_ne_top_of_zero le_rfl hw
  have hEu : realWienerLaw.restrict {w : C(ℝ≥0, ℝ) | upT κ 0 ε 0 w ≠ ⊤} = realWienerLaw :=
    Measure.restrict_eq_self_of_ae_mem hE
  ext B hB
  have h := lintegral_postY (κ := κ) (y := 0) (ε := ε) hε (A := fun _ => 1) (A' := fun _ _ => 1)
    (fun _ => measurable_const) (fun _ _ _ _ => rfl) (ae_tendsto_drPath hκ)
    (map_drPath_belowPaths_ne_zero hκ hε) (b := B.indicator 1) (measurable_one.indicator hB)
  simp only [one_mul, hEu, lintegral_const, measure_univ, mul_one] at h
  rw [Measure.map_apply (measurable_postY κ 0 ε) hB, ← lintegral_indicator_one hB, ← h,
    ← lintegral_indicator_one (measurable_postY κ 0 ε hB)]
  rfl

/-- `ε − ·` maps `Law(B − κ· | B − κ· < ε)` to `𝐂^ε_κ = ℙ^κ_ε(· | 𝒰⁺)`. -/
theorem map_reflectE_cond (κ ε : ℝ) :
    (ProbabilityTheory.cond (realWienerLaw.map (drPath κ)) (belowPaths ε)).map (reflectE ε) = condDriftLaw κ ε := by
  have hR := measurable_reflectE ε
  have hpre : reflectE ε ⁻¹' posPaths = belowPaths ε := by
    ext f; simp only [mem_preimage, posPaths, belowPaths, mem_ofPred_eq, reflectE, ContinuousMap.coe_mk, sub_pos]
  have hmap : (realWienerLaw.map (drPath κ)).map (reflectE ε) = driftBMLaw κ ε := by
    rw [Measure.map_map hR (measurable_drPath κ), driftBMLaw]
    conv_lhs => rw [← map_negPath_realWienerLaw]
    rw [Measure.map_map (hR.comp (measurable_drPath κ)) measurable_negPath]
    congr 1
    funext w; ext v
    simp only [Function.comp_apply, reflectE, drPath_apply, negPath_apply, driftPath, ContinuousMap.coe_mk]
    ring
  rw [condDriftLaw, ← hmap, ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.map_smul, ← hpre,
    Measure.restrict_map hR measurableSet_posPaths, Measure.map_apply hR measurableSet_posPaths]
  exact hR.aemeasurable

theorem measurableSet_startPos : MeasurableSet {Z : C(ℝ≥0, ℝ) | Z 0 = 0 ∧ ∀ t, 0 < t → 0 < Z t} := by
  have e : {Z : C(ℝ≥0, ℝ) | Z 0 = 0 ∧ ∀ t, 0 < t → 0 < Z t} = {Z | Z 0 = 0} ∩
      ⋂ n : ℕ, {Z : C(ℝ≥0, ℝ) | MapsTo Z (Icc (1 / ((n : ℝ≥0) + 1)) ((n : ℝ≥0) + 1)) (Ioi 0)} := by
    ext Z
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, MapsTo, mem_Icc, mem_Ioi]
    refine and_congr Iff.rfl ⟨fun h n t ht => h t (lt_of_lt_of_le (by positivity) ht.1), fun h t ht => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max t t⁻¹)
    refine h n (show 1 / ((n : ℝ≥0) + 1) ≤ t ∧ t ≤ (n : ℝ≥0) + 1 from ⟨?_, ?_⟩)
    · rw [one_div]
      refine inv_le_of_inv_le₀ ht ?_
      exact (le_max_right _ _).trans (hn.le.trans (le_add_of_nonneg_right zero_le_one))
    · exact (le_max_left _ _).trans (hn.le.trans (le_add_of_nonneg_right zero_le_one))
  rw [e]
  refine (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const).inter
    (MeasurableSet.iInter fun n => ?_)
  exact (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc isOpen_Ioi).measurableSet

/-- **Theorem L5B.8(b)** (blueprint L5B; [DMS21, Remark 4.4], existence): [DMS21]'s last-zero construction satisfies
(C1)–(C3). -/
theorem isDMSConditionedLaw_dmsCondLaw (hκ : 0 < κ) : IsDMSConditionedLaw κ (dmsCondLaw κ) where
  isProb := (Measure.isProbabilityMeasure_map_iff (measurable_postLastZero κ).aemeasurable).2 inferInstance
  start_pos := by
    rw [dmsCondLaw, ae_map_iff (measurable_postLastZero κ).aemeasurable measurableSet_startPos]
    filter_upwards [ae_exists_last hκ] with w hw
    obtain ⟨k, hk⟩ := hw.2.2 1 one_pos
    exact postLastZero_pos one_pos hk
  reach ε hε := by
    rw [dmsCondLaw, ae_map_iff (measurable_postLastZero κ).aemeasurable
      (measurableSet_lt (measurable_hitTime ε) measurable_const)]
    filter_upwards [ae_exists_last hκ] with w hw
    obtain ⟨k, hk⟩ := hw.2.2 ε hε
    show hitTime ε (postLastZero κ w) < ⊤
    rw [hitTime_postLastZero hε hk]; exact ENNReal.coe_lt_top
  after_aemeasurable ε _ := (measurable_shiftAtHit ε).aemeasurable
  after ε hε := by
    rw [dmsCondLaw, Measure.map_map (measurable_shiftAtHit ε) (measurable_postLastZero κ)]
    have hae : (shiftAtHit ε ∘ postLastZero κ) =ᵐ[realWienerLaw] (reflectE ε ∘ postY κ 0 ε) ∘ negPath := by
      filter_upwards [ae_exists_last hκ] with w hw
      obtain ⟨k, hk⟩ := hw.2.2 ε hε
      exact shiftAtHit_postLastZero hε hk
    rw [Measure.map_congr hae,
      ← Measure.map_map ((measurable_reflectE ε).comp (measurable_postY κ 0 ε)) measurable_negPath,
      map_negPath_realWienerLaw, ← Measure.map_map (measurable_reflectE ε) (measurable_postY κ 0 ε),
      map_postY hκ hε, map_reflectE_cond]

end DMS
end LBMHigherDim
