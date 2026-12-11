import PositiveQMetric.Prelim.E22PinningInput
import PositiveQMetric.Field.FineSphere
import PositiveQMetric.Field.Stationary

/-! Lemma 2.6, pinning and large-scale correction: for F-0's actual source
objects (fine field `F`, point-anchored coarse field `g`, sphere-pinned
`h = H_{0,∞} + g − (H_{0,∞} + g)(σ)`), the mollified pinned field is, for every
outcome, point and cutoff,
`h * ρ_ε = X_t + ∫ g(· − y) ρ_ε(y) dy − (H_{0,∞} + g)(σ)`,
and the correction terms have the fixed compact Gaussian tails of Lemma 2.1
(F-0's `joint_coarse_sphere_tail`). The conclusion is the predicate
`E22PinningInput` consumed by E-22's Lemma 2.7. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric
open scoped NNReal ENNReal
open HigherDimLQGMetric (addConst sphereAvg ofCont)

namespace PositiveQMetric

/-- The pinned/stationary identity (2.3) after mollification and the Lemma 2.1
tails, in the form `E22PinningInput`. Here `ν n = ρ_{2^-n}(y) dy`. -/
theorem pinning_correction_input {d : ℕ} [NeZero d] (hd : 2 ≤ d) (K : NoiseKernel d)
    (ρ : Mollifier d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) {F : Ω → Distribution d}
    {g : Ω → C(Space d, ℝ)} (hg : IsCoarseVersion P W K (fun x ω => g ω x))
    (hH : IsPrePinnedVersion P W K (fineCoarseSum F g)) {R : ℝ} (hR : 0 ≤ R) :
    ∃ T : ℝ, 0 < T ∧ E22PinningInput P
      (fun n z ω => stationaryField ρ (n : ℝ≥0) (F ω) z)
      (fun n z ω => mollify ρ (dyadicScale (n : ℝ≥0)) (spherePinnedField F g ω) z)
      (fun n => volume.withDensity fun y => ENNReal.ofReal (mollifierAt ρ (dyadicScale n) y))
      (fun z ω => g ω z) (fun ω => sphereAvg (fineCoarseSum F g ω) 1 0) R T := by
  obtain ⟨rρ, hrρ0, hrρ⟩ : ∃ r : ℝ, 0 < r ∧ ∀ v : Space d, r ≤ ‖v‖ → ρ.1 v = 0 := by
    obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Space d)).1
      ρ.1.hasCompactSupport.isCompact.isBounded
    refine ⟨max r 0 + 1, by positivity, fun v hv => ?_⟩
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have h1 := hr hmem
    rw [mem_closedBall, dist_zero_right] at h1
    linarith [le_max_left r 0]
  refine ⟨rρ, hrρ0, ?_, ?_, ?_, ?_⟩
  · -- probability measures
    intro n
    let ε := dyadicScale (n : ℝ≥0)
    have hε0 : 0 < ε.1 := ε.2
    have hnn : ∀ y, 0 ≤ mollifierAt ρ ε y := fun y =>
      mul_nonneg (inv_nonneg.mpr (pow_nonneg hε0.le _)) (ρ.2.1 _)
    have hcont : Continuous (mollifierAt ρ ε) :=
      continuous_const.mul (ρ.1.continuous.comp (continuous_const_smul _))
    have hsupp : HasCompactSupport (mollifierAt ρ ε) := by
      have hs := ρ.1.hasCompactSupport.comp_homeomorph
        (Homeomorph.smulOfNeZero ε.1⁻¹ (inv_ne_zero hε0.ne'))
      exact hs.mul_left
    have hint : Integrable (mollifierAt ρ ε) := hcont.integrable_of_hasCompactSupport hsupp
    have hmass : ∫ y, mollifierAt ρ ε y = 1 := by
      have h := integral_mollifierTest ρ ε 0
      simp only [mollifierTest_apply] at h
      rw [← h]
      simp only [mollifierAt]
      rw [integral_const_mul, integral_const_mul]
      congr 1
      rw [← integral_neg_eq_self (fun y => ρ.1 (ε.1⁻¹ • y))]
      simp only [zero_sub]
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn), hmass,
      ENNReal.ofReal_one]
  · -- support
    intro n
    let ε := dyadicScale (n : ℝ≥0)
    have hε0 : 0 < ε.1 := ε.2
    have hε1 : ε.1 ≤ 1 := dyadicScale_le_one _
    have hcont : Continuous (mollifierAt ρ ε) :=
      continuous_const.mul (ρ.1.continuous.comp (continuous_const_smul _))
    rw [ae_withDensity_iff (f := fun y => ENNReal.ofReal (mollifierAt ρ ε y))
      (ENNReal.measurable_ofReal.comp hcont.measurable)]
    refine Filter.Eventually.of_forall fun y hy i => ?_
    have hne : mollifierAt ρ ε y ≠ 0 := fun h0 => hy (by simp [h0])
    have hlt : ‖y‖ < ε.1 * rρ := by
      by_contra hge
      apply hne
      simp only [mollifierAt]
      rw [hrρ, mul_zero]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε0.le), inv_mul_eq_div, le_div_iff₀ hε0]
      linarith
    have hi := PiLp.norm_apply_le y i
    rw [Real.norm_eq_abs] at hi
    simp only [PiLp.zero_apply, sub_zero]
    nlinarith
  · -- the identity (2.3) after mollification
    intro n z ω
    let ε := dyadicScale (n : ℝ≥0)
    have hε0 : 0 < ε.1 := ε.2
    have hcont : Continuous (mollifierAt ρ ε) :=
      continuous_const.mul (ρ.1.continuous.comp (continuous_const_smul _))
    have hnn : ∀ y, 0 ≤ mollifierAt ρ ε y := fun y =>
      mul_nonneg (inv_nonneg.mpr (pow_nonneg hε0.le _)) (ρ.2.1 _)
    have hpin : mollify ρ ε (spherePinnedField F g ω) z =
        mollify ρ ε (fineCoarseSum F g ω) z - sphereAvg (fineCoarseSum F g ω) 1 0 := by
      simp only [spherePinnedField, mollify]
      rw [HigherDimLQGMetric.addConst_apply, integral_mollifierTest]
      ring
    have hsum : mollify ρ ε (fineCoarseSum F g ω) z =
        stationaryField ρ (n : ℝ≥0) (F ω) z + ∫ x, mollifierTest ρ ε z x * g ω x := by
      simp only [fineCoarseSum, mollify, stationaryField]
      rw [ContinuousLinearMap.add_apply, HigherDimLQGMetric.ofCont_apply]
    have hconv : ∫ x, mollifierTest ρ ε z x * g ω x =
        ∫ y, g ω (z - y) ∂(volume.withDensity fun y => ENNReal.ofReal (mollifierAt ρ ε y)) := by
      rw [integral_withDensity_eq_integral_toReal_smul
        (f := fun y => ENNReal.ofReal (mollifierAt ρ ε y))
        (ENNReal.measurable_ofReal.comp hcont.measurable)
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      simp only [ENNReal.toReal_ofReal (hnn _), smul_eq_mul]
      rw [← integral_sub_left_eq_self (fun x => mollifierTest ρ ε z x * g ω x) volume z]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [mollifierTest_apply, mollifierAt, sub_sub_cancel]
    show mollify ρ ε (spherePinnedField F g ω) z = stationaryField ρ (n : ℝ≥0) (F ω) z +
      (∫ y, g ω (z - y) ∂(volume.withDensity fun y => ENNReal.ofReal (mollifierAt ρ ε y))) -
        sphereAvg (fineCoarseSum F g ω) 1 0
    rw [hpin, hsum, hconv]
  · -- the fixed compact Gaussian tails
    intro δ hδ0 hδ1
    have hV : IsCompact (HigherDimLFPP.Osc.box (0 : Space d) (R + rρ)) :=
      HigherDimLFPP.Osc.isCompact_box _ _
    obtain ⟨A, v, hA, hv, htail⟩ := hH.joint_coarse_sphere_tail hW hd hg hV
    have hδt : 0 < δ.toReal := ENNReal.toReal_pos hδ0.ne' (hδ1.trans ENNReal.one_lt_top).ne
    have hδt1 : δ.toReal < 1 := by
      have := (ENNReal.toReal_lt_toReal (hδ1.trans ENNReal.one_lt_top).ne ENNReal.one_ne_top).2
        hδ1
      simpa using this
    let s := Real.sqrt (2 * v * Real.log (4 / δ.toReal))
    have hlog : 0 < Real.log (4 / δ.toReal) := Real.log_pos (by
      rw [lt_div_iff₀ hδt]; linarith)
    have hs : 0 ≤ s := Real.sqrt_nonneg _
    have hbound : ENNReal.ofReal (4 * Real.exp (-s ^ 2 / (2 * v))) ≤ δ := by
      have hs2 : s ^ 2 = 2 * v * Real.log (4 / δ.toReal) := Real.sq_sqrt (by positivity)
      have he : -s ^ 2 / (2 * v) = -Real.log (4 / δ.toReal) := by rw [hs2]; field_simp
      rw [he, Real.exp_neg, Real.exp_log (by positivity)]
      have : 4 * (4 / δ.toReal)⁻¹ = δ.toReal := by field_simp
      rw [this, ENNReal.ofReal_toReal (hδ1.trans ENNReal.one_lt_top).ne]
    let A' := A + 2 * s + 1
    have hA' : 0 < A' := by positivity
    refine ⟨A', hA', ?_, ?_⟩
    · refine le_trans (measure_mono ?_) ((htail s hs).trans hbound)
      rintro ω ⟨z, hz, hlt⟩
      simp only [mem_setOf_eq]
      have hle : |g ω z| ≤ compactCoarseSup (fun x ω => g ω x) hg.continuous _ hV ω := by
        have : CompactSpace (HigherDimLFPP.Osc.box (0 : Space d) (R + rρ)) :=
          isCompact_iff_compactSpace.mp hV
        have h := ContinuousMap.norm_coe_le_norm
          (⟨fun x : HigherDimLFPP.Osc.box (0 : Space d) (R + rρ) => g ω x.1,
            (g ω).continuous.comp continuous_subtype_val⟩ :
              C(HigherDimLFPP.Osc.box (0 : Space d) (R + rρ), ℝ)) ⟨z, hz⟩
        rw [Real.norm_eq_abs] at h
        exact h
      have := abs_nonneg (sphereAvg (fineCoarseSum F g ω) 1 0)
      dsimp [A'] at hlt
      linarith
    · refine le_trans (measure_mono ?_) ((htail s hs).trans hbound)
      intro ω hω
      simp only [mem_setOf_eq] at hω ⊢
      have h0 : 0 ≤ compactCoarseSup (fun x ω => g ω x) hg.continuous _ hV ω := by
        have : CompactSpace (HigherDimLFPP.Osc.box (0 : Space d) (R + rρ)) :=
          isCompact_iff_compactSpace.mp hV
        have hz : (0 : Space d) ∈ HigherDimLFPP.Osc.box (0 : Space d) (R + rρ) := fun i => by
          simp only [PiLp.zero_apply, sub_zero, abs_zero]; positivity
        have h := ContinuousMap.norm_coe_le_norm
          (⟨fun x : HigherDimLFPP.Osc.box (0 : Space d) (R + rρ) => g ω x.1,
            (g ω).continuous.comp continuous_subtype_val⟩ :
              C(HigherDimLFPP.Osc.box (0 : Space d) (R + rρ), ℝ)) ⟨0, hz⟩
        exact (norm_nonneg _).trans h
      dsimp [A'] at hω
      linarith

end PositiveQMetric

#print axioms PositiveQMetric.pinning_correction_input
