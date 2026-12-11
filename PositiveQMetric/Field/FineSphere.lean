import PositiveQMetric.Field.Fine
import PositiveQMetric.Field.GaussianPairing

/-! # Spherical pairing and the joint Gaussian upper tail in Lemma 2.1 -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Metric
namespace PositiveQMetric
open HigherDimLQGMetric

/-- Actual compact supremum of the absolute coarse field, as the norm of its continuous
restriction. This also assigns the usual value zero to the empty compact set. -/
def compactCoarseSup {d : ℕ} {Ω : Type*} (g : Space d → Ω → ℝ)
    (hg : ∀ ω, Continuous fun x => g x ω) (V : Set (Space d)) (hV : IsCompact V)
    (ω : Ω) : ℝ :=
  letI : CompactSpace V := isCompact_iff_compactSpace.mp hV
  ‖(⟨fun x : V => g x.1 ω, (hg ω).comp continuous_subtype_val⟩ : C(V, ℝ))‖

theorem measurable_compactCoarseSup {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (g : Space d → Ω → ℝ) (hg : ∀ ω, Continuous fun x => g x ω)
    (hm : ∀ x, Measurable (g x)) (V : Set (Space d)) (hV : IsCompact V) :
    Measurable (compactCoarseSup g hg V hV) := by
  letI : CompactSpace V := isCompact_iff_compactSpace.mp hV
  exact continuous_norm.measurable.comp
    (ContinuousMap.measurable_iff_eval.2 fun x : V => hm x.1)

namespace IsPrePinnedVersion
variable {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {K : NoiseKernel d}
  {H : Ω → Distribution d}

/-- The pre-pinning spherical pairing is well defined and has finite variance. -/
theorem sphere_pairing (hH : IsPrePinnedVersion P W K H) (hW : IsWhiteNoise P W)
    (hd : 2 ≤ d) (r : Scale) (z : Space d) :
    (∀ᵐ ω ∂P, Tendsto (sphereAvgSeq (H ω) r.1 z) atTop
      (𝓝 (sphereAvg (H ω) r.1 z))) ∧
    HasGaussianLaw (fun ω => sphereAvg (H ω) r.1 z) P ∧
    (∫ ω, sphereAvg (H ω) r.1 z ∂P) = 0 ∧
    MemLp (fun ω => sphereAvg (H ω) r.1 z) 2 P := by
  have := hW.isProbabilityMeasure
  refine ⟨?_, gaussian_sphere_pairing hd (hH.isWholeSpaceLGF hW)
    (hH.gaussian hW) (hH.centered hW) r z⟩
  filter_upwards [(hH.isWholeSpaceLGF hW).ae_exists_tendsto_sphereAvgSeq hd r.2 z] with ω hω
  exact tendsto_sphereAvgSeq_sphereAvg hω

/-- The compact coarse supremum and the pre-pinning scalar have a joint Gaussian upper tail.
The displayed shifted threshold is an explicit Gaussian-tail form, with positive variance
constant; no independence between the two terms is required. -/
theorem joint_coarse_sphere_tail (hH : IsPrePinnedVersion P W K H) (hW : IsWhiteNoise P W)
    (hd : 2 ≤ d) {g : Space d → Ω → ℝ} (hg : IsCoarseVersion P W K g)
    {V : Set (Space d)} (hV : IsCompact V) :
    ∃ A v : ℝ, 0 ≤ A ∧ 0 < v ∧ ∀ t : ℝ, 0 ≤ t →
      P {ω | A + 2 * t < compactCoarseSup g hg.continuous V hV ω +
        |sphereAvg (H ω) 1 0|} ≤
        ENNReal.ofReal (4 * Real.exp (-t ^ 2 / (2 * v))) := by
  have := hW.isProbabilityMeasure
  obtain ⟨L₀, hL₀, hL⟩ := exists_norm_coarseVector_sub_sq_le K
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Space d)).1 hV.isBounded
  let L := max L₀ 1
  let r := max R 1
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hrp : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let A := HigherDimLFPP.Osc.blockConst d L r
  have hA : 0 ≤ A := by dsimp [A, HigherDimLFPP.Osc.blockConst]; positivity
  have hLg : ∀ x y : Space d,
      ‖coarseVector K ⟨1, zero_lt_one⟩ x - coarseVector K ⟨1, zero_lt_one⟩ y‖ ^ 2 ≤
        L * ‖x - y‖ ^ 2 / 1 ^ 2 := by
    intro x y
    exact (hL ⟨1, zero_lt_one⟩ x y).trans (by gcongr; exact le_max_left _ _)
  have hgTail : ∀ t : ℝ, 0 ≤ t →
      P {ω | ∃ x ∈ V, A + t < |g x ω|} ≤
        ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * (r ^ 2 * L)))) := by
    intro t ht
    have he : {ω | ∃ x ∈ V, A + t < |g x ω|} =ᵐ[P]
        {ω | ∃ x ∈ V, A + t < |g x ω - g 0 ω|} := by
      filter_upwards [hg.ae_zero hW] with ω hω
      simp only [hω, Pi.zero_apply, sub_zero]
    rw [measure_congr he]
    calc
      P {ω | ∃ x ∈ V, A + t < |g x ω - g 0 ω|} ≤
          P {ω | ∃ x ∈ closedBall (0 : Space d) r, A + t < |g x ω - g 0 ω|} := by
        apply measure_mono
        rintro ω ⟨x, hx, hxt⟩
        exact ⟨x, closedBall_subset_closedBall (le_max_left _ _) (hR hx), hxt⟩
      _ ≤ _ := by
        simpa only [A, mul_one] using wns_block_tail hW hg.continuous hg.ae_eq
          (a := 1) zero_lt_one hLp.le hLg 0 hrp.le ht
  obtain ⟨vₛ, hvₛ, hS⟩ := gaussian_sphere_pairing_tail hd (hH.isWholeSpaceLGF hW)
    (hH.gaussian hW) (hH.centered hW) ⟨1, zero_lt_one⟩ 0
  let v := max (r ^ 2 * L) vₛ
  have hvg : 0 < r ^ 2 * L := mul_pos (sq_pos_of_pos hrp) hLp
  have hv : 0 < v := hvₛ.trans_le (le_max_right _ _)
  refine ⟨A, v, hA, hv, fun t ht => ?_⟩
  have hexp {w : ℝ} (hw : 0 < w) (hwv : w ≤ v) :
      2 * Real.exp (-t ^ 2 / (2 * w)) ≤ 2 * Real.exp (-t ^ 2 / (2 * v)) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    have hb := div_le_div_of_nonneg_left (sq_nonneg t) (by positivity : 0 < 2 * w)
      (by linarith : 2 * w ≤ 2 * v)
    simpa only [neg_div] using neg_le_neg hb
  have hsub : {ω | A + 2 * t < compactCoarseSup g hg.continuous V hV ω +
      |sphereAvg (H ω) 1 0|} ⊆
      {ω | ∃ x ∈ V, A + t < |g x ω|} ∪ {ω | t < |sphereAvg (H ω) 1 0|} := by
    intro ω hb
    by_cases hs : t < |sphereAvg (H ω) 1 0|
    · exact Or.inr hs
    · apply Or.inl
      by_contra hn
      have hall : ∀ x : V, |g x.1 ω| ≤ A + t := by
        intro x
        by_contra hx
        exact hn ⟨x.1, x.2, lt_of_not_ge hx⟩
      letI : CompactSpace V := isCompact_iff_compactSpace.mp hV
      have hnorm : compactCoarseSup g hg.continuous V hV ω ≤ A + t := by
        exact (ContinuousMap.norm_le _ (by linarith : 0 ≤ A + t)).2 hall
      change A + 2 * t < _ at hb
      linarith [le_of_not_gt hs]
  calc
    P _ ≤ P ({ω | ∃ x ∈ V, A + t < |g x ω|} ∪ {ω | t < |sphereAvg (H ω) 1 0|}) :=
      measure_mono hsub
    _ ≤ P {ω | ∃ x ∈ V, A + t < |g x ω|} + P {ω | t < |sphereAvg (H ω) 1 0|} :=
      measure_union_le _ _
    _ ≤ ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * v))) +
        ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * v))) :=
      add_le_add ((hgTail t ht).trans (ENNReal.ofReal_le_ofReal (hexp hvg (le_max_left _ _))))
        ((hS t ht).trans (ENNReal.ofReal_le_ofReal (hexp hvₛ (le_max_right _ _))))
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

end IsPrePinnedVersion

/-- The jointly constructed source field is exactly the previously reused normalized law. -/
theorem spherePinnedField_law (d : Dimension) [NeZero d.1]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d.1 → Ω → ℝ}
    {K : NoiseKernel d.1} {F : Ω → Distribution d.1} {g : Ω → C(Space d.1, ℝ)}
    (hW : IsWhiteNoise P W) (hp : IsPrePinnedVersion P W K (fineCoarseSum F g)) :
    P.map (spherePinnedField F g) = wholeSpaceLaw d := by
  have := hW.isProbabilityMeasure
  have hs := hp.isWholeSpaceLGF hW
  apply wholeSpaceLaw_bridge d P
  exact hs.isNormalizedLGF_normalize (by have := d.2; omega)
    (hs.ae_exists_tendsto_sphereAvgSeq (by have := d.2; omega) zero_lt_one 0)

end PositiveQMetric
