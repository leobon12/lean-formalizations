import PositiveQMetric.Field.StationarySplit
import HigherDimLQGMetric.WNSplit.Generic

/-! # Convolution of the actual sharp field in the coarse term of (2.10) -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace ENNReal NNReal
namespace PositiveQMetric
open HigherDimLFPP (bandVec bandKernel scaleKernel)
variable {d : ℕ} [NeZero d]

/-- The coarse convolution vector is the integral of the pointwise sharp-field vectors. -/
theorem coarseConvolutionVector_rep (K : NoiseKernel d) (b : Scale) (ρ : Mollifier d)
    (ε : Scale) (x : Space d) :
    (coarseConvolutionVector K b ρ ε x : ℝ × Space d → ℝ) =ᵐ[volume]
      fun p => ∫ u, mollifierTest ρ ε x u * bandKernel K.1 b.1 1 u p := by
  obtain ⟨M,D,hφ⟩ := HigherDimLQGMetric.exists_isBddSupp_testOn (mollifierTest ρ ε x)
  have hpair := (KernelBand.wns_isPairable_fine K zero_lt_one (mollifierTest ρ ε x)).mono_set
    measurableSet_Ico (show Ico b.1 1 ⊆ Ioo (0 : ℝ) 1 from
      fun _ hs => ⟨b.2.trans_le hs.1, hs.2⟩)
  have hp : (coarseConvolutionVector K b ρ ε x : ℝ × Space d → ℝ) =ᵐ[volume]
      KernelBand.wnsFn K (Ico b.1 1) (mollifierTest ρ ε x) := by
    rw [coarseConvolutionVector_eq_bandVecM]
    exact (HigherDimLFPP.coeFn_bandVecM hpair).trans
      (Eventually.of_forall (congrFun (KernelBand.bandFun_posM_sub_eq_wnsFn K hφ (Ico b.1 1))))
  filter_upwards [hp, HigherDimLFPP.ae_fst_ne (d := d) b.1] with p hrep hne
  rw [hrep]
  have hm : p.1 ∈ Ico b.1 1 ↔ p.1 ∈ Ioo b.1 1 := by
    simp only [mem_Ico, mem_Ioo]
    exact and_congr_left fun _ => le_iff_lt_or_eq.trans (or_iff_left hne.symm)
  unfold KernelBand.wnsFn bandKernel
  by_cases hs : p.1 ∈ Ioo b.1 1
  · rw [indicator_of_mem (hm.mpr hs)]
    simp_rw [indicator_of_mem hs]
    unfold KernelBand.wnsConv
    apply integral_congr_ae
    exact Eventually.of_forall fun u => mul_comm _ _
  · rw [indicator_of_notMem (fun h => hs (hm.mp h))]
    simp_rw [indicator_of_notMem hs, mul_zero]
    rw [integral_zero]

/-- Pairing a continuous sharp version with the mollifier gives precisely the coarse term. -/
theorem coarseConvolution_ae_eq (K : NoiseKernel d) (b : Scale) (hb : b.1 ≤ 1)
    (ρ : Mollifier d) (ε : Scale) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    {H : Space d → Ω → ℝ} (hH : HigherDimLFPP.IsBandVersion P W K.1 b.1 1 H)
    (x : Space d) :
    (fun ω => ∫ u, mollifierTest ρ ε x u * H u ω) =ᵐ[P]
      coarseConvolutionIntegral W K b ρ ε x := by
  have hUm : Measurable fun q : Space d × (ℝ × Space d) => bandKernel K.1 b.1 1 q.1 q.2 := by
    simp only [bandKernel, indicator_apply, scaleKernel]
    apply Measurable.ite (measurableSet_Ioo.preimage measurable_snd.fst)
    · exact (measurable_snd.fst.pow_const _).mul (K.2.continuous.measurable.comp
        (measurable_snd.fst.inv.smul (measurable_fst.sub measurable_snd.snd)))
    · exact measurable_const
  have hv : ∀ R : ℝ, ∃ C : ℝ, ∀ u : Space d, ‖u‖ ≤ R → ‖bandVec K.1 b.1 1 u‖ ^ 2 ≤ C := by
    intro R
    exact ⟨Real.log (1 / b.1), fun u _ =>
      (HigherDimLFPP.norm_bandVec_sq K.2 b.2 hb u).le⟩
  exact HigherDimLQGMetric.wns_ae_integral_mul_eq hW hH.continuous hH.measurable hH.ae_eq hv
    (mollifierTest ρ ε x).continuous (mollifierTest ρ ε x).hasCompactSupport
    (HigherDimLQGMetric.wns_integral_mul_inner hUm
      (fun u => HigherDimLFPP.coeFn_bandVec K.2 b.2 1 u) hv
      (mollifierTest ρ ε x).continuous (mollifierTest ρ ε x).hasCompactSupport
      (coarseConvolutionVector_rep K b ρ ε x))

end PositiveQMetric
