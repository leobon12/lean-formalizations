import PositiveQMetric.Field.Fine

/-! # Exact local noise determination of the fine distribution -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Set Filter
open ProbabilityTheory
open scoped RealInnerProductSpace
namespace PositiveQMetric

/-- Fine noise on a set uses only its Euclidean kernel-support neighborhood. -/
theorem fineVector_localized {d : ℕ} [NeZero d] (K : NoiseKernel d) (b : Scale)
    {R : ℝ} (hR : ∀ v, R ≤ ‖v‖ → K.1 v = 0)
    (φ : Test d) {U : Set (Space d)} (hφ : tsupport (φ : Space d → ℝ) ⊆ U) :
    fineVector K b φ ∈ HigherDimLQGMetric.wnsNoiseSpace (noiseNeighborhood U (R * b.1)) b.1 := by
  have hR0 := K.2.radius_pos hR
  filter_upwards [(KernelBand.memLp_wnsFn_fine K b.2 φ).coeFn_toLp] with p hp hpn
  rw [fineVector, hp, KernelBand.wnsFn]
  by_cases ht : p.1 ∈ Ioo 0 b.1
  · rw [indicator_of_mem ht, KernelBand.wnsConv]
    refine integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)
    change HigherDimLFPP.scaleKernel K.1 p.1 (z - p.2) * φ z = 0
    by_cases hz : φ z = 0
    · rw [hz, mul_zero]
    · have hzU : z ∈ U := hφ (subset_tsupport _ hz)
      have hfar : R * b.1 ≤ ‖z - p.2‖ := by
        by_contra h
        exact hpn ⟨ht, z, hzU, lt_of_not_ge h⟩
      rw [HigherDimLFPP.scaleKernel_eq_zero_of_le hR ht.1
        ((mul_le_mul_of_nonneg_left ht.2.le hR0.le).trans hfar), zero_mul]
  · exact indicator_of_notMem ht _

namespace IsFineVersion
variable {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {K : NoiseKernel d} {b : Scale}
  {F : Ω → Distribution d}

/-- Actual test pairings of every fine version are measurable in the completed local noise. -/
theorem measurable_pairing_local (hF : IsFineVersion P W K b F)
    {R : ℝ} (hR : ∀ v, R ≤ ‖v‖ → K.1 v = 0)
    (φ : Test d) {U : Set (Space d)} (hφ : tsupport (φ : Space d → ℝ) ⊆ U) :
    Measurable[HigherDimLQGMetric.wnsSigma P W (noiseNeighborhood U (R * b.1)) b.1]
      (fun ω => F ω φ) :=
  HigherDimLQGMetric.measurable_wnsSigma_of_ae_eq
    ((HigherDimLQGMetric.measurable_distOn_apply φ).comp hF.measurable)
    (fineVector_localized K b hR φ hφ) (hF.ae_pairing φ)

end IsFineVersion

/-- Independence of the entire fine random distribution and the entire coarse point field,
expressed on all test and point coordinates. Their scale bands are disjoint. -/
theorem independent_fine_coarse {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {K : NoiseKernel d}
    (hW : IsWhiteNoise P W) {F : Ω → Distribution d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ F)
    {g : Space d → Ω → ℝ} (hg : IsCoarseVersion P W K g) :
    IndepFun (fun ω (φ : Test d) => F ω φ) (fun ω x => g x ω) P := by
  apply hW.indepFun_of_ae_eq (fineVector K ⟨1, zero_lt_one⟩)
    (coarseVector K ⟨1, zero_lt_one⟩)
  · intro φ x
    rw [fineVector_eq_wnsFine, KernelBand.wnsFine, coarseVector_eq_bandVecM]
    apply HigherDimLFPP.inner_bandVecM_eq_zero_of_disjoint
    exact disjoint_left.mpr fun s hs ht => (not_lt.2 ht) hs.2
  · exact hF.ae_pairing
  · exact hg.ae_eq

end PositiveQMetric
