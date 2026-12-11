import PositiveQMetric.Field.KernelSplit
import PositiveQMetric.Field.WholeSpace

/-! # The joint fine/coarse construction and the source's sphere-pinned field

Versions are explicit mathematical data. Their existence is proved for every white noise
and admissible kernel; none of the construction's conclusions is an input assumption.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
namespace PositiveQMetric
open HigherDimLQGMetric

/-- Positive-cutoff fine integrand, with integrability established before `toLp`. -/
def fineVector {d : ℕ} [NeZero d] (K : NoiseKernel d) (b : Scale) (φ : Test d) :
    WhiteNoiseIndex d := (KernelBand.memLp_wnsFn_fine K b.2 φ).toLp _

theorem fineVector_eq_wnsFine {d : ℕ} [NeZero d] (K : NoiseKernel d) (b : Scale)
    (φ : Test d) : fineVector K b φ = KernelBand.wnsFine K b.1 φ := by
  apply Lp.ext
  exact (MemLp.coeFn_toLp (KernelBand.memLp_wnsFn_fine K b.2 φ)).trans
    (KernelBand.coeFn_wnsFine K b.2 φ).symm

/-- A genuine measurable random distribution realizing the fine white-noise integral. -/
structure IsFineVersion {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ) (K : NoiseKernel d) (b : Scale)
    (F : Ω → Distribution d) : Prop where
  measurable : Measurable F
  ae_pairing : ∀ φ : Test d, (fun ω => F ω φ) =ᵐ[P] W (fineVector K b φ)

/-- Integrand of the unpinned sum `H_{0,∞}+g`, with the source's origin anchoring. -/
def prePinnedVector {d : ℕ} [NeZero d] (K : NoiseKernel d) (φ : Test d) :
    WhiteNoiseIndex d := testNoiseVector K (smoothPinnedTest φ) -
      (∫ x, φ x) • KernelBand.wnsPt K 1 0

/-- Pairing characterization of the literal unpinned sum in (2.3). -/
structure IsPrePinnedVersion {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ) (K : NoiseKernel d)
    (H : Ω → Distribution d) : Prop where
  measurable : Measurable H
  ae_pairing : ∀ φ : Test d, (fun ω => H ω φ) =ᵐ[P] W (prePinnedVector K φ)

namespace IsPrePinnedVersion
variable {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {K : NoiseKernel d}
  {H : Ω → Distribution d}

theorem gaussian (hH : IsPrePinnedVersion P W K H) (hW : IsWhiteNoise P W) :
    IsGaussianProcess (fun (φ : Test d) ω => H ω φ) P :=
  (hW.isGaussianProcess_comp (prePinnedVector K)).congr fun φ => (hH.ae_pairing φ).symm

theorem centered (hH : IsPrePinnedVersion P W K H) (hW : IsWhiteNoise P W)
    (φ : Test d) : ∫ ω, H ω φ ∂P = 0 := by
  rw [integral_congr_ae (hH.ae_pairing φ), hW.integral_eq_zero]

theorem isWholeSpaceLGF (hH : IsPrePinnedVersion P W K H) (hW : IsWhiteNoise P W) :
    IsWholeSpaceLGF H P := by
  have he : ∀ φ : ZeroMeanTest d, (fun ω => H ω φ.1) =ᵐ[P] W (testNoiseVector K φ) := by
    intro φ
    simpa only [prePinnedVector, φ.2, zero_smul, sub_zero,
      smoothPinnedTest_of_integral_zero] using hH.ae_pairing φ.1
  refine ⟨hH.measurable, (hH.gaussian hW).comp_right Subtype.val,
    fun φ => hH.centered hW φ.1, fun φ ψ => ?_⟩
  rw [HigherDimLFPP.covariance_congr_ae (he φ) (he ψ), hW.cov_eq,
    inner_testNoiseVector]
end IsPrePinnedVersion

/-- The literal pre-pinning sum in (2.3). -/
def fineCoarseSum {d : ℕ} {Ω : Type*} (F : Ω → Distribution d)
    (g : Ω → C(Space d, ℝ)) : Ω → Distribution d := fun ω => F ω + ofCont (g ω)

/-- Formula (2.3), using the actual spherical pairing of the pre-pinning sum. -/
def spherePinnedField {d : ℕ} {Ω : Type*} (F : Ω → Distribution d)
    (g : Ω → C(Space d, ℝ)) : Ω → Distribution d := fun ω =>
  addConst (fineCoarseSum F g ω) (-sphereAvg (fineCoarseSum F g ω) 1 0)

/-- The arbitrary-kernel fine and point-anchored coarse fields exist jointly on the original
white-noise probability space. Their sum has exactly the whole-space logarithmic law. -/
theorem exists_joint_fine_coarse {d : ℕ} [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) :
    ∃ (F : Ω → Distribution d) (g : Ω → C(Space d, ℝ)),
      IsFineVersion P W K ⟨1, zero_lt_one⟩ F ∧ Measurable g ∧
      IsCoarseVersion P W K (fun x ω => g ω x) ∧
      IsPrePinnedVersion P W K (fineCoarseSum F g) ∧
      IsWholeSpaceLGF (fineCoarseSum F g) P := by
  obtain ⟨H, hH, hp⟩ := exists_smoothPinned_realization hW K
  obtain ⟨G, hG⟩ := exists_coarseVersion hW K
  let c : Ω → ℝ := W (KernelBand.wnsPt K 1 0)
  let Y : Space d → Ω → ℝ := fun x ω => G x ω + c ω
  have hYc : ∀ ω, Continuous fun x => Y x ω := fun ω => (hG.continuous ω).add continuous_const
  have hYm : ∀ x, Measurable (Y x) := fun x => (hG.measurable x).add (hW.measurable _)
  have hYW : ∀ x, Y x =ᵐ[P] W (KernelBand.wnsPt K 1 x) := by
    intro x
    have he : KernelBand.wnsPt K 1 x =
        coarseVector K ⟨1, zero_lt_one⟩ x + KernelBand.wnsPt K 1 0 := by
      rw [← KernelBand.wnsPt_sub_origin K ⟨1, zero_lt_one⟩, sub_add_cancel]
    rw [he]
    exact ((hG.ae_eq x).add (Filter.EventuallyEq.rfl)).trans (hW.add_ae _ _).symm
  let g : Ω → C(Space d, ℝ) := fun ω => ⟨fun x => G x ω, hG.continuous ω⟩
  let F : Ω → Distribution d := fun ω => H ω - ofCont ⟨fun x => Y x ω, hYc ω⟩
  have hFm : Measurable F := wns_measurable_sub_ofCont hH hYc hYm
  have hgm : Measurable g := ContinuousMap.measurable_iff_eval.2 hG.measurable
  have hsum : fineCoarseSum F g = fun ω => addConst (H ω) (-c ω) := by
    funext ω
    have he : (⟨fun x => Y x ω, hYc ω⟩ : C(Space d, ℝ)) =
        g ω + ContinuousMap.const (Space d) (c ω) := rfl
    change H ω - ofCont _ + ofCont (g ω) = _
    rw [he, ofCont_add, addConst_def]
    have hn : ContinuousMap.const (Space d) (-c ω) =
        -(ContinuousMap.const (Space d) (c ω)) := rfl
    rw [hn, ofCont_neg]
    abel
  refine ⟨F, g, ⟨hFm, fun φ => ?_⟩, hgm, hG, ?_, ?_⟩
  · rw [fineVector_eq_wnsFine]
    exact KernelBand.ae_fine_apply K hW hp ⟨1, zero_lt_one⟩ hYc hYm hYW φ
  · rw [hsum]
    refine ⟨Measurable.addConst hH (hW.measurable _).neg, fun φ => ?_⟩
    filter_upwards [hp φ,
      hW.sub_ae (testNoiseVector K (smoothPinnedTest φ))
        ((∫ x, φ x) • KernelBand.wnsPt K 1 0),
      hW.smul_ae (∫ x, φ x) (KernelBand.wnsPt K 1 0)] with ω h1 h2 h3
    simp only [prePinnedVector, h2, h3, addConst_apply, c]
    rw [h1]
    ring
  · rw [hsum]
    exact (isWholeSpaceLGF_of_smoothPinned_realization hW K hH hp).addConst
      (hW.measurable _).neg

/-- The source construction is sphere-pinned on the same probability space as the sharp field. -/
theorem exists_source_field {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) :
    ∃ (F : Ω → Distribution d) (g : Ω → C(Space d, ℝ)),
      IsFineVersion P W K ⟨1, zero_lt_one⟩ F ∧ Measurable g ∧
      IsCoarseVersion P W K (fun x ω => g ω x) ∧
      IsPrePinnedVersion P W K (fineCoarseSum F g) ∧
      IsNormalizedLGF (spherePinnedField F g) P := by
  obtain ⟨F, g, hF, hgm, hg, hp, hs⟩ := exists_joint_fine_coarse hW K
  exact ⟨F, g, hF, hgm, hg, hp,
    hs.isNormalizedLGF_normalize (by omega)
      (hs.ae_exists_tendsto_sphereAvgSeq hd zero_lt_one 0)⟩

end PositiveQMetric
