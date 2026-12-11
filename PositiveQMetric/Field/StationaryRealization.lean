import PositiveQMetric.Field.Fine
import PositiveQMetric.Field.StationarySharp
import PositiveQMetric.Field.StationaryScaling

/-! # The exact independent decomposition of the continuous stationary field

The fine remainder is an actual distribution, obtained by subtracting the continuous
coarse sharp field from the jointly constructed fine distribution at cutoff one.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace NNReal
namespace PositiveQMetric
variable {d : ℕ} [NeZero d]

/-- The fine distribution below the remaining physical cutoff, on the original noise space. -/
def fineBelow (F : Distribution d) (Hcoarse : C(Space d, ℝ)) : Distribution d :=
  F - HigherDimLQGMetric.ofCont Hcoarse

/-- The coarse convolution in the first term of (2.10). -/
def coarseMollification (ρ : Mollifier d) (t : ℝ≥0) (Hcoarse : C(Space d, ℝ))
    (x : Space d) : ℝ := mollify ρ (dyadicScale t) (HigherDimLQGMetric.ofCont Hcoarse) x

omit [NeZero d] in
theorem coarseMollification_eq_integral (ρ : Mollifier d) (t : ℝ≥0)
    (Hcoarse : C(Space d, ℝ)) (x : Space d) :
    coarseMollification ρ t Hcoarse x = ∫ u, mollifierTest ρ (dyadicScale t) x u * Hcoarse u := HigherDimLQGMetric.ofCont_apply Hcoarse _

omit [NeZero d] in
/-- Exact equality of continuous functions in (2.10); it holds for every sample. -/
theorem stationaryField_split (ρ : Mollifier d) (t : ℝ≥0)
    (F : Distribution d) (Hcoarse : C(Space d, ℝ)) (x : Space d) :
    stationaryField ρ t F x = coarseMollification ρ t Hcoarse x +
      stationaryField ρ t (fineBelow F Hcoarse) x := by
  change F _ = HigherDimLQGMetric.ofCont Hcoarse _ + (F _ - HigherDimLQGMetric.ofCont Hcoarse _)
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : WhiteNoiseIndex d → Ω → ℝ} {F : Ω → Distribution d}

/-- The continuous remainder in (2.10) realizes the exact fine-band noise integral. -/
theorem stationaryFine_ae_eq (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ F) (ρ : Mollifier d)
    (k t : ℝ≥0) {H : Space d → Ω → ℝ} (hH : IsSharpVersion P W K k H) (x : Space d) :
    (fun ω => stationaryField ρ t (fineBelow (F ω) ⟨fun u => H u ω, hH.continuous ω⟩) x) =ᵐ[P]
      convolutionIntegral W K (dyadicScale k) ρ (dyadicScale t) x := by
  have hfp : ∀ φ : Test d, (fun ω => F ω φ) =ᵐ[P] W (KernelBand.wnsFine K 1 φ) := by
    intro φ
    simpa only [fineVector_eq_wnsFine] using hF.ae_pairing φ
  have hf := stationaryField_ae_eq_integral K ρ t hfp x
  have hc := coarseConvolution_ae_eq K (dyadicScale k) (dyadicScale_le_one k) ρ
    (dyadicScale t) hW hH x
  have hs := convolutionIntegral_split hW K (dyadicScale k) (dyadicScale_le_one k) ρ
    (dyadicScale t) x
  filter_upwards [hf, hc, hs] with ω h1 h2 h3
  have he := stationaryField_split ρ t (F ω) ⟨fun u => H u ω, hH.continuous ω⟩ x
  rw [coarseMollification_eq_integral] at he
  change stationaryField ρ t (F ω) x =
    convolutionIntegral W K ⟨1, zero_lt_one⟩ ρ (dyadicScale t) x ω at h1
  change stationaryField ρ t (F ω) x =
    (∫ u, mollifierTest ρ (dyadicScale t) x u * H u ω) +
      stationaryField ρ t (fineBelow (F ω) ⟨fun u => H u ω, hH.continuous ω⟩) x at he
  change convolutionIntegral W K ⟨1, zero_lt_one⟩ ρ (dyadicScale t) x ω = _ at h3
  linarith

/-- Independence of the two actual continuous summands of (2.10). -/
theorem independent_stationary_split (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ F) (ρ : Mollifier d)
    (k t : ℝ≥0) {H : Space d → Ω → ℝ} (hH : IsSharpVersion P W K k H) :
    IndepFun (fun ω x => coarseMollification ρ t ⟨fun u => H u ω, hH.continuous ω⟩ x)
      (fun ω x => stationaryField ρ t (fineBelow (F ω)
        ⟨fun u => H u ω, hH.continuous ω⟩) x) P := by
  apply hW.indepFun_of_ae_eq
    (fun x => coarseConvolutionVector K (dyadicScale k) ρ (dyadicScale t) x)
    (fun x => convolutionVector K (dyadicScale k) ρ (dyadicScale t) x)
  · intro x y
    rw [coarseConvolutionVector_eq_bandVecM, convolutionVector_eq_wnsFine, KernelBand.wnsFine]
    apply HigherDimLFPP.inner_bandVecM_eq_zero_of_disjoint
    rw [Set.disjoint_left]
    intro s hs hs'
    exact (not_lt.2 hs.1) hs'.2
  · intro x
    simpa only [coarseMollification_eq_integral, ContinuousMap.coe_mk, coarseConvolutionIntegral] using
      coarseConvolution_ae_eq K (dyadicScale k) (dyadicScale_le_one k) ρ
        (dyadicScale t) hW hH x
  · exact stationaryFine_ae_eq hW K hF ρ k t hH

/-- The law assertion in (2.10), for the actual continuous convolution remainder. -/
theorem stationaryFine_scaling (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ F) (ρ : Mollifier d)
    (k t : ℝ≥0) (hkt : k ≤ t) (z : Space d)
    {H : Space d → Ω → ℝ} (hH : IsSharpVersion P W K k H) :
    P.map (fun ω x => stationaryField ρ t (fineBelow (F ω)
      ⟨fun u => H u ω, hH.continuous ω⟩) (z + (dyadicScale k).1 • x)) =
      P.map (fun ω x => stationaryField ρ (t-k) (F ω) x) := by
  have := hW.isProbabilityMeasure
  have hbelow : Measurable fun ω => fineBelow (F ω) ⟨fun u => H u ω, hH.continuous ω⟩ :=
    HigherDimLQGMetric.wns_measurable_sub_ofCont hF.measurable hH.continuous hH.measurable
  have hleft : P.map (fun ω x => stationaryField ρ t (fineBelow (F ω)
      ⟨fun u => H u ω, hH.continuous ω⟩) (z + (dyadicScale k).1 • x)) =
      P.map (fun ω x => convolutionIntegral W K (dyadicScale k) ρ (dyadicScale t)
        (z + (dyadicScale k).1 • x) ω) := map_eq_of_forall_ae_eq
    (measurable_pi_iff.mpr fun x => (HigherDimLQGMetric.measurable_distOn_apply
      (mollifierTest ρ (dyadicScale t) (z + (dyadicScale k).1 • x))).comp hbelow).aemeasurable
    (measurable_pi_iff.mpr fun x => hW.measurable
      (convolutionVector K (dyadicScale k) ρ (dyadicScale t) (z + (dyadicScale k).1 • x))).aemeasurable
    (fun x => stationaryFine_ae_eq hW K hF ρ k t hH (z + (dyadicScale k).1 • x))
  rw [hleft, convolution_fine_scaling hW K ρ k t hkt z]
  have hp : ∀ φ : Test d, (fun ω => F ω φ) =ᵐ[P] W (KernelBand.wnsFine K 1 φ) := by
    intro φ
    simpa only [fineVector_eq_wnsFine] using hF.ae_pairing φ
  exact (map_eq_of_forall_ae_eq
    (measurable_pi_iff.mpr fun x => (HigherDimLQGMetric.measurable_distOn_apply
      (mollifierTest ρ (dyadicScale (t-k)) x)).comp hF.measurable).aemeasurable
    (measurable_pi_iff.mpr fun x => hW.measurable _).aemeasurable
    (fun x => stationaryField_ae_eq_integral K ρ (t-k) hp x)).symm

/-- The scaling law also holds for the Borel sigma algebra of continuous fields. This is
what allows it to be used for measurable path-distance and supremum functionals. -/
theorem stationaryFine_scaling_contField (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ F) (ρ : Mollifier d)
    (k t : ℝ≥0) (hkt : k ≤ t) (z : Space d)
    {H : Space d → Ω → ℝ} (hH : IsSharpVersion P W K k H) :
    P.map (fun ω => (⟨fun x => stationaryField ρ t (fineBelow (F ω)
      ⟨fun u => H u ω, hH.continuous ω⟩) (z + (dyadicScale k).1 • x),
      (continuous_stationaryField ρ t _).comp
        (by fun_prop : Continuous fun x : Space d => z + (dyadicScale k).1 • x)⟩ : C(Space d, ℝ))) =
      P.map (fun ω => mollifiedField ρ (dyadicScale (t-k)) (F ω)) := by
  have hbelow : Measurable fun ω => fineBelow (F ω) ⟨fun u => H u ω, hH.continuous ω⟩ :=
    HigherDimLQGMetric.wns_measurable_sub_ofCont hF.measurable hH.continuous hH.measurable
  exact HigherDimLFPP.map_contField_eq_of_map_eq
    (fun ω => (continuous_stationaryField ρ t _).comp
      (by fun_prop : Continuous fun x : Space d => z + (dyadicScale k).1 • x))
    (fun x => (HigherDimLQGMetric.measurable_distOn_apply
      (mollifierTest ρ (dyadicScale t) (z + (dyadicScale k).1 • x))).comp hbelow)
    (fun ω => continuous_stationaryField ρ (t-k) (F ω))
    (fun x => (HigherDimLQGMetric.measurable_distOn_apply
      (mollifierTest ρ (dyadicScale (t-k)) x)).comp hF.measurable)
    (stationaryFine_scaling hW K hF ρ k t hkt z hH)

/-- The actual continuous stationary field is a Gaussian process. -/
theorem isGaussianProcess_stationaryField (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ F) (ρ : Mollifier d) (t : ℝ≥0) :
    IsGaussianProcess (fun x ω => stationaryField ρ t (F ω) x) P := by
  have hp : ∀ φ : Test d, (fun ω => F ω φ) =ᵐ[P] W (KernelBand.wnsFine K 1 φ) := by
    intro φ
    simpa only [fineVector_eq_wnsFine] using hF.ae_pairing φ
  exact (hW.isGaussianProcess_comp
    (fun x => convolutionVector K ⟨1, zero_lt_one⟩ ρ (dyadicScale t) x)).congr
      (fun x => (stationaryField_ae_eq_integral K ρ t hp x).symm)

end PositiveQMetric
