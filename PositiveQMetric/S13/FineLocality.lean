import PositiveQMetric.Field.Fine
import HigherDimLQGMetric.WNSplit.Local

/-!
# Fine distributional restrictions are measurable in the local noise

Blueprint SV-13.12, paper Lemma 13.2, text lines 2822–2827; (2.1), text
lines 198–202. This applies to the unpinned distribution-valued fine field,
using the arbitrary-kernel F-0 fine vectors with lower cutoff zero.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open HigherDimLQGMetric

namespace PositiveQMetric.S13
variable {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {K : NoiseKernel d}
  {b : Scale} {F : Ω → Distribution d}

/-- The completed local noise sigma field contains the actual fine-field
restriction sigma field. No global pinning scalar is retained. -/
theorem fine_fieldSigmaOn_le_noise (hF : IsFineVersion P W K b F)
    {R : ℝ} (hR : 0 < R) (hK : ∀ v : Space d, R ≤ ‖v‖ → K.1 v = 0)
    (z : Space d) (ρ : ℝ) :
    fieldSigmaOn F (Metric.ball z ρ) ≤ wnsSigma P W (Metric.ball z (ρ + R * b.1)) b.1 := by
  rw [fieldSigmaOn, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  refine iSup_le fun ψ => ?_
  rw [MeasurableSpace.comap_comp]
  apply Measurable.comap_le
  apply measurable_wnsSigma_of_ae_eq
    ((measurable_distOn_apply ψ.1).comp hF.measurable)
    (f := fineVector K b ψ.1)
  · rw [fineVector_eq_wnsFine]
    exact KernelBand.ae_wnsFine_eq_zero K b.2 hR hK ψ.1 ψ.2
  · exact hF.ae_pairing ψ.1

/-- Local observables of separated fine-noise footprints satisfy the product
rule, including measurable representatives that agree only almost surely. -/
theorem fine_local_events_product {ι : Type*}
    (hW : IsWhiteNoise P W) (S : ι → Set (Space d))
    (hS : Pairwise (fun i j => Disjoint (S i) (S j)))
    (E : ι → Set Ω) (s : Finset ι)
    (hE : ∀ i ∈ s, AEEventIn P (wnsSigma P W (S i) b.1) (E i)) :
    P (⋂ i ∈ s, E i) = ∏ i ∈ s, P (E i) :=
  wns_measure_biInter_of_aeEventIn (iIndep_wnsSigma hW hS b.1) s hE

end PositiveQMetric.S13

#print axioms PositiveQMetric.S13.fine_fieldSigmaOn_le_noise
#print axioms PositiveQMetric.S13.fine_local_events_product
