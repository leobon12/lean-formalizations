import PositiveQMetric.Prelim.E24Noise
import PositiveQMetric.Prelim.E24Conditional
import PositiveQMetric.Field.WhiteNoise

noncomputable section

open MeasureTheory ProbabilityTheory HigherDimLFPP HigherDimLQGMetric Set Filter Classical

namespace PositiveQMetric

/-- The actual noise observation on one spatial footprint below its cutoff. -/
def e24NoiseObservation {d : ℕ} {Ω : Type*} (W : WN d → Ω → ℝ)
    (S : Set (Rd d)) (c : Scale) (ω : Ω) : wnsNoiseSpace S c.1 → ℝ := fun f => W f ω

/-- The Boolean bad label, retaining any randomness beyond the field. -/
def e24BadIndicator {Ω ι : Type*} (bad : ι → Set Ω) (ω : Ω) (i : ι) : Bool :=
  if ω ∈ bad i then true else false

/-- The source's permitted fine-label law: measurable local labels, or a
joint product of local conditional kernels given the actual fine noise.
This records the source meaning of "permitted" and contains no independence
conclusion and no quantitative estimate. -/
def E24PermittedLabels {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : WN d → Ω → ℝ)
    (S : ι → Set (Rd d)) (c : ι → Scale) (bad : ι → Set Ω) : Prop :=
  (∀ i, MeasurableSet (bad i)) ∧
  ((∀ i, MeasurableSet[wnsSigma P W (S i) (c i).1] (bad i)) ∨
    ∃ κ : ∀ i, Kernel (wnsNoiseSpace (S i) (c i).1 → ℝ) Bool,
      (∀ i, IsMarkovKernel (κ i)) ∧ ∀ s : Finset ι,
      ∀ᵐ x ∂P.map (fun ω i => e24NoiseObservation W (S i) (c i) ω),
        condDistrib (e24BadIndicator bad) (fun ω i => e24NoiseObservation W (S i) (c i) ω) P
          x {y | ∀ i ∈ s, y i = true} = ∏ i ∈ s, κ i (x i) {true})

/-- All source-permitted fine labels on disjoint footprints are independent,
including labels with residual local conditional randomness. -/
theorem e24_permitted_labels_independent {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WN d → Ω → ℝ}
    (hW : HigherDimLFPP.IsWhiteNoise P W) (S : ι → Set (Rd d)) (c : ι → Scale)
    (hS : Pairwise (fun i j => Disjoint (S i) (S j))) (bad : ι → Set Ω)
    (hbad : E24PermittedLabels P W S c bad) : iIndepSet bad P := by
  rcases hbad with ⟨hm, hlocal | ⟨κ, hκ, hprod⟩⟩
  · exact e24_independent_fine_labels hW S hS (fun i => (c i).1) bad hlocal
  · have : ∀ i, IsMarkovKernel (κ i) := hκ
    let X := fun ω i => e24NoiseObservation W (S i) (c i) ω
    have hXm (i : ι) : Measurable[wnsSigma P W (S i) (c i).1] (fun ω => X ω i) := by
      refine (@measurable_pi_iff _ _ _ (wnsSigma P W (S i) (c i).1) _ _).2 ?_
      intro f
      exact measurable_wnsSigma_of_ae_eq (hW.measurable f.1) f.2 EventuallyEq.rfl
    have hX : Measurable X := measurable_pi_iff.2 fun i =>
      (hXm i).mono (wnsComplete_le _ P) le_rfl
    have hXi : iIndepFun (fun i ω => X ω i) P :=
      (iIndepFun_iff_iIndep _ _ _).2
        (iIndep_of_iIndep_of_le (e24_independent_fine_noise hW S hS (fun i => (c i).1))
          (fun i => (hXm i).comap_le))
    have hY : Measurable (e24BadIndicator bad) := by
      apply measurable_pi_iff.2
      intro i
      exact Measurable.ite (hm i) measurable_const measurable_const
    have hi := e24_conditional_label_independence
      (fun i => wnsNoiseSpace (S i) (c i).1 → ℝ) P X hX
      (e24BadIndicator bad) hY κ hXi hprod
    simpa [e24BadIndicator] using hi

end PositiveQMetric
