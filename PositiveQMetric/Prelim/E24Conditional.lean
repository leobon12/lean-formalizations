import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Independence.Integration

/-!
# Local residual random labels

The joint conditional product property is the source's meaning of
"independent local conditional kernels". Integrating it over independent
noise blocks proves joint independence of the labels, without asserting
that the labels are functions of the field.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Classical

namespace PositiveQMetric

/-- Independent local conditional kernels over independent noise blocks
give independent Boolean labels. Boolean labels suffice for the source's
good/bad events; no deterministic realization of a local metric is used.
The hypothesis is a factorization of the *joint conditional law* on finite
cylinders, not independence of the labels themselves. -/
theorem e24_conditional_label_independence {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] (N : ι → Type*) [∀ i, MeasurableSpace (N i)]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ∀ i, N i) (hX : Measurable X)
    (Y : Ω → ι → Bool) (hY : Measurable Y)
    (κ : ∀ i, Kernel (N i) Bool) [∀ i, IsMarkovKernel (κ i)]
    (hind : iIndepFun (fun i ω => X ω i) P)
    (hprod : ∀ s : Finset ι, ∀ᵐ x ∂P.map X,
      condDistrib Y X P x {y | ∀ i ∈ s, y i = true} =
        ∏ i ∈ s, κ i (x i) {true}) :
    iIndepSet (fun i => {ω | Y ω i = true}) P := by
  have hm (i : ι) : Measurable (fun x : N i => κ i x {true}) :=
    (κ i).measurable_coe (measurableSet_singleton true)
  have hq : iIndepFun (fun i ω => κ i (X ω i) {true}) P := hind.comp _ hm
  have hqm (i : ι) : Measurable (fun ω => κ i (X ω i) {true}) :=
    (hm i).comp ((measurable_pi_apply i).comp hX)
  have hlaw (s : Finset ι) :
      P (⋂ i ∈ s, {ω | Y ω i = true}) =
        ∫⁻ ω, ∏ i ∈ s, κ i (X ω i) {true} ∂P := by
    have hrect : MeasurableSet {y : ι → Bool | ∀ i ∈ s, y i = true} := by
      have he : {y : ι → Bool | ∀ i ∈ s, y i = true} =
          ⋂ i ∈ s, (fun y : ι → Bool => y i) ⁻¹' {true} := by ext; simp
      rw [he]
      exact Finset.measurableSet_biInter s (fun i _ =>
        (measurable_pi_apply i) (measurableSet_singleton true))
    have hcond := setLIntegral_preimage_condDistrib (μ := P) hX hY.aemeasurable
      hrect (MeasurableSet.univ : MeasurableSet (univ : Set (∀ i, N i)))
    simp only [preimage_univ, Measure.restrict_univ, univ_inter] at hcond
    have hevent : Y ⁻¹' {y | ∀ i ∈ s, y i = true} =
        ⋂ i ∈ s, {ω | Y ω i = true} := by ext; simp
    simpa only [hevent] using
      hcond.symm.trans (lintegral_congr_ae (ae_of_ae_map hX.aemeasurable (hprod s)))
  apply (iIndepSet_iff_meas_biInter (fun i =>
    ((measurable_pi_apply i).comp hY) (measurableSet_singleton true))).2
  intro s
  change P (⋂ i ∈ s, {ω | Y ω i = true}) = ∏ i ∈ s, P {ω | Y ω i = true}
  rw [hlaw s, lintegral_prod_eq_prod_lintegral_of_indepFun s _ hq hqm]
  apply Finset.prod_congr rfl
  intro i _
  simpa using (hlaw {i}).symm

#print axioms e24_conditional_label_independence

end PositiveQMetric
