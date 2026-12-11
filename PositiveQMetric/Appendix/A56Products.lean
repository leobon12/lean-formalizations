import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Independence.Integration

/-!
# Finite products of conditional kernels

Local measure-theoretic helpers for Lemma A.5 of the positive-Q metric paper,
pp. 100–101. The product kernel below has its literal product-measure fibers.
-/

noncomputable section

open MeasureTheory ProbabilityTheory MeasurableSpace Set Function
open scoped ENNReal

namespace PositiveQMetric.Appendix

variable {ι : Type*} [Fintype ι] {S T : ι → Type*}
  [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSpace (T i)]

/-- The finite product of probability kernels, with independently varying bases. -/
def finiteProductKernel (K : ∀ i, Kernel (S i) (T i)) [∀ i, IsMarkovKernel (K i)] :
    Kernel (∀ i, S i) (∀ i, T i) where
  toFun x := Measure.pi fun i => K i (x i)
  measurable' := by
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_pi.symm (IsPiSystem.pi fun _ => isPiSystem_measurableSet)
    rintro _ ⟨s, hs, rfl⟩
    simp only [mem_univ_pi] at hs
    simp only [Measure.pi_pi]
    exact Finset.measurable_prod _ fun i _ =>
      ((K i).measurable_coe (hs i)).comp (measurable_pi_apply i)

instance (K : ∀ i, Kernel (S i) (T i)) [∀ i, IsMarkovKernel (K i)] :
    IsMarkovKernel (finiteProductKernel K) := by
  constructor
  intro x
  change IsProbabilityMeasure (Measure.pi fun i => K i (x i))
  infer_instance

/-- Pairing two vectors is the inverse of splitting a vector of pairs. -/
def coordinatePairEquiv : ((∀ i, S i) × (∀ i, T i)) ≃ᵐ (∀ i, S i × T i) where
  toFun p i := (p.1 i, p.2 i)
  invFun z := (fun i => (z i).1, fun i => (z i).2)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    change Measurable (fun p : (∀ i, S i) × (∀ i, T i) => fun i => (p.1 i, p.2 i))
    exact Measurable.of_eval fun _ => by fun_prop
  measurable_invFun := by
    exact (Measurable.of_eval fun _ => by fun_prop).prodMk
      (Measurable.of_eval fun _ => by fun_prop)

/-- Finite products commute with disintegration, after pairing the coordinates. -/
theorem finiteProductKernel_disintegrate
    (ν : ∀ i, Measure (S i)) [∀ i, IsProbabilityMeasure (ν i)]
    (K : ∀ i, Kernel (S i) (T i)) [∀ i, IsMarkovKernel (K i)] :
    (Measure.pi ν ⊗ₘ finiteProductKernel K).map coordinatePairEquiv =
      Measure.pi (fun i => ν i ⊗ₘ K i) := by
  classical
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply coordinatePairEquiv.measurable (MeasurableSet.univ_pi hs),
    Measure.compProd_apply (coordinatePairEquiv.measurable (MeasurableSet.univ_pi hs))]
  have hf (i) : Measurable (fun x : S i => K i x ((Prod.mk x) ⁻¹' s i)) :=
    Kernel.measurable_kernel_prodMk_left (hs i)
  have hsep (x : ∀ i, S i) :
      finiteProductKernel K x
        ((Prod.mk x) ⁻¹' (coordinatePairEquiv ⁻¹' univ.pi s)) =
        ∏ i, K i (x i) ((Prod.mk (x i)) ⁻¹' s i) := by
    change (Measure.pi fun i => K i (x i)) _ = _
    have heq : (Prod.mk x) ⁻¹' (coordinatePairEquiv ⁻¹' univ.pi s) =
        univ.pi (fun i => (Prod.mk (x i)) ⁻¹' s i) := by
      ext y
      simp [coordinatePairEquiv]
    rw [heq, Measure.pi_pi]
  simp_rw [hsep, Measure.compProd_apply (hs _)]
  have h := lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
    (fun i (x : ∀ i, S i) => K i (x i) ((Prod.mk (x i)) ⁻¹' s i))
    (iIndepFun_pi (μ := ν) fun i => (hf i).aemeasurable)
    (fun i => (hf i).comp (measurable_pi_apply i))
  rw [h]
  apply Finset.prod_congr rfl
  intro i _
  exact (measurePreserving_eval ν i).lintegral_comp (hf i)

end PositiveQMetric.Appendix
