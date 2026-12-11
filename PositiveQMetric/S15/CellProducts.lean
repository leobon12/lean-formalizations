import PositiveQMetric.S12.ConditionalBlocks
import Mathlib.Probability.Independence.InfinitePi

/-!
# Countable products of translated-cell observations

SV-15.3, Proposition 13.10, paper pp. 61–62, text lines 3276–3288.
The §12.17 provider gives finite projected product laws. Countability puts
these laws on one event; finite independence then identifies the complete
countable law with the infinite product. The kernels are full state kernels,
so this argument does not replace the metric by its observations.
-/

noncomputable section
open MeasureTheory ProbabilityTheory

namespace PositiveQMetric.S15

/-- The finite projected product identities of §12.17 imply independence
of the whole countable family on one common conditioning event. -/
theorem ae_iIndepFun_of_finite_product_laws
    {S M I : Type*} [MeasurableSpace S] [MeasurableSpace M] [Countable I]
    {T : I → Type*} [∀ i, MeasurableSpace (T i)]
    (ν : Measure S) (κ : Kernel S M) [IsMarkovKernel κ]
    (Y : ∀ i, M → T i) (hY : ∀ i, Measurable (Y i))
    (hfinite : ∀ J : Finset I, ∀ᵐ s ∂ν,
      (κ s).map (fun (m : M) (j : J) => Y j m) =
        Measure.pi (fun j : J => (κ s).map (Y j))) :
    ∀ᵐ s ∂ν, iIndepFun Y (κ s) := by
  have hcommon := ae_all_iff.mpr hfinite
  filter_upwards [hcommon] with s hs
  apply iIndepFun_iff_finset.mpr
  intro J
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun j : J => (hY j).aemeasurable)).mpr
  exact hs J

/-- Cylinder uniqueness identifies the complete countable observation law.
Every factor is the marginal of the same conditional state kernel. -/
theorem ae_countable_product_of_finite_product_laws
    {S M I : Type*} [MeasurableSpace S] [MeasurableSpace M] [Countable I]
    {T : I → Type*} [∀ i, MeasurableSpace (T i)]
    (ν : Measure S) (κ : Kernel S M) [IsMarkovKernel κ]
    (Y : ∀ i, M → T i) (hY : ∀ i, Measurable (Y i))
    (hfinite : ∀ J : Finset I, ∀ᵐ s ∂ν,
      (κ s).map (fun (m : M) (j : J) => Y j m) =
        Measure.pi (fun j : J => (κ s).map (Y j))) :
    ∀ᵐ s ∂ν, (κ s).map (fun m i => Y i m) =
      Measure.infinitePi (fun i => (κ s).map (Y i)) := by
  filter_upwards [ae_iIndepFun_of_finite_product_laws ν κ Y hY hfinite] with s hs
  exact hs.map_fun_eq_infinitePi_map hY

end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.ae_iIndepFun_of_finite_product_laws
#print axioms PositiveQMetric.S15.ae_countable_product_of_finite_product_laws
