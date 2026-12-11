import PositiveQMetric.Lit.LSICountableMGF
import PositiveQMetric.Lit.LSITail

/-!
Independent conditioning in Lemma 2.4. The displayed kernel fixes the extra
datum and samples fresh Gaussian coordinates; its joint law is the product
law. The exceptional set of data is independent of the deviation parameter.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open GaussianLQG GaussianLQG.GaussLp
open scoped NNReal ENNReal ProbabilityTheory

namespace PositiveQMetric.Lit

/-- Sharp concentration conditionally on independent additional data, in
conditional-kernel form. Centering integrates only over the Gaussian noise.
The kernel `id × const stdP` is the conditional law of the pair given the
additional datum under the product law `ν.prod stdP`. -/
theorem conditionalGaussian_concentration
    {S : Type*} [MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν]
    {F : S × Coord → ℝ} (hFm : Measurable F) (hFi : Integrable F (ν.prod stdP))
    {L : ℝ≥0}
    (hL : ∀ᵐ s ∂ν, ∀ n : ℕ, ∀ᵐ y ∂stdP, LipschitzWith L
      (fun x : EuclideanSpace ℝ (Fin n) => F (s, joinN n x.ofLp y))) :
    ∀ᵐ s ∂ν, ∀ u : ℝ, 0 ≤ u →
      (((Kernel.id : Kernel S S) ×ₖ Kernel.const S stdP) s).real
        {p | u < |F p - ∫ y, F (p.1, y) ∂stdP|} ≤
          2 * Real.exp (-u ^ 2 / (2 * (L : ℝ) ^ 2)) := by
  have hc : Measurable (fun s => ∫ y, F (s, y) ∂stdP) :=
    hFm.stronglyMeasurable.integral_prod_right'.measurable
  filter_upwards [hL, hFi.prod_right_ae] with s hs hsi
  have hsm : Measurable (fun y => F (s, y)) :=
    hFm.comp (measurable_const.prodMk measurable_id)
  have hsg := countableGaussian_hasSubgaussianMGF hsm hsi hs
  intro u hu
  have hset : MeasurableSet {p : S × Coord | u < |F p - ∫ y, F (p.1, y) ∂stdP|} := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply, Function.comp_apply] using
      measurableSet_lt measurable_const ((hFm.sub (hc.comp measurable_fst)).norm)
  change ((((Kernel.id : Kernel S S) ×ₖ Kernel.const S stdP) s)
    {p | u < |F p - ∫ y, F (p.1, y) ∂stdP|}).toReal ≤ _
  rw [Kernel.id_prod_apply' (Kernel.const S stdP) s hset]
  change stdP.real {y | u < |F (s, y) - ∫ y', F (s, y') ∂stdP|} ≤ _
  calc
    stdP.real {y | u < |F (s, y) - ∫ y', F (s, y') ∂stdP|} ≤
        stdP.real {y | u ≤ |F (s, y) - ∫ y', F (s, y') ∂stdP|} :=
      measureReal_mono
        (fun y hy => (show u < |F (s, y) - ∫ y', F (s, y') ∂stdP| from hy).le)
        (measure_ne_top _ _)
    _ ≤ _ := by
      simpa only [NNReal.coe_pow] using measureReal_abs_ge_le_of_hasSubgaussianMGF hsg hu

end PositiveQMetric.Lit
