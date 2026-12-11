import PositiveQMetric.Appendix.A56
import Mathlib.Probability.Independence.Conditional
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Conditional products of complete independent blocks

SV-12.15, the disintegration argument used in Proposition 12.17, paper §12.7,
pp. 49–50, text lines 2621–2657. The conditioning coordinate retains all block
noise coordinates and the independent complementary noise. The conclusion is
one almost-everywhere equality of full probability measures, so each factor
literally depends on its own noise coordinate.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal

namespace PositiveQMetric

/-- Adjoining a code measurable from its own complete noise restriction
preserves mutual independence of the whole blocks. The noise restriction
itself may have an arbitrary measurable carrier. -/
theorem independent_blocks_of_local_measurable_codes
    {Ω ι : Type*} [MeasurableSpace Ω]
    {S T : ι → Type*} [∀ i, MeasurableSpace (S i)]
    [∀ i, MeasurableSpace (T i)] [∀ i, StandardBorelSpace (T i)]
    [∀ i, Nonempty (T i)] (μ : Measure Ω)
    {X : ∀ i, Ω → S i} {Y : ∀ i, Ω → T i}
    (hind : iIndepFun X μ)
    (hY : ∀ i, Measurable[(inferInstance : MeasurableSpace (S i)).comap (X i)] (Y i)) :
    iIndepFun (fun i ω => (X i ω, Y i ω)) μ := by
  choose Φ hΦ heq using fun i => (hY i).exists_eq_measurable_comp
  have hi := hind.comp (fun i x => (x, Φ i x))
    (fun i => measurable_id.prodMk (hΦ i))
  simpa only [heq, Function.comp_def] using hi

/-- SV-12.15: complete independent pairs, together with independent
complementary noise, have the product conditional law given the full noise.
This is the generic Appendix A.5 theorem on the present block carriers. -/
theorem conditional_product_of_independent_blocks
    {Ω ι C : Type*} [MeasurableSpace Ω] [Fintype ι] [MeasurableSpace C]
    {S T : ι → Type*} [∀ i, MeasurableSpace (S i)]
    [∀ i, MeasurableSpace (T i)] [∀ i, StandardBorelSpace (T i)]
    [∀ i, Nonempty (T i)] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : ∀ i, Ω → S i} {Y : ∀ i, Ω → T i} {X₀ : Ω → C}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hX₀ : Measurable X₀)
    (hind : iIndepFun (fun i ω => (X i ω, Y i ω)) μ)
    (hind₀ : IndepFun (fun ω => ((fun i => X i ω), (fun i => Y i ω))) X₀ μ) :
    ∀ᵐ x ∂μ.map (fun ω => ((fun i => X i ω), X₀ ω)),
      condDistrib (fun ω i => Y i ω) (fun ω => ((fun i => X i ω), X₀ ω)) μ x =
        Measure.pi (fun i => condDistrib (Y i) (X i) μ (x.1 i)) :=
  Appendix.lemmaA5_independentPairs_complement μ hX hY hX₀ hind hind₀

/-- The conditional factors remain local even when the other noise blocks
are retained: equality holds for every Borel rectangle on the same null set. -/
theorem conditional_rectangles_of_independent_blocks
    {Ω ι C : Type*} [MeasurableSpace Ω] [Fintype ι] [MeasurableSpace C]
    {S T : ι → Type*} [∀ i, MeasurableSpace (S i)]
    [∀ i, MeasurableSpace (T i)] [∀ i, StandardBorelSpace (T i)]
    [∀ i, Nonempty (T i)] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : ∀ i, Ω → S i} {Y : ∀ i, Ω → T i} {X₀ : Ω → C}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hX₀ : Measurable X₀)
    (hind : iIndepFun (fun i ω => (X i ω, Y i ω)) μ)
    (hind₀ : IndepFun (fun ω => ((fun i => X i ω), (fun i => Y i ω))) X₀ μ) :
    ∀ᵐ x ∂μ.map (fun ω => ((fun i => X i ω), X₀ ω)),
      ∀ s : ∀ i, Set (T i),
        condDistrib (fun ω i => Y i ω) (fun ω => ((fun i => X i ω), X₀ ω)) μ x
            (univ.pi s) =
          ∏ i, condDistrib (Y i) (X i) μ (x.1 i) (s i) := by
  filter_upwards [conditional_product_of_independent_blocks μ hX hY hX₀ hind hind₀]
    with x hx
  intro s
  rw [hx, Measure.pi_pi]

/-- A measurable transformation may depend on the conditioning coordinate.
The conditional kernel is its fiberwise pushforward. -/
theorem conditional_distribution_transform_with_noise
    {Ω S T Z : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace T] [StandardBorelSpace T] [Nonempty T]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → S} {Y : Ω → T}
    (hX : Measurable X) (hY : Measurable Y)
    {f : S × T → Z} (hf : Measurable f) :
    ∀ᵐ x ∂μ.map X,
      condDistrib (fun ω => f (X ω, Y ω)) X μ x =
        (condDistrib Y X μ x).map (fun y => f (x, y)) := by
  let κ : Kernel S Z := (Kernel.id ×ₖ condDistrib Y X μ).map f
  have hκ (x : S) : κ x = (condDistrib Y X μ x).map (fun y => f (x, y)) := by
    simp only [κ, Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.id_apply,
      Measure.dirac_prod]
    rw [Measure.map_map hf measurable_prodMk_left]
    rfl
  have hF : Measurable (fun p : S × T => (p.1, f p)) := measurable_fst.prodMk hf
  have hlaw : μ.map (fun ω => (X ω, f (X ω, Y ω))) = μ.map X ⊗ₘ κ := by
    calc
      μ.map (fun ω => (X ω, f (X ω, Y ω))) =
          (μ.map (fun ω => (X ω, Y ω))).map (fun p => (p.1, f p)) := by
        rw [Measure.map_map hF (hX.prodMk hY)]
        rfl
      _ = (μ.map X ⊗ₘ condDistrib Y X μ).map (fun p => (p.1, f p)) := by
        rw [compProd_map_condDistrib hX.aemeasurable hY.aemeasurable]
      _ = μ.map X ⊗ₘ κ := by
        ext s hs
        rw [Measure.map_apply hF hs, Measure.compProd_apply (hF hs),
          Measure.compProd_apply hs]
        apply lintegral_congr
        intro x
        rw [hκ, Measure.map_apply (show Measurable (fun y : T => f (x, y)) from
          hf.comp measurable_prodMk_left)
          (measurable_prodMk_left hs)]
        rfl
  filter_upwards [condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    hX (hf.comp (hX.prodMk hY)) hlaw] with x hx
  exact hx.trans (hκ x)

/-- SV-12.15: full-noise-measurable coordinatewise transformations preserve
the conditional product. The transformed factors may depend on all the noise. -/
theorem conditional_product_transform_of_independent_blocks
    {Ω ι C : Type*} [MeasurableSpace Ω] [Fintype ι] [MeasurableSpace C]
    {S T Z : ι → Type*} [∀ i, MeasurableSpace (S i)]
    [∀ i, MeasurableSpace (T i)] [∀ i, StandardBorelSpace (T i)]
    [∀ i, Nonempty (T i)] [∀ i, MeasurableSpace (Z i)]
    [∀ i, StandardBorelSpace (Z i)] [∀ i, Nonempty (Z i)]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : ∀ i, Ω → S i} {Y : ∀ i, Ω → T i} {X₀ : Ω → C}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hX₀ : Measurable X₀)
    (hind : iIndepFun (fun i ω => (X i ω, Y i ω)) μ)
    (hind₀ : IndepFun (fun ω => ((fun i => X i ω), (fun i => Y i ω))) X₀ μ)
    (Φ : ∀ i, (((∀ i, S i) × C) × T i) → Z i)
    (hΦ : ∀ i, Measurable (Φ i)) :
    ∀ᵐ x ∂μ.map (fun ω => ((fun i => X i ω), X₀ ω)),
      condDistrib (fun ω i => Φ i (((fun i => X i ω), X₀ ω), Y i ω))
          (fun ω => ((fun i => X i ω), X₀ ω)) μ x =
        Measure.pi (fun i => (condDistrib (Y i) (X i) μ (x.1 i)).map
          (fun y => Φ i (x, y))) := by
  have hnoise : Measurable (fun ω => ((fun i => X i ω), X₀ ω)) :=
    (Measurable.of_eval hX).prodMk hX₀
  have hvec : Measurable (fun ω i => Y i ω) := Measurable.of_eval hY
  let f : (((∀ i, S i) × C) × (∀ i, T i)) → ∀ i, Z i :=
    fun p i => Φ i (p.1, p.2 i)
  have hf : Measurable f := Measurable.of_eval fun i =>
    (hΦ i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  filter_upwards [conditional_distribution_transform_with_noise μ hnoise hvec hf,
    conditional_product_of_independent_blocks μ hX hY hX₀ hind hind₀] with x hx hprod
  change condDistrib (fun ω i => Φ i (((fun i => X i ω), X₀ ω), Y i ω))
    (fun ω => ((fun i => X i ω), X₀ ω)) μ x = _ at hx ⊢
  rw [hx, hprod]
  exact Measure.pi_map_pi fun i => ((hΦ i).comp measurable_prodMk_left).aemeasurable

end PositiveQMetric

#print axioms PositiveQMetric.conditional_product_of_independent_blocks
#print axioms PositiveQMetric.conditional_rectangles_of_independent_blocks
#print axioms PositiveQMetric.conditional_distribution_transform_with_noise
#print axioms PositiveQMetric.conditional_product_transform_of_independent_blocks
