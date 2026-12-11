import Mathlib.Probability.Kernel.CondDistrib
import LQGMetric.Statement.Metric
import LQGMetric.Prob.CondCopies

/-!
# Conditional-copy equality gives a measurable scalar factor

SV-15.4, Proposition 13.10, paper p. 62, text lines 3289–3298.
This is the measure-theoretic step after pathwise uniqueness from the cells.
No unconditional moment assumption is needed: equality of independent copies
itself makes each conditional scalar law almost surely constant.
-/

noncomputable section
open MeasureTheory ProbabilityTheory

namespace PositiveQMetric.S15

/-- A real random variable with equal independent copies is almost surely
equal to its mean. The conclusion also proves its integrability implicitly;
no second moment is needed to identify the Dirac law. -/
theorem ae_eq_integral_of_independent_copy_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (hcopy : ∀ᵐ zz ∂μ.prod μ, X zz.1 = X zz.2) :
    ∀ᵐ ω ∂μ, X ω = ∫ ω', X ω' ∂μ := by
  filter_upwards [Measure.ae_ae_of_ae_prod hcopy] with ω hω
  have he := integral_congr_ae hω
  simpa only [integral_const, probReal_univ, one_smul] using he

/-- A scalar conditional law whose independent replicas agree is Dirac;
its measurable conditional barycenter is the required factor. -/
theorem determinedBy_of_conditional_copy_eq
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → S) (X : Ω → ℝ)
    (hY : Measurable Y) (hX : Measurable X)
    (hcopy : ∀ᵐ y ∂μ.map Y,
      ∀ᵐ xx ∂(condDistrib X Y μ y).prod (condDistrib X Y μ y), xx.1 = xx.2) :
    LQGMetric.AEDeterminedBy X Y μ := by
  let F : S → ℝ := fun y => ∫ x, x ∂condDistrib X Y μ y
  have hF : Measurable F := by
    exact (measurable_snd.stronglyMeasurable.integral_condDistrib
      (Y := X) (X := Y) (μ := μ)).measurable
  have hconst : ∀ᵐ y ∂μ.map Y, ∀ᵐ x ∂condDistrib X Y μ y, x = F y := by
    filter_upwards [hcopy] with y hy
    exact ae_eq_integral_of_independent_copy_eq _ id hy
  have hm : MeasurableSet {yx : S × ℝ | yx.2 = F yx.1} :=
    measurableSet_eq_fun measurable_snd (hF.comp measurable_fst)
  have hjoint : ∀ᵐ yx ∂μ.map Y ⊗ₘ condDistrib X Y μ, yx.2 = F yx.1 :=
    Measure.ae_compProd_of_ae_ae hm hconst
  rw [compProd_map_condDistrib hY.aemeasurable hX.aemeasurable] at hjoint
  refine ⟨F, hF, ?_⟩
  exact ae_of_ae_map (hY.prodMk hX).aemeasurable hjoint

/-- Conditioning on a measurable array preserves that entire array in the
conditional state copy. -/
theorem conditional_state_copy_preserves_array
    {M S : Type*} [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M]
    [MeasurableSpace S] [MeasurableEq S]
    (μ : Measure M) [IsProbabilityMeasure μ] (Y : M → S) (hY : Measurable Y) :
    ∀ᵐ mm ∂LQGMetric.condCopyMeasure id Y μ hY, Y mm.1 = Y mm.2 := by
  have hjoint : ∀ᵐ ym ∂μ.map (fun m => (Y m, m)), ym.1 = Y ym.2 :=
    ae_map_iff (hY.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun measurable_fst (hY.comp measurable_snd)) |>.mpr (ae_of_all _ fun _ => rfl)
  change ∀ᵐ ym ∂μ.map (fun m => (Y m, id m)), ym.1 = Y ym.2 at hjoint
  rw [← LQGMetric.condCopyMeasure_map_snd (Y := id) (μ := μ) hY measurable_id] at hjoint
  exact ae_of_ae_map ((hY.comp measurable_fst).prodMk measurable_snd).aemeasurable hjoint

/-- A coupling-invariant scalar readout is a measurable function of its array.
The invariant in the premise is proved geometrically from equal cell internal
metrics; it is not an external hypothesis for Proposition 13.10. -/
theorem determinedBy_of_coupling_fiber_equality
    {M S : Type*} [mM : MeasurableSpace M] [StandardBorelSpace M] [Nonempty M]
    [mS : MeasurableSpace S] [MeasurableEq S]
    (μ : Measure M) [IsProbabilityMeasure μ] (Y : M → S) (X : M → ℝ)
    (hY : Measurable Y) (hX : Measurable X)
    (hinvariant : ∀ ρ : Measure (M × M), ρ.map Prod.fst = μ → ρ.map Prod.snd = μ →
      ∀ᵐ mm ∂ρ, Y mm.1 = Y mm.2 → X mm.1 = X mm.2) :
    LQGMetric.AEDeterminedBy X Y μ := by
  let ρ := LQGMetric.condCopyMeasure id Y μ hY
  have hfst : ρ.map Prod.fst = μ := LQGMetric.condCopyMeasure_fst (Y := id) (μ := μ) hY
  have hsnd : ρ.map Prod.snd = μ := by
    have hj := LQGMetric.condCopyMeasure_map_snd (Y := id) (μ := μ) hY measurable_id
    have he := congrArg (fun ν => ν.map Prod.snd) hj
    have hl : ((LQGMetric.condCopyMeasure id Y μ hY).map
        (fun p : M × M => (Y p.1, p.2))).map (Prod.snd : S × M → M) =
        ρ.map Prod.snd := by
      exact Measure.map_map (f := fun p : M × M => (Y p.1, p.2))
        (g := (Prod.snd : S × M → M)) measurable_snd
        ((hY.comp measurable_fst).prodMk measurable_snd)
    rw [hl, Measure.map_map measurable_snd (hY.prodMk measurable_id)] at he
    simpa only [Function.comp_def, Measure.map_id] using he
  have heq : (fun mm : M × M => X mm.1) =ᵐ[ρ] (fun mm => X mm.2) := by
    filter_upwards [hinvariant ρ hfst hsnd, conditional_state_copy_preserves_array μ Y hY]
      with mm h hsame
    exact h hsame
  have hleft : (borel ℝ).comap (fun mm : M × M => X mm.1) ≤
      mM.comap (Prod.fst : M × M → M) := by
    change (borel ℝ).comap (X ∘ Prod.fst) ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hX.comap_le
  have hright : (borel ℝ).comap (fun mm : M × M => X mm.2) ≤
      mM.comap (Prod.snd : M × M → M) := by
    change (borel ℝ).comap (X ∘ Prod.snd) ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hX.comap_le
  have hind := (LQGMetric.condIndepEv_condCopy_fst (Y := id) (μ := μ) hY).mono hleft hright
  obtain ⟨F, hF, hXF⟩ := LQGMetric.aeDeterminedBy_of_condIndepEv_of_ae_eq
    (hY.comp measurable_fst) (hX.comp measurable_fst) hind heq
  refine ⟨F, hF, ?_⟩
  rw [Filter.EventuallyEq, ← hfst,
    ae_map_iff measurable_fst.aemeasurable (measurableSet_eq_fun hX (hF.comp hY))]
  exact hXF

end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.ae_eq_integral_of_independent_copy_eq
#print axioms PositiveQMetric.S15.determinedBy_of_conditional_copy_eq
