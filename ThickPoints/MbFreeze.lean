import Mathlib

/-!
# Step H8 (two starting points), part 0: freezing

`lintegral_indep`, `lintegral_freeze`: integrating out a variable which is independent of the past.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped RealInnerProductSpace NNReal ENNReal

namespace ThickPoints.Mb

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem lintegral_indep {S T : Type*} [mS : MeasurableSpace S] [mT : MeasurableSpace T] {P : Measure Ω} [IsProbabilityMeasure P] {V : Ω → S} {W : Ω → T}
    (hV : Measurable V) (hW : Measurable W) (hi : IndepFun V W P) {F : S × T → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (V ω, W ω) ∂P = ∫⁻ ω, ∫⁻ ω', F (V ω, W ω') ∂P ∂P := by
  have : IsProbabilityMeasure (P.map W) := ⟨by rw [Measure.map_apply hW .univ]; simp⟩
  rw [← lintegral_map hF (hV.prodMk hW), (indepFun_iff_map_prod_eq_prod_map_map hV.aemeasurable hW.aemeasurable).1 hi, lintegral_prod _ hF.aemeasurable,
    lintegral_map hF.lintegral_prod_right' hV]
  exact lintegral_congr fun ω => lintegral_map (hF.comp measurable_prodMk_left) hW

/-- **Freezing.** `V` is independent of the `σ`-algebra `ℋ`, and `F(v, ·)` is known from `ℋ`. -/
theorem lintegral_freeze {S : Type*} [mS : MeasurableSpace S] {P : Measure Ω} [IsProbabilityMeasure P] {V : Ω → S} (hV : Measurable V)
    {ℋ : MeasurableSpace Ω} (hℋ : ℋ ≤ mΩ) (hi : Indep (MeasurableSpace.comap V mS) ℋ P)
    {F : S × Ω → ℝ≥0∞} (hF : @Measurable (S × Ω) ℝ≥0∞ (@Prod.instMeasurableSpace S Ω _ ℋ) _ F) :
    ∫⁻ ω, F (V ω, ω) ∂P = ∫⁻ ω, ∫⁻ ω', F (V ω, ω') ∂P ∂P := by
  have hid : @Measurable Ω Ω mΩ ℋ fun ω => ω := measurable_id'' hℋ
  refine lintegral_indep (mΩ := mΩ) (mT := ℋ) (W := fun ω => ω) hV hid ?_ hF
  rw [IndepFun_iff_Indep]
  exact (MeasurableSpace.comap_id (m := ℋ)).symm ▸ hi

end ThickPoints.Mb
