import LBMHigherDim.ConeLBM.CovPalm.Susp
import LBMHigherDim.Cone.Split
import LBMHigherDim.Cone.RadialTwo
import GMCTilings.Rerooting.Campbell
import GMCTilings.Rerooting.Flow

/-!
# Lemma L6.10 and Proposition L6.11 for the fields, every `d ≥ 2` (`SuspFieldInput`)

GMCTilings proves that its rooted measure `𝕄` is the suspension of `Cone_α ⊗ Λ` by the dilation flow
(`rootedMeasure_eq_suspension`, (★) of T4) and that `𝕄` is the image of `Leb ⊗ Law(H) ⊗ Λ` under
`(c, H, w) ↦ (H − α log|·| + c, w)` (`rootedMeasure_eq_map`), both for `d ≥ 3`. Their proofs use `3 ≤ d` only through
`radialInput_lgfRadialLaw` and `map_radialPath_sphericalPart_eq_prod`; with LBM-CONE's `radialInput_lgfRadialLaw'` and
`map_radialPath_sphericalPart_eq_prod_two_le` (every `d ≥ 2`) the same proofs run for `d = 2`. They are replayed below
verbatim (suffix `_two_le`), giving **`suspFieldInput : SuspFieldInput d`**.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric BouRabeeGwynne ParameterizedWalk GMCTilings GMCTilings.Cone GMCTilings.Rerooting
open HigherDimLFPP (Rd)

variable {d : ℕ}

section Field

variable {α Q κ : ℝ} {W : Type*} [MeasurableSpace W] {Λ : Measure W} {Dw : Ioi (0 : ℝ) → W → W}

theorem ae_isGoodLGF_two_le (hd : 2 ≤ d) : ∀ᵐ f ∂normLGFLaw d, IsGoodLGF f := by
  filter_upwards [ae_isRegularField_normLGFLaw hd,
    ae_sublinear_radialPath hd (radialInput_lgfRadialLaw' hd).sublinear] with f h1 h2
  exact ⟨h1, h2⟩

theorem dilationLaw_jointDil_two_le (hd : 2 ≤ d) (hΛ : DilationLaw Λ Dw) : DilationLaw ((sphericalLaw d).prod Λ) (jointDil (d := d) Dw) := by
  have hd2 : 2 ≤ d := hd
  have := hΛ.prob
  have := isProbabilityMeasure_sphericalLaw (d := d) hd2
  refine ⟨inferInstance, ?_, fun r => ?_⟩
  · refine Measurable.prodMk ?_ ?_
    · exact measurable_affineComp_uncurry.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    · exact hΛ.measurable.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  · have h1 : (sphericalLaw d).map (sphDil (d := d) r) = sphericalLaw d :=
      map_affineComp_sphericalLaw hd2 (radialInput_lgfRadialLaw' hd).sublinear r.2
    have hm1 : Measurable (sphDil (d := d) r) := measurable_affineComp _ _
    have := Measure.map_prod_map (sphericalLaw d) Λ hm1 (hΛ.measurable_apply r)
    rw [h1, hΛ.invariant] at this
    exact this.symm

theorem map_fieldOf_prod_two_le (hd : 2 ≤ d) (hκ : 0 < κ) (hΛ : DilationLaw Λ Dw) :
    ((coneRadialLaw d κ).prod ((sphericalLaw d).prod Λ)).map (fieldOf α) = (coneFieldLaw d α κ).prod Λ := by
  have hd2 : 2 ≤ d := hd
  have := hΛ.prob
  have := isProbabilityMeasure_sphericalLaw (d := d) hd2
  have := (radialInput_lgfRadialLaw' hd).isProbabilityMeasure_coneRadialLaw hκ
  have hm := measurable_coneMap (d := d) α
  have : IsProbabilityMeasure (coneFieldLaw d α κ) := by
    unfold coneFieldLaw
    infer_instance
  symm
  refine Measure.prod_eq fun A B hA hB => ?_
  have hfm := measurable_fieldOf (d := d) (W := W) α
  rw [Measure.map_apply hfm (hA.prod hB), Measure.prod_apply (hfm (hA.prod hB)), coneFieldLaw, Measure.map_apply hm hA,
    Measure.prod_apply (hm hA), ← lintegral_mul_const _ (measurable_measure_prodMk_left (hm hA))]
  refine lintegral_congr fun S => ?_
  have hset : Prod.mk S ⁻¹' (fieldOf α ⁻¹' A ×ˢ B) = (Prod.mk S ⁻¹' (coneMap α ⁻¹' A)) ×ˢ B := by
    ext ⟨g, w⟩
    simp [fieldOf]
  rw [hset, Measure.prod_prod]

theorem rootedMeasure_eq_map_two_le (hd : 2 ≤ d) {W : Type*} [MeasurableSpace W] (Λ : Measure W) [SFinite Λ] :
    rootedMeasure d α Λ = (((volume : Measure ℝ).prod (normLGFLaw d)).prod Λ).map fun y => (gField α y.1.1 y.1.2, y.2) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := hd
  have hP := GMCTilings.isProbabilityMeasure_lgfRadialLaw (d := d) hd2
  have hS := isProbabilityMeasure_sphericalLaw (d := d) hd2
  have hN := isProbabilityMeasure_normLGFLaw (d := d) hd2
  obtain ⟨T, hT, hTe⟩ := exists_measurable_radialPath (d := d)
  have hmf : Measurable fun H : DistRd d => (T H, sphericalPart H) := hT.prodMk measurable_sphericalPart
  have hpair : (normLGFLaw d).map (fun H : DistRd d => (T H, sphericalPart H)) = (lgfRadialLaw d).prod (sphericalLaw d) := by
    rw [← map_radialPath_sphericalPart_eq_prod_two_le hd]
    refine Measure.map_congr ?_
    filter_upwards [ae_isRegularField_normLGFLaw hd2] with f hf
    rw [hTe f hf.continuous]
  have hm2 : Measurable fun y : (ℝ × DistRd d) × W => ((gField α y.1.1 y.1.2, y.2) : DistRd d × W) := by
    refine Measurable.prodMk (Measurable.addConst ?_ (measurable_fst.comp measurable_fst)) measurable_snd
    refine measurable_distOn_iff.2 fun φ => ?_
    show Measurable fun y : (ℝ × DistRd d) × W => y.1.2 φ + logD α 0 φ
    exact ((measurable_distOn_apply φ).comp (measurable_snd.comp measurable_fst)).add_const _
  have hgood := ae_isGoodLGF_two_le (d := d) hd
  refine Measure.ext fun E hE => ?_
  have hindE : Measurable (E.indicator (1 : DistRd d × W → ℝ≥0∞)) := measurable_one.indicator hE
  rw [Measure.map_apply hm2 hE, rootedMeasure, Measure.map_apply (measurable_rootedOf α) hE, Measure.prod_apply (measurable_rootedOf α hE),
    Measure.prod_apply (hm2 hE), lintegral_prod _ (measurable_measure_prodMk_left (measurable_rootedOf α hE)).aemeasurable,
    lintegral_prod _ (measurable_measure_prodMk_left (hm2 hE)).aemeasurable]
  refine lintegral_congr fun c => ?_
  -- at fixed `c`: the function of `(S, g')`
  set Φ : C(ℝ, ℝ) × DistRd d → ℝ≥0∞ := fun p => Λ {w | ((addConst (coneMap α p) c, w) : DistRd d × W) ∈ E} with hΦ
  have hΦm : Measurable Φ := by
    have h0 : Measurable fun p : C(ℝ, ℝ) × DistRd d => addConst (coneMap α p) c := Measurable.addConst (measurable_coneMap α) measurable_const
    have h1 : Measurable fun q : (C(ℝ, ℝ) × DistRd d) × W => ((addConst (coneMap α q.1) c, q.2) : DistRd d × W) := (h0.comp measurable_fst).prodMk measurable_snd
    exact measurable_measure_prodMk_left (h1 hE)
  have hL : ∫⁻ S, ((sphericalLaw d).prod Λ) (Prod.mk ((c, S) : ℝ × C(ℝ, ℝ)) ⁻¹' (rootedOf α ⁻¹' E)) ∂lgfRadialLaw d =
      ∫⁻ p, Φ p ∂((lgfRadialLaw d).prod (sphericalLaw d)) := by
    rw [lintegral_prod _ hΦm.aemeasurable]
    refine lintegral_congr fun S => ?_
    have hsec : MeasurableSet (Prod.mk ((c, S) : ℝ × C(ℝ, ℝ)) ⁻¹' (rootedOf (d := d) (W := W) α ⁻¹' E)) := measurable_prodMk_left (measurable_rootedOf α hE)
    rw [Measure.prod_apply hsec]
    rfl
  rw [hL, ← hpair, lintegral_map hΦm hmf]
  refine lintegral_congr_ae ?_
  filter_upwards [hgood] with H hH
  have hTH : T H = radialPath H := hTe H hH.regular.continuous
  have e : gField α c H = addConst (coneMap α (T H, sphericalPart H)) c := by
    rw [hTH, ← add_logIns_eq_coneMap hd1 hH]
    rfl
  show Φ (T H, sphericalPart H) = Λ {w | ((gField α c H, w) : DistRd d × W) ∈ E}
  rw [e]

theorem rootedMeasure_eq_suspension_two_le (hd : 2 ≤ d) (hκ : 0 < κ) (hQ : Q = κ + α) (hΛ : DilationLaw Λ Dw) :
    rootedMeasure d α Λ = suspension (ENNReal.ofReal κ) (coneW d α κ Λ) (flowW Q Dw) := by
  have hd1 : 1 ≤ d := by omega
  have hA := radialInput_lgfRadialLaw' (d := d) hd
  have hP := hA.recordLaw hκ
  have hL := dilationLaw_jointDil_two_le hd hΛ
  have := hL.prob
  have := hΛ.prob
  have := hP.isProbabilityMeasure_palmLaw
  have hflow := measurable_flowFull (κ := κ) hL
  have hsub : ∀ᵐ p ∂(((volume : Measure ℝ).prod (palmLaw (lgfRadialLaw d) κ)).prod ((sphericalLaw d).prod Λ)), IsSublinear p.1.2 := by
    have h1 : ∀ᵐ p ∂((volume : Measure ℝ).prod (palmLaw (lgfRadialLaw d) κ)), IsSublinear p.2 :=
      Measure.quasiMeasurePreserving_snd.ae hP.ae_sublinear_palmLaw
    exact Measure.quasiMeasurePreserving_fst.ae h1
  rw [rootedMeasure, prod_prod_eq_smul_map_flowFull hP hL, Measure.map_smul]
  · rw [suspension]
    congr 1
    rw [Measure.map_map (measurable_rootedOf α) hflow]
    -- rewrite the cone as an image
    have hcone : coneW d α κ Λ = ((palmLaw (lgfRadialLaw d) κ).prod ((sphericalLaw d).prod Λ)).map (fieldOf α) := by
      rw [coneW, ← coneRadialLaw_eq_palmLaw, map_fieldOf_prod_two_le hd hκ hΛ]
    rw [hcone]
    set μ := (palmLaw (lgfRadialLaw d) κ).prod ((sphericalLaw d).prod Λ) with hμ
    have hf := measurable_fieldOf (d := d) (W := W) α
    have hprod : (volume : Measure ℝ).prod (μ.map (fieldOf α)) = ((volume : Measure ℝ).prod μ).map (fun p => (p.1, fieldOf α p.2)) := by
      have := Measure.map_prod_map (volume : Measure ℝ) μ measurable_id hf
      rw [Measure.map_id] at this
      exact this
    have hassoc : ((volume : Measure ℝ).prod μ) = (((volume : Measure ℝ).prod (palmLaw (lgfRadialLaw d) κ)).prod ((sphericalLaw d).prod Λ)).map
        MeasurableEquiv.prodAssoc := by
      rw [hμ, Measure.prodAssoc_prod]
    have hmflow : Measurable fun p : ℝ × (DistRd d × W) => flowW (d := d) Q Dw p.1 p.2 := by
      refine Measurable.prodMk ?_ ?_
      · have hr : Measurable fun p : ℝ × (DistRd d × W) => (⟨Real.exp (-p.1), Real.exp_pos _⟩ : Ioi (0 : ℝ)) :=
          (Real.measurable_exp.comp measurable_fst.neg).subtype_mk
        have h1 : Measurable fun p : ℝ × (DistRd d × W) => affineComp (Real.exp (-p.1)) 0 p.2.1 :=
          measurable_affineComp_uncurry.comp (hr.prodMk (measurable_fst.comp measurable_snd))
        exact Measurable.addConst h1 (((measurable_subtype_coe.comp hr).log.const_mul Q).add measurable_const)
      · refine hΛ.measurable.comp (Measurable.prodMk ?_ (measurable_snd.comp measurable_snd))
        exact (Real.measurable_exp.comp measurable_fst.neg).subtype_mk
    have hsnd : Measurable fun p : ℝ × (C(ℝ, ℝ) × (DistRd d × W)) => (p.1, fieldOf α p.2) := measurable_fst.prodMk (hf.comp measurable_snd)
    rw [hprod, hassoc, Measure.map_map hmflow hsnd, Measure.map_map (hmflow.comp hsnd) MeasurableEquiv.prodAssoc.measurable]
    refine Measure.map_congr ?_
    filter_upwards [hsub] with p hp
    obtain ⟨⟨τ, S⟩, g, w⟩ := p
    exact rootedOf_flowFull hd1 hQ hp τ g w
  · exact (measurable_rootedOf α).aemeasurable

end Field

/-- **`SuspFieldInput d`** (Lemma L6.10, Proposition L6.11 for the fields), every `d ≥ 2`. -/
theorem suspFieldInput : SuspFieldInput d := by
  intro γ hγ
  have hd := hγ.two_le
  have hκ := coupling_sub_alpha_pos hγ
  have e : brownSusp d (GMCTilings.alpha d γ) = rootedMeasure d (GMCTilings.alpha d γ) (bmR d) := by
    rw [rootedMeasure_eq_map_two_le hd (bmR d)]
    rfl
  rw [e]
  exact rootedMeasure_eq_suspension_two_le hd hκ (by ring) dilationLaw_bmR

end LBMHigherDim
