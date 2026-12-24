import OddDimQuantumCones.Frozen.IsQuantumCone
import GMCTilings.Cone.Spherical
import GMCTilings.Cone.LevelAverage
import GMCTilings.Frozen.ConeRadialLawIsProbability
import GMCTilings.Frozen.EqConeRadialLawOfIsFirstPassageLimit
import LBMHigherDim.Cone.TheoremD
import LBMHigherDim.Cone.RadialTwo
import LBMHigherDim.Frozen.CopyMeasurableConeMap
import LBMHigherDim.Frozen.IsAlphaQuantumConeOfMapEq
import HigherDimLQGMetric.Frozen.NormLGFLawSpec

/-!
# The cone of Definition 2.1

The β-quantum cone of Definition 2.1 exists, and it is a cone in the sense of `GMCTilings.IsAlphaQuantumCone`, the predicate for
which the library `LBMHigherDim` proves the local limit theorem.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology

namespace OddDimQuantumCones.Br

open HigherDimLQGMetric

/-- A quantum cone (Definition 2.1) exists. -/
theorem exists_isQuantumCone (d : ℕ) (hodd : Odd d) (hd : 2 < d) {γ : ℝ} (hγ : LBMHigherDim.Subcritical d γ) {β : ℝ}
    (hβ : β < GMCTilings.coupling d γ) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P') (hs : Ω' → DistRd d),
      IsQuantumCone hodd hd hγ hβ hs P' := by
  have hd3 : 3 ≤ d := hd
  have hκ : 0 < GMCTilings.coupling d γ - β := sub_pos.2 hβ
  have := GMCTilings.coneRadialLaw_isProbability hd3 hκ
  have := GMCTilings.Cone.isProbabilityMeasure_sphericalLaw (d := d) (by omega)
  refine ⟨C(ℝ, ℝ) × DistRd d, inferInstance,
    (GMCTilings.coneRadialLaw d (GMCTilings.coupling d γ - β)).prod (GMCTilings.sphericalLaw d), inferInstance,
    fun w => LBMHigherDim.Copy.radialDist β w.1 + w.2, LBMHigherDim.Copy.measurable_coneMap β, ?_⟩
  refine ⟨C(ℝ, ℝ) × DistRd d, inferInstance,
    (GMCTilings.coneRadialLaw d (GMCTilings.coupling d γ - β)).prod (GMCTilings.sphericalLaw d), inferInstance,
    Prod.fst, Prod.snd, measurable_fst, measurable_snd, ?_, ?_, ?_, rfl⟩
  · rw [Measure.map_fst_prod, measure_univ, one_smul]
    exact LBMHigherDim.isFirstPassageLimit_coneRadialLaw (by omega) hκ
  · rw [Measure.map_snd_prod, measure_univ, one_smul]
  · exact indepFun_prod (X := fun x : C(ℝ, ℝ) => x) (Y := fun x : DistRd d => x) measurable_id measurable_id

/-- A cone of Definition 2.1 satisfies `GMCTilings.IsAlphaQuantumCone`, whose radial law is given by the Palm formula
`coneRadialLaw`: the first-passage limit of Theorem B is unique. -/
theorem isAlphaQuantumCone_of_isQuantumCone {d : ℕ} {hodd : Odd d} {hd : 2 < d} {γ : ℝ} {hγ : LBMHigherDim.Subcritical d γ}
    {β : ℝ} {hβ : β < GMCTilings.coupling d γ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {hs : Ω → DistRd d} (h : IsQuantumCone hodd hd hγ hβ hs P) :
    GMCTilings.IsAlphaQuantumCone d β (GMCTilings.coupling d γ - β) hs P := by
  obtain ⟨hm, Ω', _, P', _, X, G, hX, hG, hlim, hGlaw, hind, hlaw⟩ := h
  have hd3 : 3 ≤ d := hd
  have hκ : 0 < GMCTilings.coupling d γ - β := sub_pos.2 hβ
  have : IsProbabilityMeasure (P'.map X) := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  have hXlaw : P'.map X = GMCTilings.coneRadialLaw d (GMCTilings.coupling d γ - β) :=
    GMCTilings.eq_coneRadialLaw_of_isFirstPassageLimit hd3 hκ hlim
  have hpair : P'.map (fun w => (X w, G w)) =
      (GMCTilings.coneRadialLaw d (GMCTilings.coupling d γ - β)).prod (GMCTilings.sphericalLaw d) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hG.aemeasurable).1 hind, hXlaw, hGlaw]
  refine LBMHigherDim.isAlphaQuantumCone_of_map_eq (by omega) β hκ hm ?_
  rw [hlaw, ← hpair, Measure.map_map (LBMHigherDim.Copy.measurable_coneMap β) (hX.prodMk hG)]
  rfl

end OddDimQuantumCones.Br
