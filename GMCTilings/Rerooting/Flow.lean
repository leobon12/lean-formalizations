import GMCTilings.Rerooting.Input4H
import GMCTilings.Rerooting.PalmFlow

/-!
# The dilation flow and the cone as a section: (★) (block F)

`𝕄 = Leb(dc) ⊗ Law(S) ⊗ L`, with fields `R[S] + g + c`, is the suspension of the cone law by the dilation flow, with factor `κ`:
`𝕄(Φ) = κ ∫dτ ∫Cone(dξ) Φ(a_τ ξ)`, `a_τ(f, w) = (f(e^{-τ} ·) - Qτ, D_{e^{-τ}} w)`.
For the radial part this is (2C.a): `(y, S) ↦ (σ_y(S), θ_{σ_y} S)` sends `dy ⊗ P` to `κ dσ ⊗ P^rec`, and it is inverted by `(σ, S⋆) ↦ (S⋆(-σ) + κσ, θ_{-σ} S⋆)`. No limit is involved.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace GMCTilings
namespace Rerooting

open Cone HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {κ : ℝ} {P : Measure C(ℝ, ℝ)}

/-- The flow on radial data: `(τ, S⋆) ↦ (X⋆_τ, θ_τ S⋆)`, with `X⋆_τ = S⋆(τ) - κτ`. -/
noncomputable def flowRad (κ : ℝ) (p : ℝ × C(ℝ, ℝ)) : ℝ × C(ℝ, ℝ) := (p.2 p.1 - κ * p.1, pathShift p.1 p.2)

theorem measurable_flowRad (κ : ℝ) : Measurable (flowRad κ) := by
  have h1 : Continuous fun p : ℝ × C(ℝ, ℝ) => p.2 p.1 := by fun_prop
  exact (h1.measurable.sub (measurable_const.mul measurable_fst)).prodMk measurable_pathShift_uncurry

/-- `J(y, S) = (σ_y(S), θ_{σ_y} S)` sends `dy ⊗ P` to `κ dσ ⊗ P^rec`: (2C.a), jointly. -/
theorem map_fp_recenter (hP : RecordLaw P κ) :
    ((volume : Measure ℝ).prod P).map (fun p => (fpM κ p, recenterM κ p)) = (ENNReal.ofReal κ) • ((volume : Measure ℝ).prod (palmLaw P κ)) := by
  have := hP.prob
  have := hP.isProbabilityMeasure_palmLaw
  have hκ := hP.pos
  have hm : Measurable fun p : ℝ × C(ℝ, ℝ) => (fpM κ p, recenterM κ p) := (measurable_fpM hκ).prodMk (measurable_recenterM hκ)
  rw [← Measure.prod_smul_right]
  have : IsFiniteMeasure ((ENNReal.ofReal κ) • palmLaw P κ) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  symm
  refine Measure.prod_eq fun A B hA hB => ?_
  have hset : (fun p : ℝ × C(ℝ, ℝ) => (fpM κ p, recenterM κ p)) ⁻¹' A ×ˢ B = fpM κ ⁻¹' A ∩ recenterM κ ⁻¹' B := by
    ext p
    simp
  rw [Measure.map_apply hm (hA.prod hB), hset, Measure.prod_apply_symm ((measurable_fpM hκ hA).inter (measurable_recenterM hκ hB))]
  have h1 := palmIntensity_apply (P := P) hκ hA hB
  have h2 := hP.palmIntensity_eq hB
  have h3 := palmIntensity_apply (P := P) hκ (measurableSet_Ioc (a := (0 : ℝ)) (b := 1)) hB
  have h4 := palmLaw_apply hκ hP.sublinear (P := P) hB
  have h5 : ∫⁻ S, palmMass κ A B S ∂P = ∫⁻ S, volume ((fun y : ℝ => (y, S)) ⁻¹' (fpM κ ⁻¹' A ∩ recenterM κ ⁻¹' B)) ∂P := rfl
  rw [← h5, ← h1, h2, h3, Measure.smul_apply, smul_eq_mul, Measure.smul_apply, smul_eq_mul, h4, mul_comm (volume A)]
  congr 1
  rw [← mul_assoc, ENNReal.mul_inv_cancel (by simpa using hκ) ENNReal.ofReal_ne_top, one_mul]

/-- **(★), radial**: `dy ⊗ P = κ (dτ ⊗ P^rec) ∘ flowRad⁻¹`. -/
theorem prod_eq_smul_map_flowRad (hP : RecordLaw P κ) :
    (volume : Measure ℝ).prod P = (ENNReal.ofReal κ) • ((volume : Measure ℝ).prod (palmLaw P κ)).map (flowRad κ) := by
  have := hP.prob
  have := hP.isProbabilityMeasure_palmLaw
  have hκ := hP.pos
  have hJ : Measurable fun p : ℝ × C(ℝ, ℝ) => (fpM κ p, recenterM κ p) := (measurable_fpM hκ).prodMk (measurable_recenterM hκ)
  set K : ℝ × C(ℝ, ℝ) → ℝ × C(ℝ, ℝ) := fun q => flowRad κ (-q.1, q.2) with hK
  have hKm : Measurable K := (measurable_flowRad κ).comp (measurable_fst.neg.prodMk measurable_snd)
  have hae : ∀ᵐ p ∂((volume : Measure ℝ).prod P), K (fpM κ p, recenterM κ p) = p := by
    have h1 : ∀ᵐ p ∂((volume : Measure ℝ).prod P), IsSublinear p.2 ∧ p.2 0 = 0 :=
      Measure.quasiMeasurePreserving_snd.ae (hP.sublinear.and hP.zero)
    filter_upwards [h1] with ⟨y, S⟩ ⟨hS, h0⟩
    have hfp : fpM κ (y, S) = firstPassage κ S y := fpM_of_sublinear hS
    have hpass : S (firstPassage κ S y) - κ * firstPassage κ S y = -y := (isLeast_firstPassage hκ hS y).1
    show flowRad κ (-fpM κ (y, S), recenterM κ (y, S)) = (y, S)
    rw [recenterM_of_sublinear hS, hfp]
    simp only [flowRad, Cone.recenter]
    have h0' : S 0 = 0 := h0
    refine Prod.ext ?_ ?_
    · simp only [pathShift_apply, add_neg_cancel, h0']
      linarith
    · ext u
      simp [pathShift_apply, h0']
  have hneg : ((volume : Measure ℝ).prod (palmLaw P κ)).map (fun q : ℝ × C(ℝ, ℝ) => (-q.1, q.2)) = (volume : Measure ℝ).prod (palmLaw P κ) := by
    have := Measure.map_prod_map (volume : Measure ℝ) (palmLaw P κ) measurable_neg measurable_id
    rw [Measure.map_neg_eq_self, Measure.map_id] at this
    exact this.symm
  calc (volume : Measure ℝ).prod P = ((volume : Measure ℝ).prod P).map (K ∘ fun p => (fpM κ p, recenterM κ p)) := by
        conv_lhs => rw [← Measure.map_id (μ := (volume : Measure ℝ).prod P)]
        refine Measure.map_congr ?_
        filter_upwards [hae] with p hp
        exact hp.symm
    _ = (((volume : Measure ℝ).prod P).map fun p => (fpM κ p, recenterM κ p)).map K := (Measure.map_map hKm hJ).symm
    _ = (ENNReal.ofReal κ) • ((volume : Measure ℝ).prod (palmLaw P κ)).map K := by
        rw [map_fp_recenter hP, Measure.map_smul]
        exact hKm.aemeasurable
    _ = _ := by
        congr 1
        have hc : K = flowRad κ ∘ fun q : ℝ × C(ℝ, ℝ) => (-q.1, q.2) := rfl
        have hmn : Measurable fun q : ℝ × C(ℝ, ℝ) => (-q.1, q.2) := measurable_fst.neg.prodMk measurable_snd
        have hmm := Measure.map_map (μ := (volume : Measure ℝ).prod (palmLaw P κ)) (measurable_flowRad κ) hmn
        rw [hc, ← hmm, hneg]

section Full

variable {Y : Type*} [MeasurableSpace Y] {L : Measure Y} {D : Ioi (0 : ℝ) → Y → Y}

/-- The flow on the whole data: `((τ, S⋆), ℓ) ↦ (flowRad (τ, S⋆), D_{e^{-τ}} ℓ)`. -/
noncomputable def flowFull (κ : ℝ) (D : Ioi (0 : ℝ) → Y → Y) (p : (ℝ × C(ℝ, ℝ)) × Y) : (ℝ × C(ℝ, ℝ)) × Y :=
  (flowRad κ p.1, D ⟨Real.exp (-p.1.1), Real.exp_pos _⟩ p.2)

theorem measurable_flowFull (hL : DilationLaw L D) : Measurable (flowFull κ D) := by
  refine ((measurable_flowRad κ).comp measurable_fst).prodMk ?_
  refine hL.measurable.comp (Measurable.prodMk ?_ measurable_snd)
  exact (Real.measurable_exp.comp (measurable_fst.comp measurable_fst).neg).subtype_mk

/-- **(★), with the factor that scales.** -/
theorem prod_prod_eq_smul_map_flowFull (hP : RecordLaw P κ) (hL : DilationLaw L D) :
    ((volume : Measure ℝ).prod P).prod L =
      (ENNReal.ofReal κ) • (((volume : Measure ℝ).prod (palmLaw P κ)).prod L).map (flowFull κ D) := by
  have := hP.prob
  have := hP.isProbabilityMeasure_palmLaw
  have := hL.prob
  have hm := measurable_flowFull (κ := κ) hL
  refine Measure.ext fun E hE => ?_
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hm hE, Measure.prod_apply hE, Measure.prod_apply (hm hE)]
  have hsec : ∀ q : ℝ × C(ℝ, ℝ), L (Prod.mk q ⁻¹' (flowFull κ D ⁻¹' E)) = L (Prod.mk (flowRad κ q) ⁻¹' E) := by
    intro q
    have hset : Prod.mk q ⁻¹' (flowFull κ D ⁻¹' E) = D ⟨Real.exp (-q.1), Real.exp_pos _⟩ ⁻¹' (Prod.mk (flowRad κ q) ⁻¹' E) := rfl
    rw [hset, ← Measure.map_apply (hL.measurable_apply _) (measurable_prodMk_left hE), hL.invariant]
  simp_rw [hsec]
  have hF : Measurable fun p : ℝ × C(ℝ, ℝ) => L (Prod.mk p ⁻¹' E) := measurable_measure_prodMk_left hE
  conv_lhs => rw [prod_eq_smul_map_flowRad hP]
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hF (measurable_flowRad κ)]

end Full

/-! ### The flow on fields -/

section Field

variable {d : ℕ} {α Q : ℝ} {W : Type*} [MeasurableSpace W] {Λ : Measure W} {Dw : Ioi (0 : ℝ) → W → W}

/-- The moved field at a general time: `(R[S] + g)(e^{-τ} ·) - Qτ = R[θ_τ S] + g(e^{-τ} ·) + X_τ`. -/
theorem coneMove_flow (hd : 1 ≤ d) {S : C(ℝ, ℝ)} (hS : IsSublinear S) (τ : ℝ) (hQ : Q = κ + α) (g : DistRd d) :
    coneMove Q 0 (Real.exp (-τ)) 0 (radialDist α S + g) =
      addConst (radialDist α (pathShift τ S) + affineComp (Real.exp (-τ)) 0 g) (S τ - κ * τ) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set r := Real.exp (-τ) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hlog : Real.log r = -τ := by rw [hr, Real.log_exp]
  set c := Q * Real.log r + 0 with hc
  have hkey : addConst (affineComp r 0 (radialDist α S : DistRd d)) (c - (S τ - κ * τ)) = radialDist α (pathShift τ S) := by
    refine addConst_affineComp_ofFun (locallyIntegrable_radialFun hd α hS)
      (locallyIntegrable_radialFun hd α (hS.pathShift τ)) hr0 ?_
    filter_upwards [Measure.ae_ne (volume : Measure (Rd d)) 0] with y hy
    have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
    have hnorm : ‖r • y‖ = r * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
    have hlogm : Real.log (r * ‖y‖) = -τ + Real.log ‖y‖ := by
      rw [Real.log_mul hr0.ne' hy0.ne', hlog]
    have hrec : pathShift τ S (-Real.log ‖y‖) = S (τ + -Real.log ‖y‖) - S τ := rfl
    simp only [radialValue, hnorm, hlogm, hrec]
    rw [show -(-τ + Real.log ‖y‖) = τ + -Real.log ‖y‖ by ring, hc, hlog, hQ]
    ring
  ext φ
  have e1 : (radialDist α (pathShift τ S) + affineComp r 0 g : DistRd d) φ =
      (radialDist α (pathShift τ S) : DistRd d) φ + affineComp r 0 g φ := rfl
  have e2 : (radialDist α S + g : DistRd d) (testAffinePull r 0 φ) =
      (radialDist α S : DistRd d) (testAffinePull r 0 φ) + g (testAffinePull r 0 φ) := rfl
  simp only [coneMove]
  rw [addConst_apply, addConst_apply, e1, ← hkey, addConst_apply, affineComp_apply, affineComp_apply, affineComp_apply, e2]
  ring

/-- The dilation flow on `(field, factor)`: `a_τ(f, w) = (f(e^{-τ} ·) - Qτ, D_{e^{-τ}} w)`. -/
noncomputable def flowW (Q : ℝ) (Dw : Ioi (0 : ℝ) → W → W) (τ : ℝ) (x : DistRd d × W) : DistRd d × W :=
  (coneMove Q 0 (Real.exp (-τ)) 0 x.1, Dw ⟨Real.exp (-τ), Real.exp_pos _⟩ x.2)

/-- The field and the factor of the rooted data `((y, S), (g, w))`. -/
noncomputable def rootedOf (α : ℝ) (p : (ℝ × C(ℝ, ℝ)) × (DistRd d × W)) : DistRd d × W :=
  (addConst (coneMap α (p.1.2, p.2.1)) p.1.1, p.2.2)

theorem measurable_rootedOf (α : ℝ) : Measurable (rootedOf (d := d) (W := W) α) := by
  refine Measurable.prodMk ?_ (measurable_snd.comp measurable_snd)
  exact Measurable.addConst ((measurable_coneMap α).comp ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)))
    (measurable_fst.comp measurable_fst)

/-- `𝕄`, the rooted measure: `Leb(dy) ⊗ Law(S) ⊗ Law(g) ⊗ Λ`, with fields `R[S] + g + y`. -/
noncomputable def rootedMeasure (d : ℕ) (α : ℝ) (Λ : Measure W) : Measure (DistRd d × W) :=
  (((volume : Measure ℝ).prod (lgfRadialLaw d)).prod ((sphericalLaw d).prod Λ)).map (rootedOf α)

/-- The cone with its factor. -/
noncomputable def coneW (d : ℕ) (α κ : ℝ) (Λ : Measure W) : Measure (DistRd d × W) := (coneFieldLaw d α κ).prod Λ

theorem rootedOf_flowFull (hd : 1 ≤ d) (hQ : Q = κ + α) {S : C(ℝ, ℝ)} (hS : IsSublinear S) (τ : ℝ) (g : DistRd d) (w : W) :
    rootedOf α (flowFull κ (jointDil Dw) ((τ, S), (g, w))) = flowW Q Dw τ (coneMap α (S, g), w) := by
  simp only [rootedOf, flowFull, flowRad, jointDil, sphDil, flowW, coneMap]
  rw [coneMove_flow hd hS τ hQ g]

/-- **(★)**: `𝕄` is the suspension of the cone by the dilation flow, with factor `κ`. -/
theorem rootedMeasure_eq_suspension (hd : 3 ≤ d) (hκ : 0 < κ) (hQ : Q = κ + α) (hΛ : DilationLaw Λ Dw) :
    rootedMeasure d α Λ = suspension (ENNReal.ofReal κ) (coneW d α κ Λ) (flowW Q Dw) := by
  have hd1 : 1 ≤ d := by omega
  have hA := radialInput_lgfRadialLaw (d := d) hd
  have hP := hA.recordLaw hκ
  have hL := dilationLaw_jointDil hd hΛ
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
      rw [coneW, ← coneRadialLaw_eq_palmLaw, map_fieldOf_prod hd hκ hΛ]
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

end Rerooting
end GMCTilings
