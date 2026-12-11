import GMCTilings.GMC.G0Bound
import GMCTilings.Field.Split
import GMCTilings.Cone.ConeLaw
import GMCTilings.Field.ConeInput

/-!
# The Palm transfer from `G₀` to the cone (T2C Lemma T2C.7(b))

`ae_mem_of_invariant`: if `E` is measurable, invariant under `f ↦ f(s ·) + c` for `s ∈ [e^{-1}, 1)`, and `G₀ = H - α log|·| ∈ E` almost surely, then the cone is in `E` almost surely.

The proof is T1's proof of Lemma 1.F at the level of events: it needs only the Palm formula for the radial law (2.2), the independence and the dilation invariance of the spherical part (T1 Lemma 1.D).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal

namespace GMCTilings

open HigherDimLQGMetric Cone
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- `R_α[S] = R_0[S] - α log|·|`. -/
theorem radialDist_eq_add (hd : 1 ≤ d) (α : ℝ) {S : C(ℝ, ℝ)} (hS : IsSublinear S) :
    (radialDist α S : DistRd d) = radialDist 0 S + distOfFun (logIns α 0) := by
  ext φ
  have hl : LocallyIntegrable (logIns α (0 : Rd d)) := locallyIntegrable_logIns hd α 0
  have hF := locallyIntegrable_radialFun (d := d) hd α hS
  have hF0 := locallyIntegrable_radialFun (d := d) hd 0 hS
  rw [add_apply, distOfFun_apply hl]
  unfold radialDist
  rw [Distribution.ofFun_apply (locallyIntegrableOn_top_iff.2 hF), Distribution.ofFun_apply (locallyIntegrableOn_top_iff.2 hF0)]
  have i1 : Integrable fun x => φ x • radialValue 0 S ‖x‖ :=
    hF0.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport
  have i2 : Integrable fun x => φ x * logIns α 0 x :=
    hl.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport
  rw [← integral_add i1 i2]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [radialValue, logIns, smul_eq_mul, sub_zero]
  ring

/-- The dilation of `R[S] + g`: T1's `G₀(e^{-t} ·) + c_t = R[θ_t S] + g(e^{-t} ·)`. -/
theorem dilate_coneMap (hd : 1 ≤ d) (α : ℝ) {S : C(ℝ, ℝ)} (hS : IsSublinear S) (t : ℝ) (g : DistRd d) :
    HigherDimLQGMetric.addConst (affineComp (Real.exp (-t)) 0 (coneMap α (S, g))) (-(α * t) - S t) =
      coneMap α (pathShift t S, affineComp (Real.exp (-t)) 0 g) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set r := Real.exp (-t) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hkey : HigherDimLQGMetric.addConst (affineComp r 0 (radialDist α S : DistRd d)) (-(α * t) - S t) =
      radialDist α (pathShift t S) := by
    refine addConst_affineComp_ofFun (locallyIntegrable_radialFun hd α hS)
      (locallyIntegrable_radialFun hd α (hS.pathShift t)) hr0 ?_
    filter_upwards [ae_ne_point hd (0 : Rd d)] with y hy
    have hy0 : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
    rw [norm_smul, Real.norm_of_nonneg hr0.le]
    unfold radialValue
    rw [Real.log_mul hr0.ne' hy0, hr, Real.log_exp]
    simp only [pathShift, ContinuousMap.coe_mk]
    have e : -(-t + Real.log ‖y‖) = t + -Real.log ‖y‖ := by ring
    rw [e]
    ring
  simp only [coneMap]
  rw [← hkey]
  ext φ
  simp only [HigherDimLQGMetric.addConst_apply, affineComp_apply, add_apply]
  ring

/-- **The Palm transfer** (T2C Lemma T2C.7(b)). -/
theorem ae_mem_of_invariant (hd : 3 ≤ d) {α κ : ℝ} (hκ : 0 < κ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {h : Ω → DistRd d} (H : IsAlphaQuantumCone d α κ h P) {E : Set (DistRd d)} (hE : MeasurableSet E)
    (hinv : ∀ f ∈ E, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ c : ℝ, HigherDimLQGMetric.addConst (affineComp (Real.exp (-t)) 0 f) c ∈ E)
    (hG : ∀ᵐ f ∂normLGFLaw d, f + distOfFun (logIns α 0) ∈ E) : ∀ᵐ ω ∂P, h ω ∈ E := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hA := radialInput_lgfRadialLaw (d := d) hd
  have := isProbabilityMeasure_normLGFLaw (d := d) hd2
  have hσ := isProbabilityMeasure_sphericalLaw (d := d) hd2
  have hlam := hA.prob
  have hPrec := hA.isProbabilityMeasure_coneRadialLaw hκ
  set σ := sphericalLaw d with hσdef
  set E' : Set (C(ℝ, ℝ) × DistRd d) := coneMap α ⁻¹' E with hE'
  have hE'm : MeasurableSet E' := measurable_coneMap α hE
  -- step A: the pair of the field
  have hA1 : ∀ᵐ p ∂((lgfRadialLaw d).prod σ), p ∈ E' := by
    rw [← map_radialPath_sphericalPart_eq_prod hd]
    have hpair : AEMeasurable (fun f : DistRd d => (radialPath f, sphericalPart f)) (normLGFLaw d) :=
      AEMeasurable.prodMk (Cone.aemeasurable_radialPath hd2) measurable_sphericalPart.aemeasurable
    rw [ae_map_iff (p := fun p => p ∈ E') hpair hE'm]
    filter_upwards [hG, ae_isRegularField_normLGFLaw hd2, ae_sublinear_radialPath hd2 hA.sublinear] with f h1 h2 h3
    have e1 : conePath 0 f = radialPath f := by
      ext t
      simp [conePath]
    have e2 := eq_radialDist_add_sphericalPart (α := 0) hd1 h2.continuous
    rw [e1] at e2
    show coneMap α (radialPath f, sphericalPart f) ∈ E
    have e3 : coneMap α (radialPath f, sphericalPart f) = f + distOfFun (logIns α 0) := by
      simp only [coneMap]
      rw [radialDist_eq_add hd1 α h3]
      have e4 : (radialDist 0 (radialPath f) : DistRd d) + distOfFun (logIns α 0) + sphericalPart f =
          (radialDist 0 (radialPath f) + sphericalPart f) + distOfFun (logIns α 0) := by abel
      rw [e4, ← e2]
    rw [e3]
    exact h1
  -- step B: at the record points
  have hB : ∀ᵐ S ∂lgfRadialLaw d, ∀ t ∈ Ioc (0 : ℝ) 1, σ {g | (pathShift t S, g) ∉ E'} = 0 := by
    have h1 := Measure.ae_ae_of_ae_prod hA1
    filter_upwards [h1, hA.sublinear] with S hS1 hS2 t ht
    have hdil : σ.map (affineComp (Real.exp (-t)) 0) = σ := map_affineComp_sphericalLaw_field hd (Real.exp_pos _)
    have hdm : Measurable (affineComp (d := d) (Real.exp (-t)) 0) := measurable_affineComp _ _
    have hsec : MeasurableSet {g : DistRd d | (pathShift t S, g) ∈ E'} := measurable_prodMk_left hE'm
    have h2 : ∀ᵐ g ∂σ, (pathShift t S, g) ∈ E' := by
      rw [← hdil, ae_map_iff hdm.aemeasurable hsec]
      filter_upwards [hS1] with g hg
      show coneMap α (pathShift t S, affineComp (Real.exp (-t)) 0 g) ∈ E
      rw [← dilate_coneMap hd1 α hS2 t g]
      exact hinv _ hg t ht _
    exact h2
  -- step C: the Palm formula
  have hC : ((coneRadialLaw d κ).prod σ) E'ᶜ = 0 := by
    rw [Measure.prod_apply hE'm.compl]
    have hF : Measurable fun S : C(ℝ, ℝ) => σ (Prod.mk S ⁻¹' E'ᶜ) := measurable_measure_prodMk_left hE'm.compl
    rw [coneRadialLaw_eq_palmLaw, lintegral_palmLaw hκ hA.sublinear hF]
    have h0 : ∫⁻ S, ∫⁻ t in Ioc 0 1, σ (Prod.mk (pathShift t S) ⁻¹' E'ᶜ) ∂recordMeasure κ S ∂(lgfRadialLaw d) = 0 := by
      have hz : ∀ᵐ S ∂lgfRadialLaw d, ∫⁻ t in Ioc 0 1, σ (Prod.mk (pathShift t S) ⁻¹' E'ᶜ) ∂recordMeasure κ S = 0 := by
        filter_upwards [hB] with S hS
        calc ∫⁻ t in Ioc 0 1, σ (Prod.mk (pathShift t S) ⁻¹' E'ᶜ) ∂recordMeasure κ S
            = ∫⁻ _t in Ioc 0 1, 0 ∂recordMeasure κ S := setLIntegral_congr_fun measurableSet_Ioc fun t ht => hS t ht
          _ = 0 := by simp
      rw [lintegral_congr_ae hz]
      simp
    rw [h0, mul_zero]
  -- step D
  have hmap := IsAlphaQuantumCone.map_eq_image hd1 H
  have hae : ∀ᵐ f ∂(P.map h), f ∈ E := by
    rw [hmap, ae_map_iff (p := fun f => f ∈ E) (measurable_coneMap α).aemeasurable hE]
    exact measure_eq_zero_iff_ae_notMem.1 hC |>.mono fun p hp => by simpa [hE'] using hp
  exact (ae_map_iff (p := fun f => f ∈ E) H.measurable.aemeasurable hE).1 hae

end GMCTilings
