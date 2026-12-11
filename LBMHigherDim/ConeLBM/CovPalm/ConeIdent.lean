import LBMHigherDim.ConeLBM.CovPalm.Susp
import LBMHigherDim.ConeLBM.Coupling.Kato
import LBMHigherDim.ConeGMC.Exists
import LBMHigherDim.GMC.Ident.Bridge
import LBMHigherDim.GMC.Path.All

/-!
# Lemma L6.5 (b) for the cone: `covGMC` is a version of the cone's GMC (`SuspIdentInput`)

On LBM-CLBM3's coupled space `(h, S⋆) ∼ normLGFLaw ⊗ P⋆` (`cplLaw`), the cone field `h⋆ = 𝖵^α[S⋆] + h_sph` (`cplField`) is
EXACTLY `h + φ` as a distribution, `φ = cplPhi α (h, S⋆)` (locally integrable, continuous off `0`), by GMCTilings'
decomposition `h = 𝖵^0[S] + h_sph` (`cplField_eq_add`). So Lemma L6.5 (b) for `covGMC` (`covGMC_add_of_isVagueLimitSeq`)
gives `covGMC(h⋆) = e^{αφ} µ_h = µ⋆` (`cplGMC`) a.s. (`ae_covGMC_cplField`), and the Definition L0.5 convergence of `µ⋆`
(`isGMCOf_cplGMC`) transfers to the law of the cone (`suspIdentInput`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings GMCTilings.Cone
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- **Lemma L6.6 (b), as distributions**: on a good coupled pair, `h⋆ = h + φ` exactly. -/
theorem cplField_eq_add (hd : 1 ≤ d) (α : ℝ) {ω : DistRd d × C(ℝ, ℝ)} (hω : CplGood ω) :
    cplField α ω = ω.1 + distOfFun (cplPhi α ω) := by
  have h1 := eq_radialDist_add_sphericalPart (α := 0) hd hω.radial
  rw [conePath_zero_eq, ← radPathM_eq hω.radial] at h1
  have hl1 := locallyIntegrable_radialFun hd α hω.subStar
  have hl2 := locallyIntegrable_radialFun hd 0 hω.sub
  ext φ
  have e1 : ω.1 φ = (radialDist 0 (radPathM ω.1) + sphericalPart ω.1 : DistRd d) φ := by
    conv_lhs => rw [h1]
  have e2 : (radialDist 0 (radPathM ω.1) + sphericalPart ω.1 : DistRd d) φ =
      radialDist 0 (radPathM ω.1) φ + sphericalPart ω.1 φ := rfl
  have e3 : cplField α ω φ = radialDist α ω.2 φ + sphericalPart ω.1 φ := rfl
  have e4 : (ω.1 + distOfFun (cplPhi α ω) : DistRd d) φ = ω.1 φ + distOfFun (cplPhi α ω) φ := rfl
  have hi1 : Integrable (fun y => φ y * radialValue α ω.2 ‖y‖) volume :=
    (hl1.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport).congr
      (ae_of_all _ fun y => by simp [smul_eq_mul])
  have hi2 : Integrable (fun y => φ y * radialValue 0 (radPathM ω.1) ‖y‖) volume :=
    (hl2.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport).congr
      (ae_of_all _ fun y => by simp [smul_eq_mul])
  have e5 : distOfFun (cplPhi α ω) φ = radialDist α ω.2 φ - radialDist 0 (radPathM ω.1) φ := by
    have hl : LocallyIntegrable (cplPhi α ω) volume := hl1.sub hl2
    rw [distOfFun_apply hl, show radialDist α ω.2 = distOfFun (fun x : Rd d => radialValue α ω.2 ‖x‖) from rfl,
      show radialDist 0 (radPathM ω.1) = distOfFun (fun x : Rd d => radialValue 0 (radPathM ω.1) ‖x‖) from rfl,
      distOfFun_apply hl1, distOfFun_apply hl2, ← integral_sub hi1 hi2]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [cplPhi]
    ring
  rw [e3, e4, e5]
  rw [e2] at e1
  linarith

/-- **Lemma L6.5 (b) for the cone** (in the coupling): a.s. `covGMC(h⋆) = µ⋆ = e^{αφ} 1_{·≠0} µ_h`. -/
theorem ae_covGMC_cplField {γ : ℝ} (hγ : Subcritical d γ) {δ : ℕ → ℝ} (hδ : ∀ k, 0 < δ k)
    (hδ0 : Tendsto δ atTop (𝓝 0))
    (hconv : ∀ᵐ H ∂normLGFLaw d, IsVagueLimitSeq (gmcSeq (GMCTilings.alpha d γ) δ H) (canonGMC (GMCTilings.alpha d γ) H)) :
    ∀ᵐ ω ∂(cplLaw d (GMCTilings.coupling d γ - GMCTilings.alpha d γ)),
      covGMC (GMCTilings.alpha d γ) δ (cplField (GMCTilings.alpha d γ) ω) =
        cplGMC (GMCTilings.alpha d γ) (GMCTilings.alpha d γ) ω := by
  have hd := hγ.two_le
  have hd1 : 1 ≤ d := by omega
  have hκ := coupling_sub_alpha_pos hγ
  have hβ : GMCTilings.alpha d γ < GMCTilings.coupling d γ := by linarith
  have := isProbabilityMeasure_normLGFLaw hd
  have := (radialInput_lgfRadialLaw' hd).isProbabilityMeasure_coneRadialLaw hκ
  have hα0 : 0 ≤ GMCTilings.alpha d γ := hγ.alpha_pos.le
  have hαlt : GMCTilings.alpha d γ < Real.sqrt (2 * d) := (Real.lt_sqrt hα0).2 hγ.alpha_sq_lt_two_mul
  have hna := canonNoAtomsInput_of_lt_sqrt.{0} hd hα0 hαlt (normLGFLaw_spec d hd).2.1
  have hc1 : ∀ᵐ ω ∂(cplLaw d (GMCTilings.coupling d γ - GMCTilings.alpha d γ)),
      IsVagueLimitSeq (gmcSeq (GMCTilings.alpha d γ) δ ω.1) (canonGMC (GMCTilings.alpha d γ) ω.1) :=
    Measure.quasiMeasurePreserving_fst.ae hconv
  have hc2 : ∀ᵐ ω ∂(cplLaw d (GMCTilings.coupling d γ - GMCTilings.alpha d γ)),
      ∀ x, canonGMC (GMCTilings.alpha d γ) ω.1 {x} = 0 :=
    Measure.quasiMeasurePreserving_fst.ae hna
  filter_upwards [ae_cplGood hd hκ, hc1, hc2, ae_isKatoPB_cplGMC hγ hβ hκ] with ω hω hc hat hK
  have hW : ((canonGMC (GMCTilings.alpha d γ) ω.1).withDensity fun x =>
      ENNReal.ofReal (Real.exp (GMCTilings.alpha d γ * cplPhi (GMCTilings.alpha d γ) ω x))) =
      cplGMC (GMCTilings.alpha d γ) (GMCTilings.alpha d γ) ω := by
    refine withDensity_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (hat 0)] with x hx
    rw [cplDens, indicator_of_mem hx]
  have : IsLocallyFiniteMeasure ((canonGMC (GMCTilings.alpha d γ) ω.1).withDensity fun x =>
      ENNReal.ofReal (Real.exp (GMCTilings.alpha d γ * cplPhi (GMCTilings.alpha d γ) ω x))) := hW ▸ hK.1
  have hφm : Measurable (cplPhi (GMCTilings.alpha d γ) ω) :=
    Measurable.comp (g := fun p : (DistRd d × C(ℝ, ℝ)) × Rd d => cplPhi (GMCTilings.alpha d γ) p.1 p.2)
      (f := fun x : Rd d => ((ω, x) : (DistRd d × C(ℝ, ℝ)) × Rd d)) (measurable_cplPhi _)
      (measurable_const.prodMk measurable_id)
  have hφl : LocallyIntegrable (cplPhi (GMCTilings.alpha d γ) ω) volume :=
    (locallyIntegrable_radialFun hd1 _ hω.subStar).sub (locallyIntegrable_radialFun hd1 0 hω.sub)
  rw [cplField_eq_add hd1 _ hω, ← hW]
  exact covGMC_add_of_isVagueLimitSeq hd1 hδ hδ0 hc hat hφm hφl (continuousOn_cplPhi _ ω)

/-- **`SuspIdentInput d`** (Lemma L6.5 (b) for the cone): `covGMC α δ` is a version of the `α`-GMC of the canonical cone. -/
theorem suspIdentInput : SuspIdentInput d := by
  intro γ hγ δ hδ hδ0 hconv
  have hd := hγ.two_le
  have hκ := coupling_sub_alpha_pos hγ
  have := isProbabilityMeasure_cplLaw hd hκ
  have hin : CanonIsGMCOfInput.{0} d (GMCTilings.alpha d γ) :=
    canonIsGMCOfInput_of_sq_lt_two_mul hd hγ.alpha_pos hγ.alpha_sq_lt_two_mul
  have hG := isGMCOf_cplGMC (β := GMCTilings.alpha d γ) hd hκ hin
  rw [← map_cplField hd hκ]
  intro ψ hψ hψc hψU
  have hEq : (fun ω => ∫ x, ψ x ∂(cplGMC (GMCTilings.alpha d γ) (GMCTilings.alpha d γ) ω)) =ᵐ[cplLaw d _]
      fun ω => ∫ x, ψ x ∂(covGMC (GMCTilings.alpha d γ) δ (cplField (GMCTilings.alpha d γ) ω)) :=
    (ae_covGMC_cplField hγ hδ hδ0 hconv).mono fun ω h => by simp only [h]
  have h2 := (hG ψ hψ hψc hψU).congr_right hEq
  refine tendstoInMeasure_of_map (measurable_cplField _).aemeasurable (fun ε => ?_)
    (measurable_integral_of_measurable (isCovGMC_covGMC hδ).measurable (fun g => isLocallyFiniteMeasure_covLim _) hψ hψc) h2
  have h : Measurable fun p : DistRd d × Rd d => ψ p.2 * gmcApproxDens (GMCTilings.alpha d γ) ε p.1 p.2 :=
    (hψ.measurable.comp measurable_snd).mul (measurable_gmcApproxDens _ ε)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Rd d)))).measurable

end LBMHigherDim
