import LBMHigherDim.ConeLBM.CovPalm.ConeIdent
import LBMHigherDim.Field.GMCScaling
import LBMHigherDim.Field.SphLaw
import LBMHigherDim.LBM.Coordinate
import LBMHigherDim.LBM.CoordBase
import LBMHigherDim.PCAF.Rate

/-!
# Proposition L6.11, the LBM part: `Π ∘ a_τ = a_τ ∘ Π` on the cone (`SuspFlowInput`)

For each `τ` (`r = e^{−τ}`), in LBM-CLBM3's coupling `h⋆ = h + φ` (`cplField_eq_add`):

* the dilated field is `a_τ h⋆ = h^{(r)} + φ(r·) + (h_r(0) + Q log r)` with `h^{(r)} = h(r·) − h_r(0)` a normalized LGF
  (`coneMove_add_distOfFun`; `affineComp_distOfFun`);
* so, a.s., `𝔐(a_τ h⋆) = r^{2−d} 𝔐(h⋆)(r·) = scaleMeasure 0 r (𝔐 h⋆)` (`ae_covGMC_coneMove_cplField`: Lemma L6.5 (b) for
  `h^{(r)}`, Proposition 3.10 (a) of L1 `ae_canonGMC_simNorm_eq`, and `αQ = 2 + α²/2`);
* both branches of `w` carry GMCTilings' `BranchData` for `𝔐(h⋆)` at scale `r` (`ae_branchData`: `Λ*` and the geometric
  dyadic limit `ae_tendsto_clockApprox_geometric`), so GMCTilings' `good_and_scale`, `invR_scale` give
  `Π(a_τ(h⋆, w)) = a_τ Π(h⋆, w)` (`flow_pair_of_scale`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings GMCTilings.Rerooting BouRabeeGwynne ParameterizedWalk
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ### Distributions under the dilation -/

theorem locallyIntegrable_comp_smul {f : Rd d → ℝ} (hf : LocallyIntegrable f volume) {r : ℝ} (hr : r ≠ 0) :
    LocallyIntegrable (fun x => f (r • x)) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  have hK' : IsCompact ((fun x : Rd d => r • x) '' K) := hK.image (continuous_const_smul r)
  have h1 : Integrable (((fun x : Rd d => r • x) '' K).indicator f) volume :=
    (hf.integrableOn_isCompact hK').integrable_indicator hK'.measurableSet
  have h2 := h1.comp_smul hr
  refine (h2.integrableOn (s := K)).congr_fun (fun x hx => ?_) hK.measurableSet
  simp only
  rw [indicator_of_mem (mem_image_of_mem _ hx)]

theorem affineComp_distOfFun {f : Rd d → ℝ} (hf : LocallyIntegrable f volume) {r : ℝ} (hr : 0 < r) :
    affineComp r 0 (distOfFun f) = distOfFun (fun x => f (r • x)) := by
  ext φ
  rw [affineComp_apply, distOfFun_apply hf, distOfFun_apply (locallyIntegrable_comp_smul hf hr.ne')]
  have e : ∀ y : Rd d, testAffinePull r 0 φ y * f y = (fun x => φ x * f (r • x)) (r⁻¹ • y) := by
    intro y
    rw [testAffinePull_apply hr.ne', sub_zero]
    simp only [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  rw [integral_congr_ae (ae_of_all _ e),
    Measure.integral_comp_smul volume (fun x => φ x * f (r • x)) r⁻¹, finrank_euclideanSpace_fin, smul_eq_mul,
    ← mul_assoc]
  have hr' : (r ^ d)⁻¹ * |((r⁻¹) ^ d)⁻¹| = 1 := by
    rw [inv_pow, inv_inv, abs_of_pos (pow_pos hr d), inv_mul_cancel₀ (pow_pos hr d).ne']
  rw [hr', one_mul]

theorem addConst_add (A B : DistRd d) (c : ℝ) : addConst (A + B) c = addConst A c + B := by
  ext φ
  rw [addConst_apply]
  show A φ + B φ + c * ∫ x, φ x = addConst A c φ + B φ
  rw [addConst_apply]
  abel

/-- **The dilated field** `a_τ(h + φ) = h^{(r)} + φ(r·) + (h_r(0) + Q log r)`. -/
theorem coneMove_add_distOfFun (Q : ℝ) {r : ℝ} (hr : 0 < r) (h : DistRd d) {φ : Rd d → ℝ}
    (hφ : LocallyIntegrable φ volume) :
    coneMove Q 0 r 0 (h + distOfFun φ) =
      addConst (simNorm r (LinearIsometryEquiv.refl ℝ (Rd d)) 0 h + distOfFun (fun x => φ (r • x)))
        (sphereAvg h r 0 + Q * Real.log r) := by
  rw [coneMove, affineComp_add, affineComp_distOfFun hφ hr, ← simComp_one_refl,
    simComp_eq_addConst_simNorm, addConst_add, addConst_add, addConst_addConst]
  congr 1
  ring_nf

/-! ### The GMC of the dilated cone -/

/-- The dilation `x ↦ r⁻¹ x` as a measurable equivalence. -/
def dilEquiv {r : ℝ} (hr : 0 < r) : Rd d ≃ᵐ Rd d :=
  (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne')).toMeasurableEquiv

theorem dilEquiv_apply {r : ℝ} (hr : 0 < r) (x : Rd d) : dilEquiv hr x = r⁻¹ • x := rfl

theorem simFactor_mul_exp {α Q r : ℝ} (hr : 0 < r) (hαQ : α * Q = 2 + α ^ 2 / 2) (m : ℝ) :
    Real.exp (α * (m + Q * Real.log r)) * simFactor d α r m = r ^ (2 - (d : ℝ)) := by
  unfold simFactor
  have h1 : Real.exp (α * (m + Q * Real.log r)) = Real.exp (α * m) * r ^ (α * Q) := by
    rw [mul_add, Real.exp_add, Real.rpow_def_of_pos hr]
    congr 2
    ring
  rw [h1, hαQ, Real.exp_neg]
  have h2 : r ^ (2 - (d : ℝ)) = r ^ (2 + α ^ 2 / 2) * (r ^ d)⁻¹ * (r ^ (α ^ 2 / 2))⁻¹ := by
    rw [Real.rpow_add hr, Real.rpow_sub hr, Real.rpow_natCast]
    have : r ^ (α ^ 2 / 2) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
    field_simp
  rw [h2]
  have : Real.exp (α * m) ≠ 0 := (Real.exp_pos _).ne'
  field_simp

/-- **The GMC of the dilated cone** (Proposition L6.11 (ii)): for each `r > 0`, a.s. in the coupling,
`𝔐(a_τ h⋆) = r^{2−d} 𝔐(h⋆)(r·)`. -/
theorem ae_covGMC_coneMove_cplField {γ : ℝ} (hγ : Subcritical d γ) {δ : ℕ → ℝ} (hδ : ∀ k, 0 < δ k)
    (hδ0 : Tendsto δ atTop (𝓝 0))
    (hconv : ∀ᵐ H ∂normLGFLaw d, IsVagueLimitSeq (gmcSeq (GMCTilings.alpha d γ) δ H) (canonGMC (GMCTilings.alpha d γ) H))
    {r : ℝ} (hr : 0 < r) :
    ∀ᵐ ω ∂(cplLaw d (GMCTilings.coupling d γ - GMCTilings.alpha d γ)),
      covGMC (GMCTilings.alpha d γ) δ (coneMove (GMCTilings.coupling d γ) 0 r 0 (cplField (GMCTilings.alpha d γ) ω)) =
        scaleMeasure 0 r (covGMC (GMCTilings.alpha d γ) δ (cplField (GMCTilings.alpha d γ) ω)) := by
  have hd := hγ.two_le
  have hd1 : 1 ≤ d := by omega
  have hκ := coupling_sub_alpha_pos hγ
  have hβ : GMCTilings.alpha d γ < GMCTilings.coupling d γ := by linarith
  have := isProbabilityMeasure_cplLaw hd hκ
  have := isProbabilityMeasure_normLGFLaw hd
  have := (radialInput_lgfRadialLaw' hd).isProbabilityMeasure_coneRadialLaw hκ
  have hα0 : 0 ≤ GMCTilings.alpha d γ := hγ.alpha_pos.le
  have hαlt : GMCTilings.alpha d γ < Real.sqrt (2 * d) := (Real.lt_sqrt hα0).2 hγ.alpha_sq_lt_two_mul
  have hna := canonNoAtomsInput_of_lt_sqrt.{0} hd hα0 hαlt (normLGFLaw_spec d hd).2.1
  have hin : CanonIsGMCOfInput.{0} d (GMCTilings.alpha d γ) :=
    canonIsGMCOfInput_of_sq_lt_two_mul hd hγ.alpha_pos hγ.alpha_sq_lt_two_mul
  set U := LinearIsometryEquiv.refl ℝ (Rd d) with hU
  have hhN := isNormalizedLGF_cplLaw hd hκ
  have hfst : (cplLaw d (GMCTilings.coupling d γ - GMCTilings.alpha d γ)).map (fun ω => ω.1) = normLGFLaw d := by
    rw [cplLaw, Measure.map_fst_prod, measure_univ, one_smul]
  have hlawN : (cplLaw d (GMCTilings.coupling d γ - GMCTilings.alpha d γ)).map
      (fun ω : DistRd d × C(ℝ, ℝ) => simNorm r U 0 ω.1) = normLGFLaw d := by
    rw [hhN.map_simNorm hd hr U 0, hfst]
  have hmN : Measurable fun ω : DistRd d × C(ℝ, ℝ) => simNorm r U 0 ω.1 :=
    (measurable_simNorm r U 0).comp measurable_fst
  have hconvN : ∀ᵐ ω ∂(cplLaw d (GMCTilings.coupling d γ - GMCTilings.alpha d γ)),
      IsVagueLimitSeq (gmcSeq (GMCTilings.alpha d γ) δ (simNorm r U 0 ω.1))
        (canonGMC (GMCTilings.alpha d γ) (simNorm r U 0 ω.1)) :=
    ae_of_ae_map (p := fun H => IsVagueLimitSeq (gmcSeq (GMCTilings.alpha d γ) δ H) (canonGMC (GMCTilings.alpha d γ) H))
      hmN.aemeasurable (hlawN ▸ hconv)
  have hnaN : ∀ᵐ ω ∂(cplLaw d (GMCTilings.coupling d γ - GMCTilings.alpha d γ)),
      ∀ x, canonGMC (GMCTilings.alpha d γ) (simNorm r U 0 ω.1) {x} = 0 :=
    ae_of_ae_map (p := fun H => ∀ x, canonGMC (GMCTilings.alpha d γ) H {x} = 0) hmN.aemeasurable (hlawN ▸ hna)
  have hna1 : ∀ᵐ ω ∂(cplLaw d (GMCTilings.coupling d γ - GMCTilings.alpha d γ)),
      ∀ x, canonGMC (GMCTilings.alpha d γ) ω.1 {x} = 0 := Measure.quasiMeasurePreserving_fst.ae hna
  have hsim := ae_canonGMC_simNorm_eq hin hd hhN hr U 0
  filter_upwards [ae_cplGood hd hκ, hconvN, hnaN, hna1, hsim, ae_covGMC_cplField hγ hδ hδ0 hconv,
    ae_isKatoPB_cplGMC hγ hβ hκ] with ω hω hcN hatN hat hS hcov hK
  have hφl : LocallyIntegrable (cplPhi (GMCTilings.alpha d γ) ω) volume :=
    (Cone.locallyIntegrable_radialFun hd1 _ hω.subStar).sub (Cone.locallyIntegrable_radialFun hd1 0 hω.sub)
  have hφm : Measurable (cplPhi (GMCTilings.alpha d γ) ω) :=
    Measurable.comp (g := fun p : (DistRd d × C(ℝ, ℝ)) × Rd d => cplPhi (GMCTilings.alpha d γ) p.1 p.2)
      (f := fun x : Rd d => ((ω, x) : (DistRd d × C(ℝ, ℝ)) × Rd d)) (measurable_cplPhi _)
      (measurable_const.prodMk measurable_id)
  have hF : ((canonGMC (GMCTilings.alpha d γ) ω.1).withDensity fun x =>
      ENNReal.ofReal (Real.exp (GMCTilings.alpha d γ * cplPhi (GMCTilings.alpha d γ) ω x))) =
      cplGMC (GMCTilings.alpha d γ) (GMCTilings.alpha d γ) ω := by
    refine withDensity_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (hat 0)] with x hx
    rw [cplDens, indicator_of_mem hx]
  have hξ : covGMC (GMCTilings.alpha d γ) δ (cplField (GMCTilings.alpha d γ) ω) =
      (canonGMC (GMCTilings.alpha d γ) ω.1).withDensity fun x =>
        ENNReal.ofReal (Real.exp (GMCTilings.alpha d γ * cplPhi (GMCTilings.alpha d γ) ω x)) := by
    rw [hcov, hF]
  have hsimInv : simInv r U 0 = ⇑(dilEquiv (d := d) hr) := by
    funext y
    simp only [simInv, dilEquiv_apply, sub_zero, hU]
    rfl
  have hFr : (fun x => ENNReal.ofReal (Real.exp (GMCTilings.alpha d γ * cplPhi (GMCTilings.alpha d γ) ω (r • x)))) ∘
      ⇑(dilEquiv (d := d) hr) = fun x =>
        ENNReal.ofReal (Real.exp (GMCTilings.alpha d γ * cplPhi (GMCTilings.alpha d γ) ω x)) := by
    funext x
    simp only [Function.comp_apply, dilEquiv_apply, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hEq : (canonGMC (GMCTilings.alpha d γ) (simNorm r U 0 ω.1)).withDensity
      (fun x => ENNReal.ofReal (Real.exp (GMCTilings.alpha d γ * cplPhi (GMCTilings.alpha d γ) ω (r • x)))) =
      ENNReal.ofReal (simFactor d (GMCTilings.alpha d γ) r (sphereAvg ω.1 r 0)) •
        ((canonGMC (GMCTilings.alpha d γ) ω.1).withDensity fun x =>
          ENNReal.ofReal (Real.exp (GMCTilings.alpha d γ * cplPhi (GMCTilings.alpha d γ) ω x))).map
            (dilEquiv (d := d) hr) := by
    rw [hS, hsimInv, withDensity_smul_measure, withDensity_map_equiv, hFr]
  have hlf0 : IsLocallyFiniteMeasure ((canonGMC (GMCTilings.alpha d γ) ω.1).withDensity fun x =>
      ENNReal.ofReal (Real.exp (GMCTilings.alpha d γ * cplPhi (GMCTilings.alpha d γ) ω x))) := by
    rw [hF]; exact hK.1
  have hlf1 : IsFiniteMeasureOnCompacts (((canonGMC (GMCTilings.alpha d γ) ω.1).withDensity fun x =>
      ENNReal.ofReal (Real.exp (GMCTilings.alpha d γ * cplPhi (GMCTilings.alpha d γ) ω x))).map
        (dilEquiv (d := d) hr)) :=
    Measure.IsFiniteMeasureOnCompacts.map _ (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne'))
  have hlf2 := isLocallyFiniteMeasure_smul_of_ne_top (c := ENNReal.ofReal (simFactor d (GMCTilings.alpha d γ) r
    (sphereAvg ω.1 r 0))) (ν := ((canonGMC (GMCTilings.alpha d γ) ω.1).withDensity fun x =>
      ENNReal.ofReal (Real.exp (GMCTilings.alpha d γ * cplPhi (GMCTilings.alpha d γ) ω x))).map
        (dilEquiv (d := d) hr)) ENNReal.ofReal_ne_top
  have : IsLocallyFiniteMeasure ((canonGMC (GMCTilings.alpha d γ) (simNorm r U 0 ω.1)).withDensity
      (fun x => ENNReal.ofReal (Real.exp (GMCTilings.alpha d γ * cplPhi (GMCTilings.alpha d γ) ω (r • x))))) := by
    rw [hEq]; exact hlf2
  have hφc : ContinuousOn (fun x : Rd d => cplPhi (GMCTilings.alpha d γ) ω (r • x)) {0}ᶜ :=
    (continuousOn_cplPhi _ ω).comp (continuous_const_smul r).continuousOn fun x hx => smul_ne_zero hr.ne' hx
  rw [cplField_eq_add hd1 _ hω, coneMove_add_distOfFun _ hr ω.1 hφl, covGMC_addConst hδ, ← cplField_eq_add hd1 _ hω, hξ,
    covGMC_add_of_isVagueLimitSeq (φ := fun x => cplPhi (GMCTilings.alpha d γ) ω (r • x)) hd1 hδ hδ0 hcN hatN
      (hφm.comp (measurable_const_smul r))
      (locallyIntegrable_comp_smul hφl hr.ne') hφc, hEq, smul_smul, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    simFactor_mul_exp hr hγ.alpha_mul_coupling', scaleMeasure]
  congr 2
  funext x
  rw [dilEquiv_apply, sub_zero]

/-! ### The flow on good pairs (deterministic) -/

/-- **`Π ∘ a_τ = a_τ ∘ Π` on a pair whose branches carry `BranchData` at scale `e^{−τ}`**, for an exactly covariant
functional with `𝔐(a_τ f) = scaleMeasure 0 e^{−τ} (𝔐 f)` (GMCTilings' `flow_pair_of_branches`, for `𝔐`). -/
theorem flow_pair_of_scale {𝔐 : DistRd d → Measure (Euc d)} (h𝔐 : IsCovGMC 𝔐) (Q τ : ℝ) {f : DistRd d}
    {w : PathR d} (hw : w 0 = 0)
    (hS : 𝔐 (coneMove Q 0 (Real.exp (-τ)) 0 f) = scaleMeasure 0 (Real.exp (-τ)) (𝔐 f))
    (hp : BranchData (𝔐 f) (Real.exp (-τ)) (posR w)) (hn : BranchData (𝔐 f) (Real.exp (-τ)) (negR w)) :
    (f, w) ∈ goodM 𝔐 ∧ piM 𝔐 (flowW Q scaleR τ (f, w)) = flowX Q τ (piM 𝔐 (f, w)) := by
  have := h𝔐.locFin f
  set r : Ioi (0 : ℝ) := ⟨Real.exp (-τ), Real.exp_pos _⟩ with hr
  have hr0 : (0 : ℝ) < r := r.2
  have hlfS : IsLocallyFiniteMeasure (scaleMeasure 0 (r : ℝ) (𝔐 f)) := hS ▸ h𝔐.locFin _
  obtain ⟨hg, hg', hclk⟩ := good_and_scale (ν := 𝔐 f) (w := w) (r := r) hp hn
  have e : 𝔐 (flowW Q scaleR τ (f, w)).1 = scaleMeasure 0 (r : ℝ) (𝔐 f) := hS
  have hg'' : IsGoodClock (𝔐 (flowW Q scaleR τ (f, w)).1) (flowW Q scaleR τ (f, w)).2 := by
    rw [e]
    exact hg'
  have := h𝔐.locFin (flowW Q scaleR τ (f, w)).1
  refine ⟨⟨hw, hg.goodQ⟩, ?_⟩
  rw [piM_eq_of_isGoodClock (x := flowW Q scaleR τ (f, w)) hg'', piM_eq_of_isGoodClock (x := (f, w)) hg]
  refine Prod.ext rfl ?_
  ext1 t
  show scaleR r w (invR (𝔐 (flowW Q scaleR τ (f, w)).1) (scaleR r w) t) = ((r : ℝ)⁻¹) • w (invR (𝔐 f) w t)
  rw [e, invR_scale hr0 hg hg' hclk t, scaleR_apply, mul_inv_cancel_left₀ (by positivity)]

/-! ### `BranchData` almost surely -/

/-- For a measure satisfying Hypothesis L2A.1, a.e. Wiener path carries GMCTilings' `BranchData` at every scale `r > 0`
(`Λ*` and the geometric dyadic limit, `ae_tendsto_clockApprox_geometric`). -/
theorem ae_branchData (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsTCMeasure ν) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ b ∂euclideanWienerLaw d, BranchData ν r b := by
  have := hν.1.1
  rw [← bm_zero_eq]
  filter_upwards [ae_mem_tcGoodSet hd hν.1 hν.2 0,
    PCAF.ae_tendsto_clockApprox_geometric hd (bmMarkovPlus d) (bmOccupation hd) (greenBallFacts hd) hν.1 hr 0]
    with b hb hlim
  refine ⟨hb.1, isFullClock_clock_of_mem hb, fun t => ?_⟩
  have h1 := hlim t
  rw [← PCAF.coe_clock_eq_pcafClock hb.1 t] at h1
  have h2 := (ENNReal.tendsto_toReal ENNReal.coe_ne_top).comp h1
  refine h2.congr fun k => ?_
  simp only [Function.comp_apply]
  rw [ENNReal.toReal_ofReal (clockApprox_nonneg ν (mul_pos hr (by positivity)) b t)]

/-! ### `SuspFlowInput` -/

/-- Hypothesis L2A.1 for the coupled cone's GMC, a.s. (LBM-CLBM3's Kato, increase and divergence facts, Lemma L6.8a). -/
theorem ae_isTCMeasure_cplGMC {γ : ℝ} (hγ : Subcritical d γ) :
    ∀ᵐ ω ∂(cplLaw d (GMCTilings.coupling d γ - GMCTilings.alpha d γ)),
      IsTCMeasure (cplGMC (GMCTilings.alpha d γ) (GMCTilings.alpha d γ) ω) := by
  have hd := hγ.two_le
  have hκ := coupling_sub_alpha_pos hγ
  have hβ : GMCTilings.alpha d γ < GMCTilings.coupling d γ := by linarith
  filter_upwards [ae_isKatoPB_cplGMC hγ hβ hκ, ae_increase_cplGMC hγ hβ hκ, ae_tendsto_pcafClock_cplGMC hγ hβ hκ]
    with ω h1 h2 h3
  exact isTCMeasure_of_mem_coneGoodSet hd ⟨h1, cplGMC_zero _ _ ω, h2, h3⟩

/-- **`SuspFlowInput d`** (Proposition L6.11, the LBM part): for each `τ`, `Cone_α ⊗ 𝐖`-a.e. pair is good and
`Π ∘ a_τ = a_τ ∘ Π`. -/
theorem suspFlowInput : SuspFlowInput d := by
  intro γ hγ δ hδ hδ0 hconv τ
  have hd := hγ.two_le
  have hκ := coupling_sub_alpha_pos hγ
  have := isProbabilityMeasure_cplLaw hd hκ
  have h𝔐 := isCovGMC_covGMC (d := d) (α := GMCTilings.alpha d γ) hδ
  have hPi := h𝔐.measurable_piM
  have hfW := measurable_flowW_scaleR (d := d) (GMCTilings.coupling d γ)
  have hfX := measurable_flowX_uncurry (d := d) (GMCTilings.coupling d γ)
  have hfW' : Measurable fun x : DistRd d × PathR d => flowW (GMCTilings.coupling d γ) scaleR τ x :=
    Measurable.comp (g := fun p : ℝ × (DistRd d × PathR d) => flowW (GMCTilings.coupling d γ) scaleR p.1 p.2)
      (f := fun x : DistRd d × PathR d => ((τ, x) : ℝ × (DistRd d × PathR d))) hfW
      (measurable_const.prodMk measurable_id)
  have hfX' : Measurable fun x : DistRd d × PathR d => flowX (GMCTilings.coupling d γ) τ x :=
    Measurable.comp (g := fun p : ℝ × (DistRd d × PathR d) => flowX (GMCTilings.coupling d γ) p.1 p.2)
      (f := fun x : DistRd d × PathR d => ((τ, x) : ℝ × (DistRd d × PathR d))) hfX
      (measurable_const.prodMk measurable_id)
  have hF1 : ∀ q : ℚ, Measurable fun x : DistRd d × PathR d =>
      (piM (covGMC (GMCTilings.alpha d γ) δ) (flowW (GMCTilings.coupling d γ) scaleR τ x)).2 q := fun q =>
    Measurable.comp (g := fun X : PathR d => X q)
      (f := fun x : DistRd d × PathR d =>
        (piM (covGMC (GMCTilings.alpha d γ) δ) (flowW (GMCTilings.coupling d γ) scaleR τ x)).2)
      (measurable_evalR (q : ℝ))
      (Measurable.comp (g := fun y : DistRd d × PathR d => (piM (covGMC (GMCTilings.alpha d γ) δ) y).2)
        (f := fun x : DistRd d × PathR d => flowW (GMCTilings.coupling d γ) scaleR τ x)
        (measurable_snd.comp hPi) hfW')
  have hF2 : ∀ q : ℚ, Measurable fun x : DistRd d × PathR d =>
      (flowX (GMCTilings.coupling d γ) τ (piM (covGMC (GMCTilings.alpha d γ) δ) x)).2 q := fun q =>
    Measurable.comp (g := fun X : PathR d => X q)
      (f := fun x : DistRd d × PathR d =>
        (flowX (GMCTilings.coupling d γ) τ (piM (covGMC (GMCTilings.alpha d γ) δ) x)).2)
      (measurable_evalR (q : ℝ))
      (Measurable.comp (g := fun y : DistRd d × PathR d => (flowX (GMCTilings.coupling d γ) τ y).2)
        (f := piM (covGMC (GMCTilings.alpha d γ) δ)) (measurable_snd.comp hfX') hPi)
  -- a measurable set on which the conclusion holds
  obtain ⟨S, hSdef⟩ : ∃ S : Set (DistRd d × PathR d), S = goodM (covGMC (GMCTilings.alpha d γ) δ) ∩ ⋂ q : ℚ,
    {x | (piM (covGMC (GMCTilings.alpha d γ) δ) (flowW (GMCTilings.coupling d γ) scaleR τ x)).2 q =
      (flowX (GMCTilings.coupling d γ) τ (piM (covGMC (GMCTilings.alpha d γ) δ) x)).2 q} := ⟨_, rfl⟩
  have hSm : MeasurableSet S := by
    rw [hSdef]
    exact h𝔐.measurableSet_goodM.inter (MeasurableSet.iInter fun q => measurableSet_eq_fun (hF1 q) (hF2 q))
  have hSP : ∀ x ∈ S, x ∈ goodM (covGMC (GMCTilings.alpha d γ) δ) ∧
      piM (covGMC (GMCTilings.alpha d γ) δ) (flowW (GMCTilings.coupling d γ) scaleR τ x) =
        flowX (GMCTilings.coupling d γ) τ (piM (covGMC (GMCTilings.alpha d γ) δ) x) := by
    intro x hx
    rw [hSdef] at hx
    obtain ⟨hx1, hx2⟩ := hx
    refine ⟨hx1, Prod.ext rfl ?_⟩
    have hq := mem_iInter.1 hx2
    have hfg := Continuous.ext_on Rat.denseRange_cast
      (piM (covGMC (GMCTilings.alpha d γ) δ) (flowW (GMCTilings.coupling d γ) scaleR τ x)).2.continuous
      (flowX (GMCTilings.coupling d γ) τ (piM (covGMC (GMCTilings.alpha d γ) δ) x)).2.continuous
      (by rintro _ ⟨q, rfl⟩; exact hq q)
    exact DFunLike.ext' hfg
  -- on the coupling
  have hmc : Measurable (Prod.map (cplField (d := d) (GMCTilings.alpha d γ)) (id : PathR d → PathR d)) :=
    (measurable_cplField _).prodMap measurable_id
  have hcpl : ∀ᵐ y ∂((cplLaw d (GMCTilings.coupling d γ - GMCTilings.alpha d γ)).prod (bmR d)),
      Prod.map (cplField (GMCTilings.alpha d γ)) id y ∈ S := by
    refine (Measure.ae_prod_mem_iff_ae_ae_mem (hmc hSm)).2 ?_
    filter_upwards [ae_covGMC_coneMove_cplField hγ hδ hδ0 hconv (Real.exp_pos (-τ)), ae_covGMC_cplField hγ hδ hδ0 hconv,
      ae_isTCMeasure_cplGMC hγ] with ω hS hcov hTC
    rw [← hcov] at hTC
    filter_upwards [ae_branches (ae_branchData hd hTC (Real.exp_pos (-τ))), ae_bmR_zero] with w hw hw0
    obtain ⟨h1, h2⟩ := flow_pair_of_scale h𝔐 (GMCTilings.coupling d γ) τ hw0 hS hw.1 hw.2
    rw [hSdef]
    refine ⟨h1, mem_iInter.2 fun q => ?_⟩
    show (piM (covGMC (GMCTilings.alpha d γ) δ)
        (flowW (GMCTilings.coupling d γ) scaleR τ (cplField (GMCTilings.alpha d γ) ω, w))).2 q =
      (flowX (GMCTilings.coupling d γ) τ (piM (covGMC (GMCTilings.alpha d γ) δ) (cplField (GMCTilings.alpha d γ) ω, w))).2 q
    rw [h2]
  -- transfer to the cone
  have hlaw : (coneLaw d (GMCTilings.alpha d γ) (GMCTilings.coupling d γ - GMCTilings.alpha d γ)).prod (bmR d) =
      ((cplLaw d (GMCTilings.coupling d γ - GMCTilings.alpha d γ)).prod (bmR d)).map
        (Prod.map (cplField (GMCTilings.alpha d γ)) id) := by
    rw [← map_cplField hd hκ, ← Measure.map_prod_map _ _ (measurable_cplField _) measurable_id, Measure.map_id]
  rw [hlaw]
  exact ((ae_map_iff hmc.aemeasurable hSm).2 hcpl).mono hSP

end LBMHigherDim
