import LBMHigherDim.ConeLBM.CovPalm.Final
import LBMHigherDim.ConeGMC.Cone
import LBMHigherDim.ConeLBM.Coupling.Field
import GMCTilings.Rerooting.Discharge

/-!
# The suspension clause from three cone-level statements (blueprint L6, Proposition L6.11)

`CovSuspInput d` (`Π_#𝕄 = κ ∫ (a_τ)_# 𝒞 dτ` for every cone and every version of its GMC) is reduced to three statements on the
canonical cone `Cone_α = coneLaw d α κ` (universe-free), for `𝔐 = covGMC α δ`:

* `SuspFieldInput d` — Lemma L6.10 with Proposition L6.11, the fields: `𝕄 = κ ∫ (a_τ)_# (Cone_α ⊗ 𝐖) dτ` for the dilation flow
  `(f, w) ↦ (f(e^{−τ}·) − Qτ, D_{e^{−τ}} w)` (GMCTilings' `rootedMeasure_eq_suspension`, proved there for `d ≥ 3`);
* `SuspFlowInput d` — Proposition L6.11, "good pairs and the LBM": for each `τ`, `Cone_α ⊗ 𝐖`-a.e. pair is good and
  `Π ∘ a_τ = a_τ ∘ Π`;
* `SuspIdentInput d` — Lemma L6.5 (b) for the cone: `𝔐` is a version of the `α`-GMC of the canonical cone on `ℝ^d ∖ {0}`.

**`covSuspInput_of`**: the three give `CovSuspInput d`. The law of `(h⋆, 𝒳)` does not depend on the cone or on the version of
its GMC (`coneLBMLaw_eq_map_piM`): every version is a.s. `𝔐(h⋆)` (version uniqueness, `ae_eq_of_isGMCOf`, with LBM-CONEGMC's
canonical version), and on a good pair `Π(f, w) = (f, w ∘ F⁻¹)` is the two-sided LBM (GMCTilings' `IsGoodClock.twoSided_eq`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings.Rerooting BouRabeeGwynne ParameterizedWalk
open HigherDimLFPP (Rd)

universe u

variable {d : ℕ}

/-- **Named input (Lemma L6.10, Proposition L6.11, the fields)**: `𝕄` is the suspension of `Cone_α ⊗ 𝐖` by the dilation flow
on (field, two-sided path) (GMCTilings' `rootedMeasure_eq_suspension`, stated there for `d ≥ 3`). -/
def SuspFieldInput (d : ℕ) : Prop :=
  ∀ {γ : ℝ}, Subcritical d γ →
    brownSusp d (GMCTilings.alpha d γ) =
      suspension (ENNReal.ofReal (GMCTilings.coupling d γ - GMCTilings.alpha d γ))
        ((coneLaw d (GMCTilings.alpha d γ) (GMCTilings.coupling d γ - GMCTilings.alpha d γ)).prod (bmR d))
        (flowW (GMCTilings.coupling d γ) scaleR)

/-- **Named input (Proposition L6.11, good pairs and the LBM)**: for each `τ`, for a.e. cone field and two-sided path, the
pair is good and `Π(a_τ(ξ, w)) = a_τ Π(ξ, w)`. -/
def SuspFlowInput (d : ℕ) : Prop :=
  ∀ {γ : ℝ}, Subcritical d γ → ∀ δ : ℕ → ℝ, (∀ k, 0 < δ k) → Tendsto δ atTop (𝓝 0) →
    (∀ᵐ H ∂normLGFLaw d, IsVagueLimitSeq (gmcSeq (GMCTilings.alpha d γ) δ H) (canonGMC (GMCTilings.alpha d γ) H)) →
    ∀ τ : ℝ, ∀ᵐ x ∂((coneLaw d (GMCTilings.alpha d γ) (GMCTilings.coupling d γ - GMCTilings.alpha d γ)).prod (bmR d)),
      x ∈ goodM (covGMC (GMCTilings.alpha d γ) δ) ∧
        piM (covGMC (GMCTilings.alpha d γ) δ) (flowW (GMCTilings.coupling d γ) scaleR τ x) =
          flowX (GMCTilings.coupling d γ) τ (piM (covGMC (GMCTilings.alpha d γ) δ) x)

/-- **Named input (Lemma L6.5 (b) for the cone)**: `covGMC α δ` is a version of the `α`-GMC of the canonical cone on
`ℝ^d ∖ {0}` (Definition L0.5). -/
def SuspIdentInput (d : ℕ) : Prop :=
  ∀ {γ : ℝ}, Subcritical d γ → ∀ δ : ℕ → ℝ, (∀ k, 0 < δ k) → Tendsto δ atTop (𝓝 0) →
    (∀ᵐ H ∂normLGFLaw d, IsVagueLimitSeq (gmcSeq (GMCTilings.alpha d γ) δ H) (canonGMC (GMCTilings.alpha d γ) H)) →
    IsGMCOf (coneLaw d (GMCTilings.alpha d γ) (GMCTilings.coupling d γ - GMCTilings.alpha d γ)) (GMCTilings.alpha d γ) id
      {0}ᶜ (covGMC (GMCTilings.alpha d γ) δ)

/-- The covariant functional has no atom at the origin (no atoms at all). -/
theorem covLim_singleton (μs : ℕ → Measure (Rd d)) (x : Rd d) : covLim μs {x} = 0 := by
  unfold covLim locFinPart
  split_ifs
  · rw [atomFree, Measure.restrict_apply (measurableSet_singleton x)]
    by_cases hx : locGlue μs {x} = 0
    · exact measure_mono_null inter_subset_left hx
    · have : {x} ∩ {y | locGlue μs {y} = 0} = ∅ := by
        ext y
        simp only [mem_inter_iff, mem_singleton_iff, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
        rintro rfl
        exact hx
      rw [this, measure_empty]
  · rfl

/-- **Every version of the GMC of a cone is a.s. `𝔐(h⋆)`** (version uniqueness, with LBM-CONEGMC's canonical version). -/
theorem ae_eq_covGMC_of_isGMCOf (h3 : SuspIdentInput d) {γ : ℝ} (hγ : Subcritical d γ) {δ : ℕ → ℝ}
    (hδ : ∀ k, 0 < δ k) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hconv : ∀ᵐ H ∂normLGFLaw d, IsVagueLimitSeq (gmcSeq (GMCTilings.alpha d γ) δ H) (canonGMC (GMCTilings.alpha d γ) H))
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {hs : Ω → DistRd d}
    (hcone : GMCTilings.IsAlphaQuantumCone d (GMCTilings.alpha d γ) (GMCTilings.coupling d γ - GMCTilings.alpha d γ) hs P)
    {M : Ω → Measure (Rd d)} (hGMC : IsGMCOf P (GMCTilings.alpha d γ) hs {0}ᶜ M) (h0 : ∀ ω, M ω {0} = 0) :
    ∀ᵐ ω ∂P, M ω = covGMC (GMCTilings.alpha d γ) δ (hs ω) := by
  have hd := hγ.two_le
  have hβ : GMCTilings.alpha d γ < GMCTilings.coupling d γ := by
    have := coupling_sub_alpha_pos hγ
    linarith
  obtain ⟨m, -, hm0, hmG, hmae⟩ := coneGMCInput hγ hβ
  have hlaw : P.map hs = coneLaw d (GMCTilings.alpha d γ) (GMCTilings.coupling d γ - GMCTilings.alpha d γ) :=
    map_eq_coneLaw (by omega) hcone
  have hsm : AEMeasurable hs P := hcone.measurable.aemeasurable
  have hm' := isGMCOf_comp_of_map_eq hsm hlaw hmG
  have hc' := isGMCOf_comp_of_map_eq hsm hlaw (h3 hγ δ hδ hδ0 hconv)
  have hsupp := ae_of_ae_map hsm (hlaw ▸ hmae)
  have e1 := ae_eq_of_isGMCOf hGMC hm' (ae_of_all _ h0) (ae_of_all _ fun ω => hm0 _) (hsupp.mono fun _ h => h.1)
    (hsupp.mono fun _ h => h.2)
  have e2 := ae_eq_of_isGMCOf hc' hm' (ae_of_all _ fun ω => covLim_singleton _ 0) (ae_of_all _ fun ω => hm0 _)
    (hsupp.mono fun _ h => h.1) (hsupp.mono fun _ h => h.2)
  filter_upwards [e1, e2] with ω h1 h2
  rw [h1, h2]

/-- On a good pair the two-sided LBM of the two branches is `w ∘ F⁻¹`. -/
theorem twoSidedLBM_splitR_eq {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {w : PathR d} (hg : IsGoodClock ν w) :
    twoSidedLBM ν (splitR w) = ⟨fun t => w (invR ν w t), w.continuous.comp hg.continuous_invR⟩ := by
  have hf : (fun t : ℝ => if 0 ≤ t then (GMCTilings.lbmPath ν (posR w)).path t.toNNReal
      else (GMCTilings.lbmPath ν (negR w)).path (-t).toNNReal) = fun t => w (invR ν w t) :=
    funext fun t => hg.twoSided_eq t
  have hc : Continuous (fun t : ℝ => if 0 ≤ t then (GMCTilings.lbmPath ν (posR w)).path t.toNNReal
      else (GMCTilings.lbmPath ν (negR w)).path (-t).toNNReal) := by
    rw [hf]
    exact w.continuous.comp hg.continuous_invR
  ext1 t
  simp only [twoSidedLBM, twoSidedPath, splitR, hc, ↓reduceDIte, ContinuousMap.coe_mk]
  exact congrFun hf t

/-- On a good pair, `Π(f, w) = (f, 𝒳)` with `𝒳` the two-sided LBM of `𝔐 f` driven by the two branches of `w`. -/
theorem IsCovGMC.piM_eq_twoSidedLBM {𝔐 : DistRd d → Measure (Euc d)} (h𝔐 : IsCovGMC 𝔐) {x : DistRd d × PathR d}
    (hx : x ∈ goodM 𝔐) : piM 𝔐 x = (x.1, twoSidedLBM (𝔐 x.1) (splitR x.2)) := by
  have := h𝔐.locFin x.1
  have hg := h𝔐.isGoodClock hx
  rw [piM_eq_of_isGoodClock hg, twoSidedLBM_splitR_eq hg]

/-- **The law of `(h⋆, 𝒳)` is `Π_#(Cone_α ⊗ 𝐖)`**, for every cone and every version of its GMC: the version is a.s.
`𝔐(h⋆)`, the pair `(h⋆, w)` is a.s. good, and the two branches of the glued two-sided path are the given Brownian motions. -/
theorem coneLBMLaw_eq_map_piM (h3 : SuspIdentInput d) {γ : ℝ} (hγ : Subcritical d γ) {δ : ℕ → ℝ}
    (hδ : ∀ k, 0 < δ k) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hconv : ∀ᵐ H ∂normLGFLaw d, IsVagueLimitSeq (gmcSeq (GMCTilings.alpha d γ) δ H) (canonGMC (GMCTilings.alpha d γ) H))
    (hgood : ∀ᵐ x ∂((coneLaw d (GMCTilings.alpha d γ) (GMCTilings.coupling d γ - GMCTilings.alpha d γ)).prod (bmR d)),
      x ∈ goodM (covGMC (GMCTilings.alpha d γ) δ))
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {hs : Ω → DistRd d}
    (hcone : GMCTilings.IsAlphaQuantumCone d (GMCTilings.alpha d γ) (GMCTilings.coupling d γ - GMCTilings.alpha d γ) hs P)
    {M : Ω → Measure (Rd d)} (hGMC : IsGMCOf P (GMCTilings.alpha d γ) hs {0}ᶜ M) (h0 : ∀ ω, M ω {0} = 0) :
    coneLBMLaw P hs M = ((coneLaw d (GMCTilings.alpha d γ) (GMCTilings.coupling d γ - GMCTilings.alpha d γ)).prod
      (bmR d)).map (piM (covGMC (GMCTilings.alpha d γ) δ)) := by
  have hd := hγ.two_le
  have h𝔐 := isCovGMC_covGMC (d := d) (α := GMCTilings.alpha d γ) hδ
  have hlaw := map_eq_coneLaw (by omega) hcone
  have hsm := hcone.measurable
  have hPi := h𝔐.measurable_piM
  have hS := h𝔐.measurableSet_goodM
  have hm1 : Measurable (Prod.map hs (id : PathR d → PathR d)) := hsm.prodMap measurable_id
  have hm2 : Measurable (Prod.map (id : Ω → Ω) (glueR (d := d))) := measurable_id.prodMap measurable_glueR
  have hC : (coneLaw d (GMCTilings.alpha d γ) (GMCTilings.coupling d γ - GMCTilings.alpha d γ)).prod (bmR d) =
      (P.prod (bmR d)).map (Prod.map hs id) := by
    rw [← hlaw, ← Measure.map_prod_map _ _ hsm measurable_id, Measure.map_id]
  have hG : (P.prod (bm2 d)).map (Prod.map id glueR) = P.prod (bmR d) := by
    rw [← Measure.map_prod_map _ _ measurable_id measurable_glueR, Measure.map_id, map_glueR_bm2]
  -- almost surely on `P ⊗ 𝐖 ⊗ 𝐖`
  have hg1 : ∀ᵐ p ∂(P.prod (bmR d)), (hs p.1, p.2) ∈ goodM (covGMC (GMCTilings.alpha d γ) δ) := by
    rw [hC] at hgood
    exact ae_of_ae_map hm1.aemeasurable hgood
  have hg2 : ∀ᵐ q ∂(P.prod (bm2 d)), (hs q.1, glueR q.2) ∈ goodM (covGMC (GMCTilings.alpha d γ) δ) := by
    rw [← hG] at hg1
    exact ae_of_ae_map hm2.aemeasurable hg1
  have hv : ∀ᵐ q ∂(P.prod (bm2 d)), M q.1 = covGMC (GMCTilings.alpha d γ) δ (hs q.1) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_eq_covGMC_of_isGMCOf h3 hγ hδ hδ0 hconv hcone hGMC h0)
  have hsg : ∀ᵐ q ∂(P.prod (bm2 d)), splitR (glueR q.2) = q.2 :=
    Measure.quasiMeasurePreserving_snd.ae ae_splitR_glueR
  have heq : (fun q : Ω × BrownianPath d × BrownianPath d => (hs q.1, twoSidedLBM (M q.1) q.2)) =ᵐ[P.prod (bm2 d)]
      (piM (covGMC (GMCTilings.alpha d γ) δ) ∘ Prod.map hs id) ∘ Prod.map id glueR := by
    filter_upwards [hg2, hv, hsg] with q h1 h2 h3'
    show (hs q.1, twoSidedLBM (M q.1) q.2) = piM (covGMC (GMCTilings.alpha d γ) δ) (hs q.1, glueR q.2)
    rw [h𝔐.piM_eq_twoSidedLBM h1, h2, h3']
  rw [coneLBMLaw, show (euclideanWienerLaw d).prod (euclideanWienerLaw d) = bm2 d from rfl, Measure.map_congr heq,
    ← Measure.map_map (hPi.comp hm1) hm2, hG, ← Measure.map_map hPi hm1, ← hC]

theorem isProbabilityMeasure_coneLaw {γ : ℝ} (hγ : Subcritical d γ) :
    IsProbabilityMeasure (coneLaw d (GMCTilings.alpha d γ) (GMCTilings.coupling d γ - GMCTilings.alpha d γ)) := by
  have hκ := coupling_sub_alpha_pos hγ
  have := isProbabilityMeasure_cplLaw hγ.two_le hκ
  rw [← map_cplField hγ.two_le hκ]
  infer_instance

/-- **`CovSuspInput d` from the three cone-level statements** (blueprint L6, Proposition L6.11):
`Π_#𝕄 = κ ∫ (Π ∘ a_τ)_#(Cone_α ⊗ 𝐖) dτ = κ ∫ (a_τ)_# Π_#(Cone_α ⊗ 𝐖) dτ = κ ∫ (a_τ)_# 𝒞 dτ`. -/
theorem covSuspInput_of (h1 : SuspFieldInput d) (h2 : SuspFlowInput d) (h3 : SuspIdentInput d) :
    CovSuspInput.{u} d := by
  intro γ hγ δ hδ hδ0 hconv Ω _ P _ hs hcone M hM hGMC h0
  have h𝔐 := isCovGMC_covGMC (d := d) (α := GMCTilings.alpha d γ) hδ
  have hPi := h𝔐.measurable_piM
  have hgood := (h2 hγ δ hδ hδ0 hconv 0).mono fun x hx => hx.1
  rw [h1 hγ, coneLBMLaw_eq_map_piM h3 hγ hδ hδ0 hconv hgood hcone hGMC h0, suspension, suspension,
    Measure.map_smul _ hPi.aemeasurable]
  congr 1
  have hfW := measurable_flowW_scaleR (d := d) (GMCTilings.coupling d γ)
  have hfX := measurable_flowX_uncurry (d := d) (GMCTilings.coupling d γ)
  set C₀ := (coneLaw d (GMCTilings.alpha d γ) (GMCTilings.coupling d γ - GMCTilings.alpha d γ)).prod (bmR d) with hC₀
  have hprob : IsProbabilityMeasure C₀ := by
    have := isProbabilityMeasure_coneLaw (d := d) hγ
    rw [hC₀]
    infer_instance
  have hR : (volume : Measure ℝ).prod (C₀.map (piM (covGMC (GMCTilings.alpha d γ) δ))) =
      ((volume : Measure ℝ).prod C₀).map (Prod.map id (piM (covGMC (GMCTilings.alpha d γ) δ))) := by
    rw [← Measure.map_prod_map _ _ measurable_id hPi, Measure.map_id]
  have hm : Measurable (Prod.map (id : ℝ → ℝ) (piM (covGMC (d := d) (GMCTilings.alpha d γ) δ))) :=
    measurable_id.prodMap hPi
  rw [hR, Measure.map_map hfX hm, Measure.map_map hPi hfW]
  ext A hA
  have hS1 : MeasurableSet ((piM (covGMC (GMCTilings.alpha d γ) δ) ∘ fun p : ℝ × (DistRd d × PathR d) =>
      flowW (GMCTilings.coupling d γ) scaleR p.1 p.2) ⁻¹' A) := (hPi.comp hfW) hA
  have hS2 : MeasurableSet ((fun p : ℝ × (DistRd d × PathR d) => flowX (GMCTilings.coupling d γ) p.1 p.2) ∘
      Prod.map id (piM (covGMC (GMCTilings.alpha d γ) δ)) ⁻¹' A) := (hfX.comp hm) hA
  rw [Measure.map_apply (hPi.comp hfW) hA, Measure.map_apply (hfX.comp hm) hA, Measure.prod_apply hS1,
    Measure.prod_apply hS2]
  refine lintegral_congr fun τ => measure_congr ?_
  filter_upwards [h2 hγ δ hδ hδ0 hconv τ] with x hx
  show (piM (covGMC (GMCTilings.alpha d γ) δ) (flowW (GMCTilings.coupling d γ) scaleR τ x) ∈ A) =
    (flowX (GMCTilings.coupling d γ) τ (piM (covGMC (GMCTilings.alpha d γ) δ) x) ∈ A)
  rw [hx.2]

end LBMHigherDim
