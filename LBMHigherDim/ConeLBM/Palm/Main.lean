import LBMHigherDim.ConeLBM.Palm.Inputs
import GMCTilings.Frozen.ConeMove
import LBMHigherDim.Params.Basic

/-!
# Theorem E from the named inputs (blueprint L6, Theorem E and its proof; ruling L9's form)

`theoremE_of_inputs`: the frozen statement `theoremE` (prototype `TierC.lean`), for every `Ω` in universe `u`, from
`ConeLBMFacts d` (LBM-CLBM1), `ConeRerootTransport d` (Prop L6.11, Prop L6.14, Cor L6.15) and `ConeHeightInput d`
(Lemma L6.12, Lemma L6.4 (f) for `sphereAvg`).

Proof (blueprint L6, proof of Theorem E): fix `t` and a version `M`; `𝒞 = Law(h⋆, 𝒳)`. Lemma L6.16
(`map_rerootX_suspension_of_transport`) turns the `J`-invariance into the `ρ_t`-invariance of the suspension; Lemma L6.17
with the identification of the section (`map_rerootE_eq`) gives `𝒞`-a.s. `R_t ∈ (0, ∞)` and `(rerootE Q t)_# 𝒞 = 𝒞`; both
transfer from `𝒞` to `P ⊗ P_0 ⊗ P_0` along `q ↦ (h⋆, 𝒳)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings.Rerooting BouRabeeGwynne ParameterizedWalk
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- `κ = Q − α > 0`. -/
theorem coupling_sub_alpha_pos {γ : ℝ} (hγ : Subcritical d γ) : 0 < GMCTilings.coupling d γ - GMCTilings.alpha d γ := by
  have h1 := hγ.alpha_lt_two
  have h2 := hγ.coupling_gt_two
  linarith

/-- `{f | ∀ᵐ τ, Tm₀(a_τ f) = τ}` is measurable. -/
theorem measurableSet_ae_height (Q : ℝ) {Tm₀ : DistRd d → ℝ} (hTm : Measurable Tm₀) :
    MeasurableSet {f : DistRd d | ∀ᵐ τ : ℝ, Tm₀ (flowF Q τ f) = τ} := by
  have hS : MeasurableSet {p : ℝ × DistRd d | Tm₀ (flowF Q p.1 p.2) = p.1} :=
    measurableSet_eq_fun (hTm.comp (measurable_flowF_uncurry Q)) measurable_fst
  have hv : Measurable fun f : DistRd d => volume ((fun τ : ℝ => (τ, f)) ⁻¹' {p : ℝ × DistRd d | Tm₀ (flowF Q p.1 p.2) = p.1}ᶜ) :=
    measurable_measure_prodMk_right hS.compl
  have e : {f : DistRd d | ∀ᵐ τ : ℝ, Tm₀ (flowF Q τ f) = τ} =
      (fun f : DistRd d => volume ((fun τ : ℝ => (τ, f)) ⁻¹' {p : ℝ × DistRd d | Tm₀ (flowF Q p.1 p.2) = p.1}ᶜ)) ⁻¹' {0} := by
    ext f
    simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, ae_iff]
    rfl
  rw [e]
  exact hv (measurableSet_singleton 0)

/-- **Theorem E** (blueprint L6, ruling L9's form; the frozen statement `theoremE`) from the named inputs. -/
theorem theoremE_of_inputs.{u} (hF : ConeLBMFacts.{u} d) (hR : ConeRerootTransport.{u} d) (hH : ConeHeightInput.{u} d)
    (hd : Even d) (_hd2 : 2 ≤ d) {γ : ℝ} (hγ : Subcritical d γ) {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {hs : Ω → DistRd d}
    (hcone : GMCTilings.IsAlphaQuantumCone d (GMCTilings.alpha d γ) (GMCTilings.coupling d γ - GMCTilings.alpha d γ) hs P) :
    (∃ M : Ω → Measure (Rd d), Measurable M ∧ IsGMCOf P (GMCTilings.alpha d γ) hs {0}ᶜ M ∧ ∀ ω, M ω {0} = 0) ∧
    ∀ M : Ω → Measure (Rd d), Measurable M → IsGMCOf P (GMCTilings.alpha d γ) hs {0}ᶜ M → (∀ ω, M ω {0} = 0) →
      (∀ᵐ ω ∂P, IsKatoPB (M ω) ∧ ∀ x, ∀ᵐ b ∂(bm x), pcafClock (M ω) b 0 = 0 ∧
        (∀ t, pcafClock (M ω) b t ≠ ⊤) ∧ Continuous (pcafClock (M ω) b) ∧ StrictMono (pcafClock (M ω) b) ∧
        Tendsto (pcafClock (M ω) b) atTop (𝓝 ⊤)) ∧
      AEMeasurable (fun q : Ω × BrownianPath d × BrownianPath d => (hs q.1, twoSidedLBM (M q.1) q.2))
        (P.prod ((euclideanWienerLaw d).prod (euclideanWienerLaw d))) ∧
      ∀ t : ℝ,
        (∀ᵐ q ∂(P.prod ((euclideanWienerLaw d).prod (euclideanWienerLaw d))),
          (embedLevelSet (GMCTilings.coupling d γ) (hs q.1) (twoSidedLBM (M q.1) q.2 t)).Nonempty ∧
          BddAbove (embedLevelSet (GMCTilings.coupling d γ) (hs q.1) (twoSidedLBM (M q.1) q.2 t)) ∧
          0 < embedRadius (GMCTilings.coupling d γ) (hs q.1) (twoSidedLBM (M q.1) q.2 t)) ∧
        (P.prod ((euclideanWienerLaw d).prod (euclideanWienerLaw d))).map (fun q =>
          (GMCTilings.coneMove (GMCTilings.coupling d γ) (twoSidedLBM (M q.1) q.2 t)
              (embedRadius (GMCTilings.coupling d γ) (hs q.1) (twoSidedLBM (M q.1) q.2 t)) 0 (hs q.1),
            recenterScale t (embedRadius (GMCTilings.coupling d γ) (hs q.1) (twoSidedLBM (M q.1) q.2 t))
              (twoSidedLBM (M q.1) q.2))) =
        (P.prod ((euclideanWienerLaw d).prod (euclideanWienerLaw d))).map (fun q => (hs q.1, twoSidedLBM (M q.1) q.2)) := by
  obtain ⟨hex, hall⟩ := hF hd hγ hcone
  refine ⟨hex, fun M hM hGMC h0 => ?_⟩
  obtain ⟨hclock, hmeas⟩ := hall M hM hGMC h0
  refine ⟨hclock, hmeas, fun t => ?_⟩
  set Q := GMCTilings.coupling d γ with hQ
  set κ := GMCTilings.coupling d γ - GMCTilings.alpha d γ with hκdef
  have hκ : 0 < κ := coupling_sub_alpha_pos hγ
  set μ := P.prod ((euclideanWienerLaw d).prod (euclideanWienerLaw d)) with hμ
  set Fq : Ω × BrownianPath d × BrownianPath d → DistRd d × PathR d :=
    fun q => (hs q.1, twoSidedLBM (M q.1) q.2) with hFq
  set C := μ.map Fq with hCdef
  have hCeq : C = coneLBMLaw P hs M := rfl
  have : IsProbabilityMeasure C := inferInstance
  have : IsProbabilityMeasure (coneLBMLaw P hs M) := by unfold coneLBMLaw; infer_instance
  obtain ⟨⟨Tm₀, hTm, hTae⟩, G, hGm, hGae, hGlev⟩ := hH hd hγ hcone
  -- the first marginal of `𝒞` is the law of the cone
  have hfst : C.map Prod.fst = P.map hs := by
    rw [hCdef, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hmeas]
    have e : (Prod.fst ∘ Fq) = hs ∘ Prod.fst := rfl
    rw [e, ← Measure.map_map hcone.measurable measurable_fst, hμ, Measure.map_fst_prod, measure_univ, one_smul]
  have hlift : ∀ {p : DistRd d → Prop}, MeasurableSet {f | p f} → (∀ᵐ ω ∂P, p (hs ω)) → ∀ᵐ ξ ∂C, p ξ.1 := by
    intro p hp h
    have h1 : ∀ᵐ f ∂(C.map Prod.fst), p f := by
      rw [hfst]
      exact (ae_map_iff hcone.measurable.aemeasurable hp).2 h
    exact ae_of_ae_map measurable_fst.aemeasurable h1
  have hC : ∀ᵐ ξ ∂C, ∀ᵐ τ : ℝ, (Tm₀ ∘ Prod.fst) (flowX Q τ ξ) = τ :=
    hlift (p := fun f => ∀ᵐ τ : ℝ, Tm₀ (flowF Q τ f) = τ) (measurableSet_ae_height Q hTm) hTae
  have hGC : ∀ᵐ ξ ∂C, ξ ∈ Prod.fst ⁻¹' G := hlift (p := fun f => f ∈ G) hGm hGae
  have hTM := map_rerootX_suspension_of_transport (hR hd hγ hcone M hM hGMC h0) t
  rw [← hCeq] at hTM
  obtain ⟨hlev, hae, hmap⟩ := map_rerootE_eq hκ (hTm.comp measurable_fst) hC (measurable_fst hGm) hGC
    (fun z hz τ => hGlev z.1 hz τ) t hTM
  refine ⟨ae_of_ae_map hmeas hlev, ?_⟩
  show μ.map (rerootE Q t ∘ Fq) = μ.map Fq
  rw [← AEMeasurable.map_map_of_aemeasurable hae hmeas, hmap]

end LBMHigherDim
