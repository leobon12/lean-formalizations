import CriticalCase.CD.Rooting.RootedField
import CriticalCase.CD.Radial.EnvField
import CriticalCase.CD.Radial.Lemma71Plug
import CriticalCase.CD.Rooting.RootedTopology

/-!
# ID, milestone 1: the environment sampler at a root (packet P-CD-E-ID)

Plan `planning/PLAN-CD-ENDGAME.md`, step ID (ruling CR28); normative statement `-- STEP ID` of
`planning/drafts/PLAN-CD-ENDGAME/Probe.lean`. Source: CD l. 1168–1198; report `planning/reports/P-CD-RID.md` §4.

**Status: the step headline `exists_rootSampler` is NOT in this file** (verdict BLOCKED, report
`planning/reports/P-CD-E-ID.md`): the plan's recipe for the constant `cc` (unit-sphere average of `h` plus
`ξ⁻¹ log J_X`) cannot work, and a correct `cc` needs the distributional limit of the band field (the field split
`h̄ = lim band + coarse + const`), which no landed module provides. This file contains the parts of ID that do not depend
on `cc`, all proved:

* `rootSampler P W x`: `((ω, X), ϑ) ↦ glue((B⁺, X), (G, ϑ))`, `B⁺` the forward half of the radial Brownian motion of the
  translated noise `W^x = wnTranslate W x`, `X` the inward path, `G = residual P W^x`, `ϑ` the phase (no unused noise);
* `measurable_rootSampler`: measurable for each root `x` (no joint measurability in `x` is claimed);
* `map_rootSampler`: its law under `(P ⊗ Q) ⊗ Haar` is `barrierEnvLaw d Q μ_G` for every probability `Q` and every `x`
  (independence of `B` and `G`, `map_radialBM`, `map_residual`, `rs_map_fwdPath_twoSidedWienerLaw`, and the product
  rearrangement `rs_map_rearrange`);
* `ae_jInt_rootSampler`: `J₀(S x q) = realJ ξ X` almost surely under `(P ⊗ Q_L) ⊗ Haar` (`X₀ = 0`, `ae_zero_of_isQL`).

These are clauses 1, 4 and 5 of the probe statement for `S := rootSampler P W`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric ProbabilityTheory
open scoped ENNReal NNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.CD.Rooting

open ConformalDimension ConformalDimension.Radial ConformalDimension.Graph HigherDimLQGMetric
open CriticalCase.CD.Radial

/-! ### Product rearrangement -/

section Rearrange

variable {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]

/-- `((a, b), c), e) ↦ ((a, c), (b, e))` pushes `((μ₁ ⊗ μ₂) ⊗ μ₃) ⊗ μ₄` to `(μ₁ ⊗ μ₃) ⊗ (μ₂ ⊗ μ₄)`. -/
theorem rs_map_rearrange (μ₁ : Measure α) (μ₂ : Measure β) (μ₃ : Measure γ) (μ₄ : Measure δ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure μ₃] [IsProbabilityMeasure μ₄] :
    (((μ₁.prod μ₂).prod μ₃).prod μ₄).map (fun p => ((p.1.1.1, p.1.2), (p.1.1.2, p.2))) =
      (μ₁.prod μ₃).prod (μ₂.prod μ₄) := by
  have h1 : (((μ₁.prod μ₂).prod μ₃).prod μ₄).map (Prod.map MeasurableEquiv.prodAssoc id) =
      (μ₁.prod (μ₂.prod μ₃)).prod μ₄ := by
    rw [← Measure.map_prod_map _ _ MeasurableEquiv.prodAssoc.measurable measurable_id, Measure.prodAssoc_prod,
      Measure.map_id]
  have h2 : ((μ₁.prod (μ₂.prod μ₃)).prod μ₄).map (Prod.map (Prod.map id Prod.swap) id) =
      (μ₁.prod (μ₃.prod μ₂)).prod μ₄ := by
    rw [← Measure.map_prod_map _ _ (measurable_id.prodMap measurable_swap) measurable_id,
      ← Measure.map_prod_map _ _ measurable_id measurable_swap, Measure.prod_swap, Measure.map_id, Measure.map_id]
  have h3 : ((μ₁.prod (μ₃.prod μ₂)).prod μ₄).map (Prod.map MeasurableEquiv.prodAssoc.symm id) =
      ((μ₁.prod μ₃).prod μ₂).prod μ₄ := by
    rw [← Measure.map_prod_map _ _ MeasurableEquiv.prodAssoc.symm.measurable measurable_id, Measure.map_id,
      ← Measure.prodAssoc_prod (μ := μ₁) (ν := μ₃) (τ := μ₂),
      Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable MeasurableEquiv.prodAssoc.measurable,
      MeasurableEquiv.symm_comp_self, Measure.map_id]
  have h4 : (((μ₁.prod μ₃).prod μ₂).prod μ₄).map MeasurableEquiv.prodAssoc = (μ₁.prod μ₃).prod (μ₂.prod μ₄) :=
    Measure.prodAssoc_prod
  have e : (fun p : ((α × β) × γ) × δ => ((p.1.1.1, p.1.2), (p.1.1.2, p.2))) =
      MeasurableEquiv.prodAssoc ∘ Prod.map MeasurableEquiv.prodAssoc.symm id ∘
        Prod.map (Prod.map id Prod.swap) id ∘ Prod.map MeasurableEquiv.prodAssoc id := by
    funext p; rfl
  rw [e, ← Measure.map_map MeasurableEquiv.prodAssoc.measurable
      ((MeasurableEquiv.prodAssoc.symm.measurable.prodMap measurable_id).comp
        (((measurable_id.prodMap measurable_swap).prodMap measurable_id).comp
          (MeasurableEquiv.prodAssoc.measurable.prodMap measurable_id))),
    ← Measure.map_map (MeasurableEquiv.prodAssoc.symm.measurable.prodMap measurable_id)
      (((measurable_id.prodMap measurable_swap).prodMap measurable_id).comp
          (MeasurableEquiv.prodAssoc.measurable.prodMap measurable_id)),
    ← Measure.map_map ((measurable_id.prodMap measurable_swap).prodMap measurable_id)
      (MeasurableEquiv.prodAssoc.measurable.prodMap measurable_id), h1, h2, h3, h4]

end Rearrange

/-! ### The sampler -/

section Sampler

variable {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω]

/-- **The environment sampler at the root `x`**: `S x ((ω, X), ϑ) = glue((B⁺, X), (G, ϑ))` with `B⁺` the forward half of
the radial Brownian motion of the translated noise `W^x`, `X` the inward path and `G` the residual of `W^x`. -/
def rootSampler (P : Measure Ω) (W : WN d → Ω → ℝ) (x : Rd d) (q : (Ω × C(ℝ≥0, ℝ)) × UnitAddCircle) :
    envSpace d :=
  glueEnv ((fwdPath (Field.radialBM P (Field.wnTranslate W x) q.1.1), q.1.2),
    (Field.residual P (Field.wnTranslate W x) q.1.1, q.2))

variable {P : Measure Ω} {W : WN d → Ω → ℝ}

theorem measurable_rootSampler (hW : IsWhiteNoise P W) (x : Rd d) : Measurable (rootSampler P W x) := by
  have hWx := Field.isWhiteNoise_wnTranslate hW x
  refine measurable_glueEnv.comp ?_
  refine ((measurable_fwdPath.comp ((Field.measurable_radialBM hWx).comp (measurable_fst.comp measurable_fst))).prodMk
    (measurable_snd.comp measurable_fst)).prodMk
    (((Field.measurable_residual hWx).comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)

/-- The forward half of the two-sided Wiener law is the Wiener law. -/
theorem rs_map_fwdPath_twoSidedWienerLaw :
    GMCTilings.twoSidedWienerLaw.map fwdPath = BouRabeeGwynne.realWienerLaw := by
  have h := map_fwdPath_envLaw₀ (d := 1) 0 (Measure.dirac (0 : DistRd 1))
  have hfst : (envLaw₀ 1 0 (Measure.dirac (0 : DistRd 1))).map Prod.fst = wienerDriftLaw 0 := by
    rw [envLaw₀, Measure.map_fst_prod, measure_univ, one_smul]
  rw [show (fun ω : envSpace 1 => fwdPath ω.1) = fwdPath ∘ Prod.fst from rfl,
    ← Measure.map_map measurable_fwdPath measurable_fst, hfst] at h
  have e1 : driftAdd 0 = id := by funext w; ext t; simp
  have e2 : LBMHigherDim.driftPath 0 0 = id := by funext w; ext t; simp [LBMHigherDim.driftPath]
  rw [wienerDriftLaw, e1, Measure.map_id, LBMHigherDim.driftBMLaw, e2, Measure.map_id] at h
  exact h

/-- The forward radial path and the residual of a white noise are independent with laws `W ⊗ μ_G`. -/
theorem rs_map_fwd_residual (hW : IsWhiteNoise P W) :
    P.map (fun ω => (fwdPath (Field.radialBM P W ω), Field.residual P W ω)) =
      BouRabeeGwynne.realWienerLaw.prod (Field.residualLaw d) := by
  have := hW.isProbabilityMeasure
  have hB := Field.measurable_radialBM hW
  have hG := Field.measurable_residual (d := d) hW
  have hind : IndepFun (fun ω => fwdPath (Field.radialBM P W ω)) (Field.residual P W) P :=
    (Field.indepFun_radialBM_residual hW).comp measurable_fwdPath measurable_id
  rw [(indepFun_iff_map_prod_eq_prod_map_map (f := fun ω => fwdPath (Field.radialBM P W ω))
      (g := Field.residual P W) (measurable_fwdPath.comp hB).aemeasurable hG.aemeasurable).1 hind,
    Field.map_residual hW]
  congr 1
  rw [show (fun ω => fwdPath (Field.radialBM P W ω)) = fwdPath ∘ Field.radialBM P W from rfl,
    ← Measure.map_map measurable_fwdPath hB, Field.map_radialBM hW, rs_map_fwdPath_twoSidedWienerLaw]

/-- **The law of the sampler** is the barrier environment law, for every root `x`. -/
theorem map_rootSampler (hW : IsWhiteNoise P W) (x : Rd d) {Q : Measure C(ℝ≥0, ℝ)} [IsProbabilityMeasure Q] :
    ((P.prod Q).prod circleLaw).map (rootSampler P W x) = barrierEnvLaw d Q (Field.residualLaw d) := by
  have := hW.isProbabilityMeasure
  have hWx := Field.isWhiteNoise_wnTranslate hW x
  set Φ : Ω → C(ℝ≥0, ℝ) × DistRd d := fun ω =>
    (fwdPath (Field.radialBM P (Field.wnTranslate W x) ω), Field.residual P (Field.wnTranslate W x) ω) with hΦ
  have hΦm : Measurable Φ :=
    (measurable_fwdPath.comp (Field.measurable_radialBM hWx)).prodMk (Field.measurable_residual hWx)
  have hlaw : P.map Φ = BouRabeeGwynne.realWienerLaw.prod (Field.residualLaw d) := rs_map_fwd_residual hWx
  have h1 : ((P.prod Q).prod circleLaw).map (Prod.map (Prod.map Φ id) id) =
      (((BouRabeeGwynne.realWienerLaw.prod (Field.residualLaw d)).prod Q).prod circleLaw) := by
    rw [← Measure.map_prod_map _ _ (hΦm.prodMap measurable_id) measurable_id,
      ← Measure.map_prod_map _ _ hΦm measurable_id, hlaw, Measure.map_id, Measure.map_id]
  have e : rootSampler P W x = glueEnv ∘ (fun p : ((C(ℝ≥0, ℝ) × DistRd d) × C(ℝ≥0, ℝ)) × UnitAddCircle =>
      ((p.1.1.1, p.1.2), (p.1.1.2, p.2))) ∘ Prod.map (Prod.map Φ id) id := by
    funext q; rfl
  have hr : Measurable (fun p : ((C(ℝ≥0, ℝ) × DistRd d) × C(ℝ≥0, ℝ)) × UnitAddCircle =>
      ((p.1.1.1, p.1.2), (p.1.1.2, p.2))) := by fun_prop
  rw [e, ← Measure.map_map measurable_glueEnv (hr.comp ((hΦm.prodMap measurable_id).prodMap measurable_id)),
    ← Measure.map_map hr ((hΦm.prodMap measurable_id).prodMap measurable_id), h1, rs_map_rearrange,
    barrierEnvLaw]

/-- **`J₀` at the sampler is the canonical inward integral** (`X₀ = 0` a.s. under `Q_L`). -/
theorem ae_jInt_rootSampler [IsProbabilityMeasure P] {ξ L : ℝ} {Q : Measure C(ℝ≥0, ℝ)} (hQ : CriticalCase.Prob.IsQL L Q) (x : Rd d) :
    ∀ᵐ q ∂((P.prod Q).prod circleLaw), jInt ξ (rootSampler P W x q) 0 = Lemma71.realJ ξ q.1.2 := by
  have := hQ.1
  have hmap : ((P.prod Q).prod circleLaw).map (fun q => q.1.2) = Q := by
    rw [show (fun q : (Ω × C(ℝ≥0, ℝ)) × UnitAddCircle => q.1.2) = Prod.snd ∘ Prod.fst from rfl,
      ← Measure.map_map measurable_snd measurable_fst, Measure.map_fst_prod, measure_univ, one_smul,
      Measure.map_snd_prod, measure_univ, one_smul]
  have h0 : ∀ᵐ q ∂((P.prod Q).prod circleLaw), q.1.2 0 = 0 :=
    ae_of_ae_map (measurable_snd.comp measurable_fst).aemeasurable (hmap ▸ ae_zero_of_isQL hQ)
  filter_upwards [h0] with q hq
  have e : ∀ v ∈ Iic (0 : ℝ), Real.exp (ξ * (rootSampler P W x q).1 v) =
      (fun s : ℝ => Real.exp (ξ * q.1.2 s.toNNReal)) (-v) := by
    intro v hv
    simp only [rootSampler, glueEnv]
    rw [twoSidedPath_of_nonpos _ hv, hq, sub_zero]
  rw [jInt, setIntegral_congr_fun measurableSet_Iic e]
  exact (integral_comp_neg_Iic 0 (fun s : ℝ => Real.exp (ξ * q.1.2 s.toNNReal))).trans (by rw [neg_zero]; rfl)

end Sampler

end CriticalCase.CD.Rooting
