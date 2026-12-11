import LBMHigherDim.DMS.Lateral.ConeLaw
import Mathlib

/-!
# Theorem LBM-F (F3) and the assembly from the radial results (blueprint L5B, Theorem LBM-F)

For `κ > 0` and `(F2)` (`dmsRadialLaw κ = coneRadialLaw 2 κ`, LBM-DMS's Theorem L5B.14):
* `map_eq_of_isDMSQuantumCone`: a cone of [DMS21] (Def L5B.4) has the law `(𝖵^β[·] + ·)_#(𝐐_κ ⊗ Sph₂)` (no `(F2)` needed):
  the independence of `X` and `g` passes to `X` and `sphericalPart g`, and `Law(sphericalPart g) = sphericalLaw 2` for EVERY
  whole-space LGF `g` (Lemma L5B.17(d), `map_sphericalPart_lgf`);
* `isDMSQuantumCone_of_map_eq`: conversely, a measurable `h` with law `μ_{2,β,κ}` is a cone of [DMS21], with the auxiliary space
  `C(ℝ, ℝ) × 𝒟′(ℝ²)`, `𝐐_κ ⊗ (law of the normalized LGF)`, `X = fst`, `g = snd` (`IsWholeSpaceLGF.comp_of_map_eq`);
* **`isDMSQuantumCone_iff`** ((F3)): `IsDMSQuantumCone β κ h P ↔ IsAlphaQuantumCone 2 β κ h P` (⇒ by Lemma L5B.20(e),
  `isAlphaQuantumCone_of_map_eq_aux`; ⇐ by GMCTilings' `IsAlphaQuantumCone.map_eq_image`);
* `exists_isDMSQuantumCone` (existence) and `map_eq_of_isDMSQuantumCone'` (the common law);
* `DMSRadialFacts`: the radial part (F1) ∧ (F2) for every `κ > 0`, as ONE proposition; **`theoremF_of_radial`**: the prototype
  `theoremF` from it. `DMS/Lateral/TheoremF.lean` discharges `DMSRadialFacts` with LBM-DMS's `DMS.dms_F1` and
  `DMS.dmsRadialLaw_eq_coneRadialLaw`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim.DMS.Lateral

open HigherDimLQGMetric GMCTilings
open HigherDimLFPP (Rd)

/-- A [DMS21] cone has the law `(𝖵^β[·] + ·)_#(𝐐_κ ⊗ Sph₂)` (Definition L5B.4 with Lemma L5B.17(d)). -/
theorem map_eq_of_isDMSQuantumCone {β κ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd 2}
    (H : IsDMSQuantumCone β κ h P) :
    P.map h = ((dmsRadialLaw κ).prod (sphericalLaw 2)).map (Copy.coneMap β) := by
  obtain ⟨-, Ω', _, P', _, X, g, hX, hg, hXlaw, hind, hlaw⟩ := H
  rw [hlaw]
  have hS : Measurable fun w => sphericalPart (g w) := Cone.measurable_sphericalPart.comp hg.measurable
  have hind' : IndepFun X (fun w => sphericalPart (g w)) P' :=
    hind.comp measurable_id Cone.measurable_sphericalPart
  have hpair : P'.map (fun w => (X w, sphericalPart (g w))) = (dmsRadialLaw κ).prod (sphericalLaw 2) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hS.aemeasurable).1 hind', hXlaw,
      map_sphericalPart_lgf le_rfl hg]
  rw [← hpair, Measure.map_map (Copy.measurable_coneMap β) (hX.prodMk hS)]
  rfl

/-- A measurable `h` with the law `(𝖵^β[·] + ·)_#(𝐐_κ ⊗ Sph₂)` is a [DMS21] cone. -/
theorem isDMSQuantumCone_of_map_eq {β κ : ℝ} [IsProbabilityMeasure (dmsRadialLaw κ)] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {h : Ω → DistRd 2} (hm : Measurable h)
    (hlaw : P.map h = ((dmsRadialLaw κ).prod (sphericalLaw 2)).map (Copy.coneMap β)) :
    IsDMSQuantumCone β κ h P := by
  have := Cone.isProbabilityMeasure_normLGFLaw (le_refl 2)
  refine ⟨hm, C(ℝ, ℝ) × DistRd 2, inferInstance, (dmsRadialLaw κ).prod (normLGFLaw 2), inferInstance, Prod.fst,
    Prod.snd, measurable_fst, ?_, ?_, ?_, ?_⟩
  · have hsnd : ((dmsRadialLaw κ).prod (normLGFLaw 2)).map Prod.snd = normLGFLaw 2 := by
      rw [Measure.map_snd_prod, measure_univ, one_smul]
    exact (Cone.isWholeSpaceLGF_normLGFLaw (le_refl 2)).comp_of_map_eq measurable_snd hsnd
  · rw [Measure.map_fst_prod, measure_univ, one_smul]
  · exact indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  · rw [hlaw]
    have e : (fun w : C(ℝ, ℝ) × DistRd 2 => Copy.radialDist β w.1 + sphericalPart w.2) =
        Copy.coneMap β ∘ Prod.map id sphericalPart := rfl
    rw [e, ← Measure.map_map (Copy.measurable_coneMap β) (measurable_id.prodMap Cone.measurable_sphericalPart),
      ← Measure.map_prod_map _ _ measurable_id Cone.measurable_sphericalPart, Measure.map_id]
    rfl

/-- **(F3) of Theorem LBM-F** (given (F2)): a random distribution on `ℝ²` is a `β`-quantum cone of [DMS21, Def 4.10] iff it is
one of Definition 2.11. -/
theorem isDMSQuantumCone_iff {β κ : ℝ} (hκ : 0 < κ) (hF2 : dmsRadialLaw κ = coneRadialLaw 2 κ) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd 2) :
    IsDMSQuantumCone β κ h P ↔ IsAlphaQuantumCone 2 β κ h P := by
  have hA := radialInput_lgfRadialLaw' (le_refl 2)
  have hprob := hA.isProbabilityMeasure_coneRadialLaw hκ
  constructor
  · intro H
    refine isAlphaQuantumCone_of_map_eq_aux (le_refl 2) β hκ H.1 ?_
    rw [map_eq_of_isDMSQuantumCone H, hF2]
  · intro H
    have : IsProbabilityMeasure (dmsRadialLaw κ) := by rw [hF2]; exact hprob
    refine isDMSQuantumCone_of_map_eq H.measurable ?_
    rw [Cone.IsAlphaQuantumCone.map_eq_image (by norm_num) H, hF2]
    rfl

/-- **Existence** of a [DMS21] cone (given (F2)). -/
theorem exists_isDMSQuantumCone {β κ : ℝ} (hκ : 0 < κ) (hF2 : dmsRadialLaw κ = coneRadialLaw 2 κ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (h : Ω → DistRd 2),
      IsDMSQuantumCone β κ h P := by
  obtain ⟨Ω, mΩ, P, hP, h, H⟩ := exists_isAlphaQuantumCone_two_le (le_refl 2) β hκ
  exact ⟨Ω, mΩ, P, hP, h, (isDMSQuantumCone_iff hκ hF2 P h).2 H⟩

/-- **The common law** of the [DMS21] cones (given (F2)). -/
theorem map_eq_of_isDMSQuantumCone' {β κ : ℝ} (hF2 : dmsRadialLaw κ = coneRadialLaw 2 κ) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd 2} (H : IsDMSQuantumCone β κ h P) :
    P.map h = ((coneRadialLaw 2 κ).prod (sphericalLaw 2)).map (Copy.coneMap β) := by
  rw [map_eq_of_isDMSQuantumCone H, hF2]

end LBMHigherDim.DMS.Lateral

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

/-- **The radial part of Theorem LBM-F** ((F1) ∧ (F2) for every `κ > 0`; blueprint L5B, Theorems L5B.8, L5B.14, Lemma L5B.6):
LBM-DMS's results, stated as ONE proposition so that the lateral part and the assembly do not depend on their files. -/
def DMSRadialFacts : Prop :=
  ∀ κ : ℝ, 0 < κ →
    ((∀ ε : ℝ, 0 < ε → 0 < driftBMLaw κ ε posPaths) ∧
      (∀ᵐ w ∂BouRabeeGwynne.realWienerLaw, BddAbove {t : ℝ≥0 | w t + κ * t = 0}) ∧
      AEMeasurable (postLastZero κ) BouRabeeGwynne.realWienerLaw ∧
      IsDMSConditionedLaw κ (dmsCondLaw κ) ∧
      ∀ μ : Measure C(ℝ≥0, ℝ), IsDMSConditionedLaw κ μ → μ = dmsCondLaw κ) ∧
    dmsRadialLaw κ = GMCTilings.coneRadialLaw 2 κ

-- (LBM-FROZEN2, switch to the frozen layer: `LBMHigherDim.theoremF_of_radial` moved to `LBMHigherDim/Audit/Statements.lean`; they name frozen theorem anchors, which no library module sees)

end LBMHigherDim
