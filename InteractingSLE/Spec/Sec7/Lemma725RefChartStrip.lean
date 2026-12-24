/-
Copyright (c) 2026 InteractingSLE contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InteractingSLE.Spec.Sec7.Lemma725RefChartSel
import InteractingSLE.Spec.Sec7.PocketStopFieldStrip

/-!
# Lemma 7.25's pocket field data from the strip pocket

Packet PROVE-LEMMA725REF4, item 1. Specification §7.4.1, Aux. lemma 130 and Lemma 7.25's proof
(`source/spec/p385-432.md` L401–L515, pp. 408–414).

PROVE-STRIPSYS35's `StripPocketConfig.pocketWordEvolution_of_stripPocket_walls` derives hPW
(`Lemma725Ref.PocketWordEvolution κ′ r_L r_R`) from the strip pocket (random walls `R = α`, `β`, `Lr q = β^{(q)}` and
the counterflow `η`, with almost sure pathwise inputs) and the remaining field-level inputs
`PocketStopWallsInput`/`…Inf` (`hin`). **`pocketChartFieldStatement_of_stripPocket_walls`** runs the same
construction with the pocket chart explicit
(`Lemma725RefChartSel.pocketChartField_of_changeConfig'`) and concludes PROVE-LEMMA725REF3's named input
`Lemma725RefSafe.PocketChartFieldStatement κ′ r_L r_R` (the input of `href725`). The only additional hypothesis is the
determination companion of `hin`: `hdet`, the named input `PocketDetInput`/`…Inf` for the field `h₀ + u` on the same
configuration events, given their counterflow pocket configurations (Aux. lemma 125's "Recovering the local curve
from its local field", p. 398). The field-level data
of the conclusion are those of `hin`: the field is `h₀ + u` (`h₀` the zero-boundary GFF, `u` the bounded harmonic mean),
the chart is the shifted canonical pocket chart of `PocketStopWallsField`.

Conditional helper; no source theorem is replaced. Ruling R48: nothing here uses Theorem 1.2/1.3,
`Theorem12ParamStatement`, `Theorem13Statement` or any result taking them as hypotheses.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open QuantumZipper (H Hbar)
open LQGMetric (DistOn TestOn IsZeroBoundaryGFF)
open InteractingSLE.WangWu (negInv)
open SupercriticalConformalCovariance.GM24 (smoothDist)
open scoped NNReal ENNReal

namespace InteractingSLE.Sec7.Lemma725RefChart

open WangWu Lemma71I PocketCoord PocketJordan PocketMarks PocketWordAssembly PocketSeedOpen PocketLeftFrontier
  PocketCoupling StripPocketConfig Lemma725RefSafe

universe u

/-- **`PocketChartFieldStatement κ′ r_L r_R` from the strip pocket** (Aux. lemmas 35–36, 119, 124–125 and 130,
Lemma 7.25's proof): the hypotheses of `StripPocketConfig.pocketWordEvolution_of_stripPocket_walls` (with the bounded
harmonic mean `u` read as the distribution `smoothDist u`), and the determination companion `hdet` of `hin` for the
field `h₀ + u`. -/
theorem pocketChartFieldStatement_of_stripPocket_walls {κ' rL rR : ℝ} (hκ' : 4 < κ') (hL : -2 < rL)
    (hLd : rL < κ' / 2 - 4) (hRr : -2 < rR) (hRd : rR < κ' / 2 - 4)
    {Ω : Type u} {𝓦 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (h𝓦 : 𝓦 ≤ mΩ)
    {R β : Ω → ℝ≥0 → ℂ} {Lr : ℚ → Ω → ℝ≥0 → ℂ} {W : Ω → ℝ → ℝ} {η : Ω → ℝ → ℂ}
    (hRm : ∀ t, Measurable[𝓦] fun ω => R ω t) (hLm : ∀ q t, Measurable[𝓦] fun ω => Lr q ω t)
    (hβm : ∀ t, Measurable fun ω => β ω t) (hηm : ∀ t : ℝ, 0 ≤ t → Measurable fun ω => η ω t)
    (hηc : ∀ ω, ContinuousOn (η ω) (Ici 0)) (hηH : ∀ ω, ∀ t : ℝ, 0 ≤ t → η ω t ∈ Hbar)
    (hη0 : ∀ ω, η ω 0 = 0)
    (hR : ∀ᵐ ω ∂P, IsSimpleProper (R ω) ∧ IsWallReverseVisit (R ω) (η ω) ∧ IsWallVisited (R ω) (η ω))
    (hβ : ∀ᵐ ω ∂P, IsSimpleProper (β ω) ∧ IsWallReverseVisit (β ω) (η ω) ∧ IsWallVisited (β ω) (η ω))
    (hLw : ∀ q : ℚ, 0 < q → ∀ᵐ ω ∂P, IsSimpleProper (Lr q ω) ∧ IsWallReverseVisit (Lr q ω) (η ω) ∧
      Lr q ω (StripSys.rt q) = β ω (StripSys.rt q))
    (hnohit : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 < t → η ω t ≠ 0)
    (hlate : ∀ᵐ ω ∂P, ∀ N : ℝ≥0, ∃ t, N ≤ t ∧ β ω t ∉ range (R ω))
    (htrace : ∀ᵐ ω ∂P, IsLoewnerTrace (W ω) (η ω) ∧ Continuous (W ω) ∧ W ω 0 = 0)
    (hav : ∀ᵐ ω ∂P, ∀ q : ℚ, 0 ≤ (q : ℝ) → negInv (η ω q) ∉ leftSideOf (range (β ω)))
    (hattach : ∀ q : ℚ, 0 < q → ∀ᵐ ω ∂P, IsChangeConfigInc (R ω) (Lr q ω) (StripSys.rt q) →
      0 < rightLo (R ω) (Lr q ω) (StripSys.rt q) →
      Sec6.AttachmentConstancy (η ω) (cfPocket (R ω) (Lr q ω) (StripSys.rt q))
        (cfArcR (R ω) (Lr q ω) (StripSys.rt q)) (cfArcL (R ω) (Lr q ω) (StripSys.rt q))
        (firstHit (η ω) (cfArcR (R ω) (Lr q ω) (StripSys.rt q) 1))
        (firstHit (η ω) (cfArcR (R ω) (Lr q ω) (StripSys.rt q) 0)))
    (hattachI : ∀ q : ℚ, 0 < q → ∀ᵐ ω ∂P, IsChangeConfigInc (R ω) (Lr q ω) (StripSys.rt q) →
      rightLo (R ω) (Lr q ω) (StripSys.rt q) = 0 →
      Tendsto (fun t => ‖η ω t‖) atTop atTop ∧ IsWallVisited (Lr q ω) (η ω) ∧
        Sec6.AttachmentConstancyInf (η ω) (cfPocket (R ω) (Lr q ω) (StripSys.rt q))
          (cfArcRInf (R ω) (Lr q ω) (StripSys.rt q)) (cfArcLInf (R ω) (Lr q ω) (StripSys.rt q))
          (firstHit (η ω) (cfArcRInf (R ω) (Lr q ω) (StripSys.rt q) 0)))
    {h₀ : Ω → DistOn upperHalfPlaneOpens} (hh₀ : IsZeroBoundaryGFF upperHalfPlaneOpens h₀ P)
    {u : ℂ → ℝ} (hu : InnerProductSpace.HarmonicOnNhd u H) (hub : ∃ M : ℝ, ∀ z ∈ H, |u z| ≤ M)
    (hin : ∀ q : ℚ, 0 < q → ∀ G : Set Ω, MeasurableSet[𝓦 ⊔ Ito.nullSets P] G → 0 < P G →
      (∀ ω ∈ G, IsChangeConfigInc (R ω) (Lr q ω) (StripSys.rt q) ∧
        discTime 1 < rightHi (R ω) (Lr q ω) (StripSys.rt q)) →
      PocketStopField.PocketStopWallsInput (16 / κ') rL rR (𝓦 ⊔ Ito.nullSets P) P R (Lr q) (StripSys.rt q) W η
          {ω | ω ∈ G ∧ 0 < rightLo (R ω) (Lr q ω) (StripSys.rt q)} h₀ u ∧
        PocketStopField.PocketStopWallsInputInf (16 / κ') rL rR (𝓦 ⊔ Ito.nullSets P) P R (Lr q) (StripSys.rt q) W η
          {ω | ω ∈ G ∧ ¬ 0 < rightLo (R ω) (Lr q ω) (StripSys.rt q)} h₀ u)
    (hdet : ∀ q : ℚ, 0 < q → ∀ G : Set Ω, MeasurableSet[𝓦 ⊔ Ito.nullSets P] G → 0 < P G →
      (∀ ω ∈ G, IsChangeConfigInc (R ω) (Lr q ω) (StripSys.rt q) ∧
        discTime 1 < rightHi (R ω) (Lr q ω) (StripSys.rt q)) →
      (∀ ω ∈ G, 0 < rightLo (R ω) (Lr q ω) (StripSys.rt q) →
        IsCfPocketConfig (R ω) (Lr q ω) (StripSys.rt q) (W ω) (η ω)) →
      (∀ ω ∈ G, rightLo (R ω) (Lr q ω) (StripSys.rt q) = 0 →
        IsCfPocketConfigInf (R ω) (Lr q ω) (StripSys.rt q) (W ω) (η ω)) →
      PocketDetInput (16 / κ') (𝓦 ⊔ Ito.nullSets P) P R (Lr q) (StripSys.rt q) η
          {ω | ω ∈ G ∧ 0 < rightLo (R ω) (Lr q ω) (StripSys.rt q)}
          (fun ω => h₀ ω + smoothDist upperHalfPlaneOpens u) ∧
        PocketDetInputInf (16 / κ') (𝓦 ⊔ Ito.nullSets P) P R (Lr q) (StripSys.rt q) η
          {ω | ω ∈ G ∧ ¬ 0 < rightLo (R ω) (Lr q ω) (StripSys.rt q)}
          (fun ω => h₀ ω + smoothDist upperHalfPlaneOpens u)) :
    PocketChartFieldStatement.{u} κ' rL rR := by
  obtain ⟨q, hq, G, hGm, hPG, hG⟩ := exists_stripPocketEvent_ae (P := P) h𝓦 hRm hLm hβm hηm hηc hηH hη0 hR hβ
    hLw hnohit hlate (Q := fun q ω => (IsLoewnerTrace (W ω) (η ω) ∧ Continuous (W ω) ∧ W ω 0 = 0) ∧
      (∀ q : ℚ, 0 ≤ (q : ℝ) → negInv (η ω q) ∉ leftSideOf (range (β ω))) ∧
      (IsChangeConfigInc (R ω) (Lr q ω) (StripSys.rt q) → 0 < rightLo (R ω) (Lr q ω) (StripSys.rt q) →
        Sec6.AttachmentConstancy (η ω) (cfPocket (R ω) (Lr q ω) (StripSys.rt q))
          (cfArcR (R ω) (Lr q ω) (StripSys.rt q)) (cfArcL (R ω) (Lr q ω) (StripSys.rt q))
          (firstHit (η ω) (cfArcR (R ω) (Lr q ω) (StripSys.rt q) 1))
          (firstHit (η ω) (cfArcR (R ω) (Lr q ω) (StripSys.rt q) 0))) ∧
      (IsChangeConfigInc (R ω) (Lr q ω) (StripSys.rt q) → rightLo (R ω) (Lr q ω) (StripSys.rt q) = 0 →
        Tendsto (fun t => ‖η ω t‖) atTop atTop ∧ IsWallVisited (Lr q ω) (η ω) ∧
          Sec6.AttachmentConstancyInf (η ω) (cfPocket (R ω) (Lr q ω) (StripSys.rt q))
            (cfArcRInf (R ω) (Lr q ω) (StripSys.rt q)) (cfArcLInf (R ω) (Lr q ω) (StripSys.rt q))
            (firstHit (η ω) (cfArcRInf (R ω) (Lr q ω) (StripSys.rt q) 0))) ∧
      IsSimpleProper (β ω) ∧ Lr q ω (StripSys.rt q) = β ω (StripSys.rt q))
    (fun q hq => by
      filter_upwards [htrace, hav, hattach q hq, hattachI q hq, hβ, hLw q hq] with ω h1 h2 h3 h4 h5 h6
      exact ⟨h1, h2, h3, h4, h5.1, h6.2.2⟩)
  have hcfg : ∀ ω ∈ G, 0 < rightLo (R ω) (Lr q ω) (StripSys.rt q) →
      IsCfPocketConfig (R ω) (Lr q ω) (StripSys.rt q) (W ω) (η ω) := fun ω hω hpos => by
    obtain ⟨hconf, -, hrevR, hrevL, hvisR, ⟨htr, hWc, hW0⟩, havω, hatt, -, hβsp, hLβ⟩ := hG ω hω
    exact isCfPocketConfig_of_cfAvoid hconf hpos htr hWc hW0 hrevR hrevL hvisR (hatt hconf hpos) hβsp hLβ havω
  have hcfgI : ∀ ω ∈ G, rightLo (R ω) (Lr q ω) (StripSys.rt q) = 0 →
      IsCfPocketConfigInf (R ω) (Lr q ω) (StripSys.rt q) (W ω) (η ω) := fun ω hω h0 => by
    obtain ⟨hconf, -, hrevR, hrevL, hvisR, ⟨htr, hWc, hW0⟩, havω, -, hattI, hβsp, hLβ⟩ := hG ω hω
    obtain ⟨htrans, hvisL, hatt⟩ := hattI hconf h0
    exact isCfPocketConfigInf_of_cfAvoid hconf h0 htr hWc hW0 htrans hrevR hrevL hvisR hvisL hatt hβsp hLβ havω
  obtain ⟨hin1, hin2⟩ := hin q hq G hGm hPG fun ω hω => ⟨(hG ω hω).1, (hG ω hω).2.1⟩
  obtain ⟨hdet1, hdet2⟩ := hdet q hq G hGm hPG (fun ω hω => ⟨(hG ω hω).1, (hG ω hω).2.1⟩) hcfg hcfgI
  exact pocketChartField_of_changeConfig' (W := W) hκ' hL hLd hRr hRd (sup_le h𝓦 (Ito.nullSets_le P))
    (fun t => (hRm t).mono le_sup_left le_rfl) (fun t => (hLm q t).mono le_sup_left le_rfl) hGm hPG
    (fun ω hω => (hG ω hω).1) hcfg hcfgI hηm hh₀ hu hub hin1 hin2 hdet1 hdet2

end InteractingSLE.Sec7.Lemma725RefChart
