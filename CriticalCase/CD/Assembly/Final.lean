import CriticalCase.CD.Assembly.Main
import CriticalCase.CD.BallMass.Prop62Plug
import CriticalCase.CD.Main.Prop72
import CriticalCase.CD.Radial.InterfacesMark
import CriticalCase.CD.Radial.Prop51
import CriticalCase.CD.Radial.ThinBand
import CriticalCase.CD.Radial.RadialCritPlug
import CriticalCase.CD.Radial.EnvMeasurable
import CriticalCase.CD.Radial.EnvFamily
import CriticalCase.CD.Radial.EnvFamilyMarks
import CriticalCase.CD.Radial.RootCompletionPlug
import CriticalCase.CD.Rooting.RootedTransfer

/-!
# FINAL: the (conditional) implementation of `CriticalCase.CD.theorem12_crit` (packet P-CD-E-FINAL)

Plan `planning/PLAN-CD-ENDGAME.md` (ruling CR28), plugs table and step FINAL; the composition is the probe's
`theorem12_crit_plan` (`planning/drafts/PLAN-CD-ENDGAME/Probe.lean`). Source: CD Theorem 1.2 at γ = √(2d).

**Early start** (plan rule D-6). FS, RLW, ID and RID2 have not landed, so the implementation is the CONDITIONAL theorem
`theorem12_crit_impl_of`, whose only extra hypotheses are their PROBE statements (`-- STEP FS`, `-- STEP RLW`,
`-- STEP ID`, `-- STEP RID2`), universally closed over the probe's section variables in the probe's order
(`{d} [NeZero d] {Ω} [MeasurableSpace Ω] {P} {W}`, then `{ξ} {D}` where used, then the theorem's own binders), verbatim up to
the landed names `CriticalCase.CD.Rooting.rootedField`, `…rootedBand`, `…rootPath`. Its conclusion is the frozen anchor's
statement, verbatim. Every landed step is used directly and every conditional one is plugged:

| input | source |
|---|---|
| MEAS | landed `measurable_envMetricCrit` (`Radial/EnvMeasurable.lean`) |
| ENV44, TB46 (with M43) | landed `envelope_critMark`, `thinBand_critMark` (`Radial/RadialCritPlug.lean`) |
| REV (with PASTSUP) | landed `critLaw_null_of_barrierEnvLaw_null`, used inside RCB's `critRootCont_of` |
| TR | `Rooting.ae_ae_rooted_of_ae_of hFS` |
| RCB | `critRootCont_of` at TR (from FS) and ID: `Final.critRootCont_of_steps` |
| FAM-A, FAM-B | `envMetricCritJ_family_of`, `critMark_eq_cellMark_of` at RCB |
| family instance | `Final.isEnvMetricFamily_critMark_of_rootCont` (probe `isEnvMetricFamily_critMark`) |
| P51 | `Final.prop51Input_crit_of_rootCont` (probe `prop51Input_crit`) |
| P72 headline | landed `Main.prop72_crit_of_prop51_of_rootedLocalBound` at MEAS and RID2 (`hRID2`) |
| P62, ASM | landed `BallMass.prop62_crit`, `Assembly.theorem12_crit_of_prop51_of` |

RLW is not consumed by this composition (only RID2's and ID's own proofs need it); its hypothesis `_hRLW` is kept so that
the plug-in is one application of `theorem12_crit_impl_of` to the four step names. The plug-in, once the four land, is
`theorem12_crit_impl := theorem12_crit_impl_of lintegral_rooting_crit_field ae_ae_rootedField_isLocalWeylModel
exists_rootSampler rootedLocalBound_crit` (draft text `planning/drafts/P-CD-E-FINAL/Impl.lean.in`), and then the provider
`CriticalCase.Provider.CD.theorem12_crit` (draft text `planning/drafts/P-CD-E-FINAL/Provider.lean.in`). This module does
not import the anchor or its provider (quarantine). Report: `planning/reports/P-CD-E-FINAL.md`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric ProbabilityTheory
open scoped ENNReal NNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.CD.Assembly

open ConformalDimension ConformalDimension.Radial ConformalDimension.Graph HigherDimLQGMetric
open CriticalCase.CD.Radial

namespace Final

/-- **RCB from FS and ID** (plan step RCB, plugged): root completion under `P_*` in RC's measurable form, from the probe
statements of FS (through TR's landed `ae_ae_rooted_of_ae_of`) and ID, by RCB's landed `critRootCont_of`. The conclusion,
closed over `d ξ D`, is the binder `hRCB` of RID2's `Main.rootedLocalBound_crit_of`. -/
theorem critRootCont_of_steps
    (hFS : ∀ {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
      [IsProbabilityMeasure P], 2 ≤ d → IsWhiteNoise P W →
      ∀ {L : ℝ}, 0 < L → ∀ {Z : Ω → Measure (Rd d)}, Measurable Z →
      (∀ᵐ ω ∂P, CriticalCase.Chaos.IsBarrierLimit d (Real.sqrt (2 * d)) L
        (CriticalCase.Chaos.bandPathFun P W ω) (Z ω)) →
      ∀ {Q : Measure C(ℝ≥0, ℝ)}, CriticalCase.Prob.IsQL L Q →
      ∀ {Ψ : Rd d → (ℝ × Rd d → ℝ) → DistRd d → ℝ≥0∞},
      (Measurable fun p : Rd d × (ℝ × Rd d → ℝ) × DistRd d => Ψ p.1 p.2.1 p.2.2) →
      ∫⁻ ω, ∫⁻ x, Ψ x (fun p => ConformalDimension.Chaos.bandField P W p.1 p.2 ω)
          (ConformalDimension.Chaos.hbar P W ω) ∂(Z ω) ∂P =
        ENNReal.ofReal L * ∫⁻ x, ∫⁻ q, Ψ x (CriticalCase.CD.Rooting.rootedBand P W x q)
          (CriticalCase.CD.Rooting.rootedField P W x q) ∂(P.prod Q))
    (hID : ∀ {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} {ξ : ℝ}
      {D : DistRd d → ContMetric d} [IsProbabilityMeasure P], 2 ≤ d → 0 < ξ →
      IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D → IsWhiteNoise P W →
      ∃ (S : Rd d → (Ω × C(ℝ≥0, ℝ)) × UnitAddCircle → envSpace d) (f₀ : C(Rd d, ℝ))
        (cc : Rd d → (ℝ × Rd d → ℝ) → DistRd d → ℝ),
        (∀ x, Measurable (S x)) ∧
        (Measurable fun p : Rd d × (ℝ × Rd d → ℝ) × DistRd d => cc p.1 p.2.1 p.2.2) ∧
        (∀ᵐ ω ∂P, Continuous fun x => cc x (fun p => ConformalDimension.Chaos.bandField P W p.1 p.2 ω)
          (ConformalDimension.Chaos.hbar P W ω)) ∧
        ∀ L : ℝ, 0 < L → ∀ Q : Measure C(ℝ≥0, ℝ), CriticalCase.Prob.IsQL L Q →
          (∀ x, ((P.prod Q).prod circleLaw).map (S x) = barrierEnvLaw d Q (Field.residualLaw d)) ∧
          (∀ x, ∀ᵐ q ∂((P.prod Q).prod circleLaw), jInt ξ (S x q) 0 = Lemma71.realJ ξ q.1.2) ∧
          ∀ᵐ x ∂(volume : Measure (Rd d)), ∀ᵐ q ∂((P.prod Q).prod circleLaw),
            ConformalDimension.Rooting.IsLocalWeylModel ξ
              (fun z => RootCompletion.critSingW (Real.sqrt (2 * d)) ξ (S x q) f₀ z +
                cc x (CriticalCase.CD.Rooting.rootedBand P W x q.1)
                  (CriticalCase.CD.Rooting.rootedField P W x q.1))
              0 (D (Field.envField 0 (brownianPart ξ (S x q))))
              (ConformalDimension.Rooting.transl x (D (CriticalCase.CD.Rooting.rootedField P W x q.1))))
    {d : ℕ} [NeZero d] {ξ : ℝ} {D : DistRd d → ContMetric d} (hd : 2 ≤ d) (hξ : 0 < ξ)
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D) :
    RootCompletion.CritRootContStatement d ξ D :=
  critRootCont_of hd hξ hD (fun hd hW => CriticalCase.CD.Rooting.ae_ae_rooted_of_ae_of hFS hd hW)
    (fun hd hξ hD hW => hID hd hξ hD hW)

variable {d : ℕ} [NeZero d] {ξ : ℝ} {D L : DistRd d → ContMetric d}

/-- **The metric-family instance from RCB** (plan plug "family instance"; the probe's `isEnvMetricFamily_critMark`, with
FAM-A and FAM-B the landed conditional `envMetricCritJ_family_of` and `critMark_eq_cellMark_of` at RCB). -/
theorem isEnvMetricFamily_critMark_of_rootCont (hd : 2 ≤ d) (hξ : 0 < ξ)
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    (hL : Covariant.IsCovariantVersion d ξ (Real.sqrt (2 * d)) D L)
    (hRCB : RootCompletion.CritRootContStatement d ξ D) :
    IsEnvMetricFamilyM d ξ (critMark hL hD (Real.sqrt (2 * d))) (envMetricCritJ D ξ)
      (envMetricCrit D (Real.sqrt (2 * d)) ξ) :=
  have hA := envMetricCritJ_family_of hd hξ hD hRCB
  { mark_eq := critMark_eq_cellMark_of hd hξ hD hL hRCB
    isLength := hA.1
    proper := hA.2.1
    weyl := hA.2.2.1
    isLength_pert := hA.2.2.2.1
    proper_pert := hA.2.2.2.2 }

open CriticalCase.CD.Radial.Prop51 CriticalCase.CD.Radial.ThinBand in
/-- **Proposition 5.1 at criticality from RCB** (plan plug P51; the probe's `prop51Input_crit`): R11's landed core
`prop51_core_crit` with `Renv = envRM ξ critMark`, from the family instance and the landed ENV44 and TB46. -/
theorem prop51Input_crit_of_rootCont (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    (hRCB : RootCompletion.CritRootContStatement d ξ D) (p : ℝ) (hp : (d : ℝ) < p) : Prop51InputCrit d ξ D p := by
  obtain ⟨L, hL⟩ := Covariant.exists_covariantVersion hD
  have hF := isEnvMetricFamily_critMark_of_rootCont hd hξ hD hL hRCB
  obtain ⟨hCount, cE, -, hgeo⟩ := envelope_critMark hd hξ hD hL
  have hTB := thinBand_critMark hd hξ hD hL
  have hI : FamilyInputs d ξ 1 cE (envRM ξ (critMark hL hD (Real.sqrt (2 * d))))
      (envMetricCrit D (Real.sqrt (2 * d)) ξ) :=
    ⟨fun f hf => envGeom_pert_crit hξ (hgeo _ hF.toIsCellMarkMetricM) (hF.weyl f 1 hf),
      fun f hf => hF.proper_pert f 1 hf,
      fun b₁ b₂ C₀ ζ δ B h1 h2 h3 h4 h5 h6 => hTB _ _ hF b₁ b₂ C₀ ζ 1 δ B h1 h2 h3 h4 zero_le_one h5 h6,
      hCount⟩
  obtain ⟨-, -, hδ₀0, hδ₀1, -, -, hsq, -⟩ := params_facts (d := d) hξ hp (by omega)
  have hp1 := one_lt_p hd hp
  obtain ⟨hM₀2, hM₀p⟩ := M0_facts hξ hp1
  set M₀ := betaP ξ p + 2 with hM₀
  obtain ⟨K₀, hK₀1, hK⟩ := prop51_core_crit hd hξ hp zero_le_one hI (b := 5 / 4) (by norm_num)
    (by norm_num) hM₀p
  refine ⟨fun f hf => hF.proper_pert f 1 hf, delta0 d ξ p, hδ₀0, by linarith, fun α₀ hα₀ => ?_⟩
  set K := max K₀ (-Real.log α₀) with hK_def
  have hKK₀ : K₀ ≤ K := le_max_left _ _
  have hK1 : 1 ≤ K := hK₀1.trans hKK₀
  obtain ⟨C, -, hC⟩ := hK K hKK₀
  refine ⟨Real.exp (-K), Real.exp_pos _, ?_, Real.exp (-K) ^ M₀, Real.rpow_pos_of_pos (Real.exp_pos _) _, ?_,
    qP d ξ p, hsq, C, 5 / 4, by norm_num, fun n hn R₀ hR₀ f hf => hC n hn R₀ hR₀ f hf⟩
  · calc Real.exp (-K) ≤ Real.exp (Real.log α₀) := Real.exp_le_exp.2 (by linarith [le_max_right K₀ (-Real.log α₀)])
      _ = α₀ := Real.exp_log hα₀
  · rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    exact Real.exp_lt_exp.2 (by nlinarith)

end Final

/-- **FINAL, early-start form** (plan rule D-6): the frozen statement of `CriticalCase.CD.theorem12_crit` (CD Theorem 1.2
at γ = √(2d), every `d ≥ 2`), verbatim, from the PROBE statements of FS (`hFS`), RLW (`_hRLW`, not consumed), ID (`hID`)
and RID2 (`hRID2`). Composition of the probe's `theorem12_crit_plan`: ASM (`theorem12_crit_of_prop51_of`) with P62
(`BallMass.prop62_crit`), the P72 plug (`Main.prop72_crit_of_prop51_of_rootedLocalBound` at MEAS and RID2) and the P51
plug (`Final.prop51Input_crit_of_rootCont` at RCB, itself `Final.critRootCont_of_steps hFS hID`). -/
theorem theorem12_crit_impl_of
    (hFS : ∀ {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
      [IsProbabilityMeasure P], 2 ≤ d → IsWhiteNoise P W →
      ∀ {L : ℝ}, 0 < L → ∀ {Z : Ω → Measure (Rd d)}, Measurable Z →
      (∀ᵐ ω ∂P, CriticalCase.Chaos.IsBarrierLimit d (Real.sqrt (2 * d)) L
        (CriticalCase.Chaos.bandPathFun P W ω) (Z ω)) →
      ∀ {Q : Measure C(ℝ≥0, ℝ)}, CriticalCase.Prob.IsQL L Q →
      ∀ {Ψ : Rd d → (ℝ × Rd d → ℝ) → DistRd d → ℝ≥0∞},
      (Measurable fun p : Rd d × (ℝ × Rd d → ℝ) × DistRd d => Ψ p.1 p.2.1 p.2.2) →
      ∫⁻ ω, ∫⁻ x, Ψ x (fun p => ConformalDimension.Chaos.bandField P W p.1 p.2 ω)
          (ConformalDimension.Chaos.hbar P W ω) ∂(Z ω) ∂P =
        ENNReal.ofReal L * ∫⁻ x, ∫⁻ q, Ψ x (CriticalCase.CD.Rooting.rootedBand P W x q)
          (CriticalCase.CD.Rooting.rootedField P W x q) ∂(P.prod Q))
    (_hRLW : ∀ {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} {ξ : ℝ}
      {D : DistRd d → ContMetric d} [IsProbabilityMeasure P], 2 ≤ d → 0 < ξ →
      IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D → IsWhiteNoise P W →
      ∀ {L : ℝ}, 0 < L → ∀ {Q : Measure C(ℝ≥0, ℝ)}, CriticalCase.Prob.IsQL L Q →
      ∀ᵐ x ∂(volume : Measure (Rd d)), ∀ᵐ q ∂(P.prod Q),
        (D (CriticalCase.CD.Rooting.rootedField P W x q)).IsLength ∧
        ProperSpace (D (CriticalCase.CD.Rooting.rootedField P W x q)).Space ∧
        ConformalDimension.Rooting.IsLocalWeylModel ξ
          (CriticalCase.CD.Rooting.rootFieldDens x (CriticalCase.CD.Rooting.rootPath P W x q)) x
          (D (ConformalDimension.Chaos.hbar P W q.1)) (D (CriticalCase.CD.Rooting.rootedField P W x q)))
    (hID : ∀ {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} {ξ : ℝ}
      {D : DistRd d → ContMetric d} [IsProbabilityMeasure P], 2 ≤ d → 0 < ξ →
      IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D → IsWhiteNoise P W →
      ∃ (S : Rd d → (Ω × C(ℝ≥0, ℝ)) × UnitAddCircle → envSpace d) (f₀ : C(Rd d, ℝ))
        (cc : Rd d → (ℝ × Rd d → ℝ) → DistRd d → ℝ),
        (∀ x, Measurable (S x)) ∧
        (Measurable fun p : Rd d × (ℝ × Rd d → ℝ) × DistRd d => cc p.1 p.2.1 p.2.2) ∧
        (∀ᵐ ω ∂P, Continuous fun x => cc x (fun p => ConformalDimension.Chaos.bandField P W p.1 p.2 ω)
          (ConformalDimension.Chaos.hbar P W ω)) ∧
        ∀ L : ℝ, 0 < L → ∀ Q : Measure C(ℝ≥0, ℝ), CriticalCase.Prob.IsQL L Q →
          (∀ x, ((P.prod Q).prod circleLaw).map (S x) = barrierEnvLaw d Q (Field.residualLaw d)) ∧
          (∀ x, ∀ᵐ q ∂((P.prod Q).prod circleLaw), jInt ξ (S x q) 0 = Lemma71.realJ ξ q.1.2) ∧
          ∀ᵐ x ∂(volume : Measure (Rd d)), ∀ᵐ q ∂((P.prod Q).prod circleLaw),
            ConformalDimension.Rooting.IsLocalWeylModel ξ
              (fun z => RootCompletion.critSingW (Real.sqrt (2 * d)) ξ (S x q) f₀ z +
                cc x (CriticalCase.CD.Rooting.rootedBand P W x q.1)
                  (CriticalCase.CD.Rooting.rootedField P W x q.1))
              0 (D (Field.envField 0 (brownianPart ξ (S x q))))
              (ConformalDimension.Rooting.transl x (D (CriticalCase.CD.Rooting.rootedField P W x q.1))))
    (hRID2 : ∀ {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} {ξ : ℝ}
      {D : DistRd d → ContMetric d} [IsProbabilityMeasure P], 2 ≤ d → 0 < ξ →
      IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D → IsWhiteNoise P W →
      ∀ {M : Ω → Measure (Rd d)}, Measurable M →
      (∀ᵐ ω ∂P, CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d))
        (CriticalCase.Chaos.bandPathFun P W ω) (M ω)) →
      ∀ k : ℕ, ∃ G : ℕ → Set (Rd d × Ω), (∀ ℓ, MeasurableSet (G ℓ)) ∧
        (∀ᵐ ω ∂P, ∃ ℓ, ∀ x ∈ Metric.closedBall (0 : Rd d) k, (x, ω) ∈ G ℓ) ∧
        ∀ ℓ, CriticalCase.CD.Main.P72.RootedLocalBound D ξ P
          (fun ω => D (ConformalDimension.Chaos.hbar P W ω)) M (Metric.closedBall (0 : Rd d) k) (G ℓ)) :
    ∀ (d : ℕ) (ξ : ℝ), 2 ≤ d → 0 < ξ →
    ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      (∀ᵐ ω ∂P, confDim (D (h ω)).Space = d) ∧
      ∀ p : ℝ, (d : ℝ) < p → ∀ᵐ ω ∂P, ∃ δ : MetricOn (D (h ω)).Space,
        IsQuasisymmetric δ.pt ∧ μH[p] (univ : Set δ.Space) = 0 := by
  refine CriticalCase.CD.Assembly.theorem12_crit_of_prop51_of ?_ ?_ ?_
  · intro d _ Ω _ P W _ hd ξ hξ D hD hW M hMm hM q₀ hq₀
    exact CriticalCase.CD.BallMass.prop62_crit hd hξ hD hW hMm hM hq₀
  · intro d _ Ω _ P W _ hd ξ hξ D hD H51 hW M hMm hM
    exact CriticalCase.CD.Main.prop72_crit_of_prop51_of_rootedLocalBound hd hξ hD H51 hW hMm hM
      (fun f => measurable_envMetricCrit hξ hD.measurable _ f) (hRID2 hd hξ hD hW hMm hM)
  · intro d _ ξ hd hξ D hD p hp
    exact Final.prop51Input_crit_of_rootCont hd hξ hD (Final.critRootCont_of_steps hFS hID hd hξ hD) p hp

end CriticalCase.CD.Assembly
