import PositiveQMetric.S01.OpenInputs5
import PositiveQMetric.S11.Prop112Allowed
import PositiveQMetric.A112.Bridges.IndepAnnulusBlocks
import PositiveQMetric.A112.Bridges.IndepFineIdentify
import PositiveQMetric.A112.Bridges.IndepNoiseInstance
import PositiveQMetric.A112.Bridges.IndepNoiseKeeping
import PositiveQMetric.A112.Interfaces.I09Close
import PositiveQMetric.A112.Interfaces.I11Close
import PositiveQMetric.A112.Interfaces.I11Close2
import PositiveQMetric.A112.Interfaces.I11Close3
import PositiveQMetric.A112.Interfaces.I11Close4
import PositiveQMetric.A112.Interfaces.I14Close
import PositiveQMetric.A112.Interfaces.TransferAssembly
import PositiveQMetric.A112.Interfaces.TransferInputs
import PositiveQMetric.A112.Interfaces.TransferProjection
import PositiveQMetric.A112.Prelim.E24CappedLabels
import PositiveQMetric.A112.Prelim.E24I11Density
import PositiveQMetric.A112.S10.B2_LocalizedBundle
import PositiveQMetric.A112.S10.BridgedXferFinal
import PositiveQMetric.A112.S11.CubeCoordinates
import PositiveQMetric.A112.S11.FieldPairings
import PositiveQMetric.A112.S11.FieldPairingsAssembly
import PositiveQMetric.A112.S11.LFPPAlmostSure
import PositiveQMetric.A112.S11.LFPPArray
import PositiveQMetric.A112.S11.LFPPCoupling
import PositiveQMetric.A112.S11.LFPPFieldFacts
import PositiveQMetric.A112.S11.LFPPRealization
import PositiveQMetric.A112.S11.NoiseKeeping
import PositiveQMetric.A112.S11.NoiseKeepingHstage
import PositiveQMetric.A112.S11.NoiseKeepingHstageFinal
import PositiveQMetric.A112.S11.NoiseKeepingStage
import PositiveQMetric.A112.S12.BridgedLFPP
import PositiveQMetric.A112.S12.BridgedLFPPProbability
import PositiveQMetric.A112.S14.BridgedSrcBlocks
import PositiveQMetric.A112.S14.BridgedSrcF9
import PositiveQMetric.A112.S14.BridgedSrcGerm
import PositiveQMetric.A112.S14.BridgedSrcReplica
import PositiveQMetric.A112.S15.BridgedNoiseKernel

/-!
# SV-01.21, fifth round, with Proposition 11.2 in the allowed-cutoff form (ruling Q27)

Packet PR-SV-11 round 8. Ruling Q27(a) approves retyping `XferS11Inputs.I2` from `S11Prop112`
(labels required at every pair of cutoff index and scale, finding A4: suspected unsatisfiable) to
the allowed-cutoff form `S11Prop112A` (`S11/Prop112Allowed.lean`: labels and `full_eq` only for
`n ≥ nmin m`). Here:

* `Theorem12OpenInputs5A`: `Theorem12OpenInputs5` with fields 2–3 retyped: `prop112` asks
  `S11Prop112A` along every cutoff sequence, and `srcReplicaMixedBound` is quantified over the
  source-model couplings `SrcCouplingA` of the A-form. The other eight fields are unchanged.
* `sv01_21_theorem_1_2_open5A` and `sv01_21_frozen_theorem12_open5A`: Theorem 1.2 (ASM-0 form and
  the frozen `STMTREC.theorem12` conclusion, verbatim) from `Theorem12OpenInputs5A`.

Every consumer of `XferS11Inputs` on this path is restated against `XferS11InputsA`
(`A112/Interfaces/TransferInputs.lean`, identical to `XferS11Inputs` except for `I2`), with the S11
construction through `prop112A_block`. The restated declarations live in
`PositiveQMetric/A112/**` (one file per original file, the same proofs with every declaration that
depends on `S11Prop112` renamed with suffix `A`); this file is the restated `S01/OpenInputs5.lean`.
Old signatures are untouched.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric.S01

open Assembly Interfaces

/-- **Proposition 13.31 for one pair of canonical `PreStrong` rules** from IF-11's round-4
per-pair data, with Lemma 2.9's labels in E-24's dense form, Lemma 13.13 / 13.14 in their
capped forms, and SV-18.23's predecessors (`I11SuppressionPredecessorsInput`) in place of
SV-18's scene data. The conversions are those of `e24_i11_pairInputsDense_of_close4`; the scalar
identity is `asm5_s18_forward_scalar_unique`. -/
theorem asm5_i11_pair_scalarA (p : Parameters) (H : XferS11InputsA p) (est : UniformEstimates p)
    {D E : Rule p} (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E)
    (hEpre : PreStrong p E) {c cD cE : ℝ → ℝ} {aUp AUp pUp aRev ARev pRev : ℝ}
    (hc0 : ∀ r, 0 ≤ c r) (hprof : I11RescalingProfile p E c)
    (hcD : ∀ r, 0 < r → 0 < cD r) (hcE : ∀ r, 0 < r → 0 < cE r)
    (haUp : 0 < aUp) (haAUp : aUp ≤ AUp) (hpUp : 0 < pUp)
    (haRev : 0 < aRev) (haARev : aRev ≤ ARev) (hpRev : 0 < pRev)
    (hdDE : I11DensityInput p D E cD cE) (hdED : I11DensityInput p E D cE cD)
    (hlabelUp : E24I11DenseLabelInput p D E c (i11Upper p D E) aUp AUp pUp)
    (hspanUp : ASM5I11CappedSpanInput p D c AUp)
    (hlabelRev : E24I11DenseLabelInput p E D c (i11Upper p E D) aRev ARev pRev)
    (hspanRev : ASM5I11CappedSpanInput p E c ARev)
    (hocc : ASM5I11CappedOccupationInput p E c ARev)
    (hpred : I11SuppressionPredecessorsInput p D E c AUp pUp ARev pRev) :
    ∃ a : ℝ, 0 < a ∧ ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d,
      ∀ x y, E h (x, y) = ENNReal.ofReal a * D h (x, y) := by
  have hdenseDE := i11_profileDense_of_splitA H hD hDpre hE hEpre
    (i11_denseSplit_of_densityA H est hD hE hdDE)
  have hdenseED := i11_profileDense_of_splitA H hE hEpre hD hDpre
    (i11_denseSplit_of_densityA H est hE hD hdED)
  obtain ⟨htransDE, htransED⟩ := tl_i11BufferedTranslationInput_both p hD hE c
  obtain ⟨C₀, hC₀, hlow, hup, hnd⟩ := i11_comparison hcD hcE hdenseDE hdenseED
    (i11_pointFiniteness_of_xferA H hD) (i11_pointFiniteness_of_xferA H hE)
  have hs0 : ∀ r z h, 0 ≤ i11RawUnit p c r z h := fun r z h =>
    mul_nonneg (hc0 r) (Real.exp_pos _).le
  have hspos : ∀ R z h, 0 < R → 0 < i11RawUnit p c R z h := fun R z h hR =>
    mul_pos (hprof R hR).1 (Real.exp_pos _)
  have hsupp : ∀ b₂ : ℝ, (i11Upper p D E)⁻¹ < b₂ →
      ((i11Upper p E D)⁻¹)⁻¹ / 2 ≤ b₂ → b₂ < ((i11Upper p E D)⁻¹)⁻¹ →
      S18FixedThresholdSuppressionInput (i11Law p) (i11Metric D) (i11Metric E)
        (fun R h => i11RawUnit p c R 0 h) (i11Upper p D E) AUp pUp ARev pRev b₂ := by
    intro b₂ h1 h2 h3
    rw [inv_inv] at h2 h3
    obtain ⟨ι, β, L, hP⟩ := hpred b₂ h1 h2 h3
    exact s18_fixed_threshold_suppression_of_predecessors (i11_two_le_dim p) (i11Law p) id
      (i11_isNormalizedLGF_id p) ι β L (i11Metric D) (i11Metric E) _ hpUp hP
  obtain ⟨a, ha, hae⟩ := asm5_s18_forward_scalar_unique (i11Law p) (i11Metric D) (i11Metric E)
    (i11RawUnit p c) _ _ p.ξ.1 hs0 hspos (inv_pos.mpr hC₀) hlow hup hnd
    (i11_unitSpeedGeodesic_of_xferA H hD hDpre) (i11_unitSpeedGeodesic_of_xferA H hE hEpre)
    htransDE htransED haUp haAUp hpUp haRev haARev hpRev hlabelUp hspanUp hlabelRev hspanRev
    (i11_middleCrossing_of_profileA H hprof) hocc hsupp (i11_weyl hDpre) (i11_weyl hEpre)
  exact ⟨a, ha, hae.mono fun _ hh => hh.1⟩

/-- **Assembly row I11** (`CanonicalRigidityStatement`) from XFER-1's bundle, I06 and the six
I11 inputs above: E-24's Lemma 2.9 producers for the density and the dense labels, the capped
span and occupation, and SV-18.23's predecessors. -/
theorem asm5_i11_holdsA (p : Parameters) (H : XferS11InputsA p) (est : UniformEstimates p)
    (hmix : ASM5PairMixedBoundInput p) (hmixLoc : ASM5PairMixedLocalityInput p)
    (hlabLoc : ASM5PairLabelLocalityInput p) (hspan : ASM5CappedSpanField p)
    (hocc : ASM5CappedOccupationField p) (hpredF : ASM5PairPredecessorField p) :
    CanonicalRigidityStatement p := by
  intro D E hD hDpre hE hEpre
  obtain ⟨c, hc0, hprof⟩ := i11_exists_rescalingProfile p est hE hEpre
  obtain ⟨cD, cE, hcD, hcE, hfullDE, hfullED⟩ := hmix D E hD hDpre hE hEpre
  obtain ⟨a, b, ha, hab, hmixDE, hmixED⟩ := hmixLoc D E hD hDpre hE hEpre
  obtain ⟨a', b', ha', hab', hlabDE, hlabED⟩ := hlabLoc D E hD hDpre hE hEpre c hc0 hprof
  obtain ⟨hdDE, hdED, aH₀, pS₀, haH₀, hpS₀, hlab⟩ := e24_i11_pair_lemma29_inputsA p H est hD
    hDpre hE hEpre hc0 hprof hcD hcE hfullDE hfullED ha hab hmixDE hmixED ha' hab' hlabDE hlabED
  obtain ⟨AD, hAD, hspanD⟩ := hspan D E hD hDpre hE hEpre c hc0 hprof
  obtain ⟨AE, hAE, hspanE⟩ := hspan E E hE hEpre hE hEpre c hc0 hprof
  obtain ⟨AUp, pUp, ARev, pRev, hAUp, hpUp, hpUp₀, hARev, hpRev, hpRev₀, hX⟩ :=
    hpredF D E hD hDpre hE hEpre c hc0 hprof pS₀ (max AD AE) hpS₀ (lt_max_of_lt_left hAD)
  have hs0 : ∀ r z h, 0 ≤ i11RawUnit p c r z h := fun r z h =>
    mul_nonneg (hc0 r) (Real.exp_pos _).le
  have hADUp : AD ≤ AUp := (le_max_left _ _).trans hAUp
  have hAERev : AE ≤ ARev := (le_max_right _ _).trans hARev
  set aH := min aH₀ (min AD AE) with haH_def
  have haH : 0 < aH := lt_min haH₀ (lt_min hAD hAE)
  have haHUp : aH ≤ AUp := (min_le_right _ _).trans ((min_le_left _ _).trans hADUp)
  have haHRev : aH ≤ ARev := (min_le_right _ _).trans ((min_le_right _ _).trans hAERev)
  have hlabelUp := (hlab aH pUp (i11Upper p D E) AUp haH (min_le_left _ _) hpUp₀).1
  have hlabelRev := (hlab aH pRev (i11Upper p E D) ARev haH (min_le_left _ _) hpRev₀).2
  exact asm5_i11_pair_scalarA p H est hD hDpre hE hEpre hc0 hprof hcD hcE haH haHUp hpUp haH
    haHRev hpRev hdDE hdED hlabelUp (asm5_cappedSpan_mono hs0 hADUp hspanD) hlabelRev
    (asm5_cappedSpan_mono hs0 hAERev hspanE)
    (hocc E hE hEpre c hprof ARev (hAE.trans_le hAERev)) hX


/-- **XFER-1's bundle from (9.8) and Proposition 11.2 in S11's form** (`I8` discharged). -/
theorem asm5_xferS11InputsA (p : Parameters) (hQ : 0 < Q p)
    (hb : S10yConvBernsteinInputs p)
    (hI2 : ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales → Nonempty (S11.S11Prop112A p ε)) :
    Interfaces.XferS11InputsA p :=
  s10y_xferS11InputsA p hQ hb hI2 (asm5_xferI8 p)

/-- `Theorem12OpenInputs5` with Proposition 11.2 in the allowed-cutoff form (ruling Q27(a)):
fields 2 (`prop112`) and 3 (`srcReplicaMixedBound`) are retyped to `S11Prop112A` and its
source-model couplings; the other eight fields are those of `Theorem12OpenInputs5`. -/
structure Theorem12OpenInputs5A (p : Parameters) : Prop where
  /-- I05, I06 and `XferS11InputsA`' Theorem 11.1(1)–(3): Proposition 9.3 / (9.8) for the
  convolution objective on deterministic menu families. Owner: **PR-SV-09**
  (`s09_conv_networkBernsteinInput_split`, uncommitted `S09/BridgedConvS10.lean`, open hypothesis
  `hblocks : S09BlockPresentation`); consumer PR-SV-10-B2 (`s10y_*`). -/
  convBernstein : S10yConvBernsteinInputs p
  /-- `XferS11InputsA.I2`: Proposition 11.2 in S11's allowed-cutoff form `S11Prop112A` (annular
  template, finite rational menus, measurable success bits with the prelimit attachment/connector
  events, and an E-24 label system for them at the *allowed* cutoffs `n ≥ nmin m`), along every
  cutoff sequence. Owner: **PR-SV-10** (Proposition 11.2) with **PR-SV-11** (S11's form, built on
  the source model from named inputs: `S11SrcProp112UnitInput.toA` and
  `s11Prop112A_of_unit`) and E-24 (label system). Retyped from `S11Prop112` by ruling Q27(a). -/
  prop112 : ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales → Nonempty (S11.S11Prop112A p ε)
  /-- I09: SV-14.14's mixed-success event bound on rational annuli for the two conditional
  replicas of every source-model coupling (the second component of PR-SV-14's
  `I09SrcCouplingInputs'A`; the first, SV-14.2 for the limit metric, is `S14.src_SV13_16A`).
  Owner: **PR-SV-14** (SV-14.11–14.14). PR-SV-14 round 5 reduces it to `SrcMeshOpen`
  (`asm5_srcReplicaMixedBound_of_open`), but that bundle's `hind` asks exact independence of
  labels that all carry the common random pin `e^{-ξ h_1(0)}` (PR-SV-14 finding F13), which
  fails for nondegenerate labels; so the bound itself is kept here (see the report). -/
  srcReplicaMixedBound : ∀ [NeZero p.d] (ε : ℕ → Scale) (_ : Tendsto ε atTop smallScales)
    (I2 : S11.S11Prop112A p ε) (I8 : S11.S11Prop82 p ε) (C : S11.SrcCouplingA p ε I2 I8),
    S14.FullMixedEventBoundOn S14.RatDyadic
      (S15.replicaLaw (C.P.map C.noiseLim) (Interfaces.i09CloseKernelA C))
      (fun x => S14.LSCMetric.toFin (Interfaces.i09CloseCodeA C x.2.1))
      (fun x => S14.LSCMetric.toFin (Interfaces.i09CloseCodeA C x.2.2)) (fun _ => 1)
  /-- I11: SV-14.14's mixed-success event bound for every canonical pair, both orders. Owner:
  **PR-SV-14**. -/
  pairMixedBound : ASM5PairMixedBoundInput p
  /-- I11: locality of mixed success (sandwich form), both orders. Owner: **PR-SV-14 /
  INDEP-1**. -/
  pairMixedLocality : ASM5PairMixedLocalityInput p
  /-- I11: locality of Lemma 13.29's capped-witness and lower-crossing events, both orders.
  Owner: **PR-SV-13 / PR-SV-15 / PR-SV-11**. -/
  pairLabelLocality : ASM5PairLabelLocalityInput p
  /-- I11: Lemma 13.14's span envelope, length-capped (replaces the uncapped
  `I11SpanEnvelopeInput`). Owner: **PR-SV-15**. -/
  cappedSpan : ASM5CappedSpanField p
  /-- I11: Lemma 13.13's occupation for capped parents (replaces the uncapped
  `I11UniformOccupationInput`). Owner: **PR-SV-15**. -/
  cappedOccupation : ASM5CappedOccupationField p
  /-- I11: SV-18.23's predecessors for every canonical pair (replaces IF-11's scene data).
  Owner: **PR-SV-18**. -/
  pairPredecessors : ASM5PairPredecessorField p
  /-- Interface I15 (Theorem 13.46), no committed theorem. Owner: **PR-SV-21** (IF-15),
  SV-21.4–21.19. -/
  strongRigidity : StrongRigidityStatement p

/-- Theorem 1.2 in ASM-0's form from the fifth-round open inputs. -/
theorem sv01_21_theorem_1_2_open5A (p : Parameters) (hQ : 0 < Q p)
    (h : Theorem12OpenInputs5A p) : Theorem12Statement p := by
  have : NeZero p.d := ⟨by have := p.dimension; omega⟩
  have normalizer : NormalizerStatement p := Interfaces.i01_holds p
  have exponent : ExponentStatement p := Interfaces.i02_exponent p
  have estimates : UniformEstimates p := asm5_uniformEstimates p hQ h.convBernstein
  have xfer : Interfaces.XferS11InputsA p := asm5_xferS11InputsA p hQ h.convBernstein h.prop112
  have compactness : SubsequenceCompactness p :=
    S11.s11_subsequenceCompactnessA xfer.hQ xfer.I1 xfer.I2c
      (S11.pointMoment_of_internal xfer.I3) (fun ε hε => (xfer.I2 ε hε).some)
      (fun ε hε => (xfer.I8 ε hε).some)
  have determination : FieldDeterminationStatement p :=
    S14.i09_holds_src_bridged'A p xfer fun ε hε I2 I8 C =>
      ⟨S14.src_SV13_16A xfer estimates hε C, h.srcReplicaMixedBound ε hε I2 I8 C⟩
  have reconstruction : ReconstructionStatement p :=
    Interfaces.xfer_i10_holdsA xfer determination
  have canonicalRigidity : CanonicalRigidityStatement p :=
    asm5_i11_holdsA p xfer estimates h.pairMixedBound h.pairMixedLocality h.pairLabelLocality
      h.cappedSpan h.cappedOccupation h.pairPredecessors
  have covariance : ExactCovarianceStatement p := Interfaces.i12_holds_proved p
  have referenceLaw : ReferenceLawStatement p := Interfaces.xfer_i13_holdsA xfer
  obtain ⟨φ, C, _hφ, hC⟩ := compactness openScales3 openScales3_tendsto
  obtain ⟨D₀, hD₀Borel, hD₀graph⟩ := determination (openScales3 ∘ φ) C hC
  have hD₀ : Canonical p D₀ := ⟨hD₀Borel, openScales3 ∘ φ, C, hC, hD₀graph⟩
  obtain ⟨D, hD, hPre, _hVersion⟩ := reconstruction D₀ hD₀
  have hCov : ExactCovariance p D := covariance estimates canonicalRigidity D hD hPre
  have hStrong : Strong p D := ⟨hQ, hPre, hCov⟩
  have hLaw : ReferenceLawRegular D := referenceLaw D hD hPre hCov
  have hGood : Interfaces.I14OriginalSpaceGoodInput p :=
    Interfaces.I14OriginalSpaceGoodInput_holdsA xfer
  obtain ⟨hNorm, hcubeD⟩ := Interfaces.i14_normalized p hGood D hD hPre hCov
  obtain ⟨hConv, hRefConv⟩ := Interfaces.i14_convergence p compactness determination
    reconstruction canonicalRigidity hGood D hD hPre hNorm hLaw hcubeD
  have hRatios : RegularVariation p := Interfaces.i14_regular_variation p estimates D hPre hCov hConv
  have hUnique : UniqueStrong p D := h.strongRigidity D hD hStrong hNorm
  have hGeometry : Geometry p D := by
    refine Interfaces.i16_geometry_of_ae D ?_
      (Interfaces.I10DeterministicPointFinitenessInput_holdsA xfer D hD)
    filter_upwards [Interfaces.xfer_ae_isLengthA xfer hD,
      Interfaces.I13CanonicalBoundedBallsInput_holdsA xfer D hD,
      Interfaces.xfer_ae_localIntrinsicRationalDensityA xfer hD] with g h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hMedian : ∀ m : ℝ≥0∞,
      SupercriticalLQGUniqueness.IsMedian (HigherDimLQGMetric.normLGFLaw p.d) (reference D) m ↔
        m = 1 := by
    obtain ⟨m₀, hm₀, hm₀Unique⟩ := hLaw.2.2.2
    have hOne : (1 : ℝ≥0∞) = m₀ := hm₀Unique 1 hNorm
    intro m
    constructor
    · intro hm
      exact (hm₀Unique m hm).trans hOne.symm
    · rintro rfl
      exact hNorm
  exact ⟨normalizer, exponent, D, hStrong, hNorm, hConv, hRefConv,
    ⟨hLaw, hMedian⟩, hRatios, hUnique, hGeometry⟩

/-- SV-01.21: the conclusion of the frozen `STMTREC.theorem12`, verbatim, from its premise
`0 < upperExponent p` and the fifth-round open inputs. -/
theorem sv01_21_frozen_theorem12_open5A (p : Parameters)
    (hQ : 0 < STMTREC.upperExponent p) (h : Theorem12OpenInputs5A p) :
    ∃ q : Scale, STMTREC.upperExponent p = (q.1 : EReal) ∧
      Tendsto (fun ε : Scale => Real.log (Assembly.a p ε) / Real.log ε.1)
        Assembly.smallScales (𝓝 (1 - p.ξ.1 * q.1)) ∧
      (∀ r : Scale, Tendsto
        (fun ε : Scale => Assembly.a p (Assembly.mulScale r ε) / Assembly.a p ε)
        Assembly.smallScales (𝓝 (r.1 ^ (1 - p.ξ.1 * q.1)))) ∧
      ∃ D : Assembly.Rule p,
        STMTREC.IsStrongAssignment p q D ∧
        Assembly.Normalized D ∧
        Assembly.JointConvergence p D ∧
        Assembly.ReferenceConvergence p D ∧
        (AEMeasurable (Assembly.reference D) (HigherDimLQGMetric.normLGFLaw p.d) ∧
          (∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d,
            0 < Assembly.reference D h ∧ Assembly.reference D h < ∞) ∧
          (∀ t : ℝ≥0∞, HigherDimLQGMetric.normLGFLaw p.d
            {h | Assembly.reference D h = t} = 0) ∧
          ∀ m : ℝ≥0∞, SupercriticalLQGUniqueness.IsMedian
            (HigherDimLQGMetric.normLGFLaw p.d) (Assembly.reference D) m ↔ m = 1) ∧
        (∀ E : Assembly.Rule p, STMTREC.IsStrongAssignment p q E →
          (∃ c : ℝ, 0 < c ∧ Assembly.WeylEquivalent E D c) ∧
          (Assembly.Normalized E → Assembly.WeylEquivalent E D 1)) ∧
        ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (h : Ω → Distribution p.d), HigherDimLQGMetric.IsNormalizedLGF h P →
          (∀ᵐ ω ∂P, Assembly.OneCompleteGeodesicComponent (D (h ω)) ∧
            Assembly.BoundedSetsEuclideanBounded (D (h ω))) ∧
          ∀ (U : TopologicalSpace.Opens (Space p.d)),
            IsConnected (U : Set (Space p.d)) →
            ∀ (x y : Space p.d), x ∈ U → y ∈ U →
              ∀ᵐ ω ∂P, Assembly.internal (D (h ω)) U x y < ∞ := by
  have hQ' : 0 < Q p := by
    rw [frozen_upperExponent_eq] at hQ
    exact_mod_cast hQ
  exact sv01_21_frozen_theorem12 p hQ (sv01_21_theorem_1_2_open5A p hQ' h)

end PositiveQMetric.S01

