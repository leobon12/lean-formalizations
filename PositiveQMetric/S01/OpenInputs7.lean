import PositiveQMetric.S01.Asm7SpanC
import PositiveQMetric.S12.T12LSWrap
import PositiveQMetric.S21.T131M
import PositiveQMetric.S21.T21R5R
import PositiveQMetric.Interfaces.I15S21Window
import PositiveQMetric.S10.LimitStdCore

/-!
# ASM-7: Theorem 1.2's exact open list after the 12-11 repairs (recount 7)

Starting point: `Theorem12OpenInputs6` (`S01/OpenInputs6.lean`, 4a010c147), eight fields. Committed
theorems since then supply or replace six of them:

* `unitWindow` (I15's R7, `d ≥ 4`): **dropped** — `Interfaces.i15w_asm6_strongRigidity` (T21-R7W,
  528916a24) proves I15 from the bundle, `UniformEstimates`, `coreMoments` and `transferCount`
  alone (the unit-ratio window `S21UnitRatioWindow` is proved in every dimension).
* `cappedOccupation`: **dropped** — `T12LS.t12ls_cappedOccupationField` (a233949e7) from fields
  `convBernstein` and `stdCapped`.
* `cappedSpan`: **retyped to the clearance form and dropped** — the I11 consumer is restated with
  S15's `S18CappedSpanEnvelopeInput` (`asm7_i11_holdsA`, `S01/Asm7SpanC.lean`, FABLE-D4 / T15-CONV's
  recipe), and `T15ConvCappedSpanFieldC p` is `t15conv_cappedSpanFieldC` (99ea84083) from the
  bundle and `T15ConvCoreMomentsField p`, which becomes the field `annulusCoreMoments`.
* `stdCapped`: **replaced** by `pinnedCore` (`∀ b, S10IntPinnedCore p (s10fA p.d b)`) through
  `S11.s10f_stdCappedInput_of_pinnedCore` (70293ec46) and `UniformEstimates` (from
  `convBernstein`).
* `coreMoments` (`T21R4Input p`): **replaced** by `prelimitCoreMoments`
  (`T131MPrelimitCoreMoments p`) through `t131m_t21r4Input_of_prelimit` (c65d21302).
* `transferCount` and `pairPredecessors`: **kept** in their consumer forms. The committed routes
  go through bundles that are not usable as typed: `T21R5InputR`'s step conjunct `hmap` cannot be
  reached along the paper's route (T21-R5c, uncommitted; the merged repair is uncommitted), and
  `S18UniformCoreAttachmentInput` is false at the collar contact classes
  (`s18_collarAttachment_false`, 79c897b46, ruling Q32).

`Theorem12OpenInputs7` has the six remaining named inputs; `sv01_21_frozen_theorem12_open7` is the
frozen `STMTREC.theorem12` conclusion, verbatim, from `0 < STMTREC.upperExponent p` and them.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.S01

open Assembly Interfaces S11

/-- **Theorem 1.2 from the A-form transfer bundle, I06, I11 and I15.** The body of
`sv01_21_theorem_1_2_open5A` with `xfer`, `UniformEstimates` and the rows I11
(`CanonicalRigidityStatement`) and I15 (`StrongRigidityStatement`) as hypotheses; I09's replica
bound is discharged by `S14.s10l_asm5_srcReplicaMixedBoundG_fullA6` (as in ASM-6). -/
theorem asm7_theorem_1_2_of_rows (p : Parameters) (hQ : 0 < Q p) (estimates : UniformEstimates p)
    (xfer : Interfaces.XferS11InputsA p) (canonicalRigidity : CanonicalRigidityStatement p)
    (strongRigidity : StrongRigidityStatement p) : Theorem12Statement p := by
  have : NeZero p.d := ⟨by have := p.dimension; omega⟩
  have normalizer : NormalizerStatement p := Interfaces.i01_holds p
  have exponent : ExponentStatement p := Interfaces.i02_exponent p
  have compactness : SubsequenceCompactness p :=
    S11.s11_subsequenceCompactnessA xfer.hQ xfer.I1 xfer.I2c
      (S11.pointMoment_of_internal xfer.I3) (fun ε hε => (xfer.I2 ε hε).some)
      (fun ε hε => (xfer.I8 ε hε).some)
  have determination : FieldDeterminationStatement p :=
    S14.i09_holds_src_bridged'A p xfer fun ε hε I2 I8 C =>
      ⟨S14.src_SV13_16A xfer estimates hε C,
        S14.s10l_asm5_srcReplicaMixedBoundG_fullA6 p xfer estimates ε hε I2 I8 C⟩
  have reconstruction : ReconstructionStatement p :=
    Interfaces.xfer_i10_holdsA xfer determination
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
  have hUnique : UniqueStrong p D := strongRigidity D hD hStrong hNorm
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

/-- **Recount 7: the named inputs still open for Theorem 1.2** (from `Theorem12OpenInputs6`:
`unitWindow`, `cappedOccupation` and `cappedSpan` discharged, `stdCapped` and `coreMoments`
replaced by the inputs of their committed reductions, the clearance form's core moments added). -/
structure Theorem12OpenInputs7 (p : Parameters) : Prop where
  /-- I05, I06 and `XferS11InputsA`'s Theorem 11.1(1)–(3): Proposition 9.3 / (9.8) for the
  convolution objective on deterministic menu families. Owner: **PR-SV-09** (§9;
  `s09_conv_networkBernsteinInput_split`, one block-data hypothesis left; round-7 files
  `S09/R7*.lean` uncommitted). Unchanged from `Theorem12OpenInputs6`. -/
  convBernstein : S10yConvBernsteinInputs p
  /-- Replaces `stdCapped` (`S11StdCappedInput p`, via
  `S11.s10f_stdCappedInput_of_pinnedCore` and `UniformEstimates`): SV-10.14's core part for the
  pinned field at integer cutoffs on the two fixed annuli `(71/25, 3)` and `(4, 17/4)` —
  §8's Proposition 8.2 in vertex form (deterministic finite eligible set chosen before the
  cutoff, mass in units `a_{2^{-N}}`, arm attachments), no crossing clause; weaker than I07's
  own input (`s10f_pinnedCore_of_i07c`). Owner: **PR-SV-10 with §8 (PR-SV-08)** (PR-SV-10
  round 7: trace-to-vertex and stationary-to-fine remain). -/
  pinnedCore : ∀ b : Bool, S10IntPinnedCore p (s10fA p.d b)
  /-- Replaces `cappedSpan` (retyped to the clearance form `T15ConvCappedSpanFieldC p`, which
  `t15conv_cappedSpanFieldC` proves from the bundle and this field): (13.1)'s moment clause for
  the annulus-box cores `annulusBox(x, r, 64r)` of every canonical `PreStrong` rule `D`,
  normalized by a rescaling profile of a canonical `PreStrong` rule `E` — PR-SV-15's
  `S15.AnnulusCoreMomentsInput`, uniform in radius and centre. Owner: **§10 / SV-13.2
  (PR-SV-10), consumer PR-SV-15** (T15-CONV). -/
  annulusCoreMoments : T15ConvCoreMomentsField p
  /-- I11: SV-18.23's predecessors for every canonical pair, at span caps `≥ A₀` and levels
  `≤ p₀`. Kept as typed: `s18_asm5PairPredecessorField_of_menus` holds only vacuously
  (`s18_collarAttachment_false`, ruling Q32) and `…_of_meshMenus` forces singular-free collar
  spheres (`s18_collarMeshMenuInput_singular_null`). Owner: **PR-SV-18** (path-contact
  restatement, PR-SV-18-c7). -/
  pairPredecessors : ASM5PairPredecessorField p
  /-- Replaces `coreMoments` (`T21R4Input p`, via `t131m_t21r4Input_of_prelimit` and the
  bundle): (13.1)'s moments for the buffered prelimit cores of the normalized LFPP metrics on the
  clipped unit annuli `K_{z,R}` (`8R ≥ 63`), for all large buffer indices and small cutoffs —
  Proposition 8.2 in clipped form. Owner: **§8 (PR-SV-08) with §10** (T13-1M: dominate by finitely
  many rational orthant-clipped middle-band templates, T21-R4's repair). -/
  prelimitCoreMoments : T131MPrelimitCoreMoments p
  /-- I15's R5, per positive-probability template (unchanged from `Theorem12OpenInputs6`):
  `S21TransferCountData` at some cap above any threshold and level below any bound, given
  SV-21.3's canonical slack density there. Committed reduction: `t21r5r_asm6TransferCountField`
  from `T21R5InputFieldR` (T21-R5R) — not substituted, because `T21R5InputR`'s step conjunct
  `hmap` (on `S21VisitedBinData`, without the near-maximality (13.25)) is not reachable along the
  paper's route (T21-R5c, uncommitted; the merged R5R + R5c bundle is not written yet). Owner:
  **PR-SV-21 / T21-R5** (R5R + R5c merge; working labels from T18-WL's `t18wl_denseWorking`). -/
  transferCount : Asm6TransferCountField p

/-- The A-form transfer bundle from fields `convBernstein` and `pinnedCore`. -/
theorem Theorem12OpenInputs7.xfer {p : Parameters} (hQ : 0 < Q p) (h : Theorem12OpenInputs7 p) :
    XferS11InputsA p :=
  asm6_xferS11InputsA p hQ h.convBernstein
    (s10f_stdCappedInput_of_pinnedCore p (asm5_uniformEstimates p hQ h.convBernstein)
      h.pinnedCore)

/-- **I11 (`CanonicalRigidityStatement`) from `Theorem12OpenInputs7`**: fields 4–6 of
`Theorem12OpenInputs5B` as in ASM-6, the clearance span envelope from
`t15conv_cappedSpanFieldC`, the capped occupation from T12-LS, the predecessors from the field. -/
theorem Theorem12OpenInputs7.canonicalRigidity {p : Parameters} (hQ : 0 < Q p)
    (h : Theorem12OpenInputs7 p) : CanonicalRigidityStatement p := by
  have : NeZero p.d := ⟨by have := p.dimension; omega⟩
  have est : UniformEstimates p := asm5_uniformEstimates p hQ h.convBernstein
  have hs : S11StdCappedInput p := s10f_stdCappedInput_of_pinnedCore p est h.pinnedCore
  have xfer : XferS11InputsA p := asm6_xferS11InputsA p hQ h.convBernstein hs
  exact asm7_i11_holdsA p xfer est
    (S14.asm5_pairMixedBound_of_srcAG p xfer (S14.s10l_pairSrcInputsG_bothA6 xfer est))
    (Bridges.asm5_pairMixedLocality_of_xferA p xfer)
    (e24_asm5PairLabelLocality_bb p (I13CanonicalBoundedBallsInput_holdsA xfer))
    (t15conv_cappedSpanFieldC p xfer h.annulusCoreMoments)
    (T12LS.t12ls_cappedOccupationField p hQ h.convBernstein hs)
    h.pairPredecessors

/-- **I15 (`StrongRigidityStatement`) from `Theorem12OpenInputs7`**: T21-R7W's route
(`i15w_asm6_strongRigidity`, no unit-window input), R4 from T13-1M's prelimit reduction. -/
theorem Theorem12OpenInputs7.strongRigidity {p : Parameters} (hQ : 0 < Q p)
    (h : Theorem12OpenInputs7 p) : StrongRigidityStatement p :=
  i15w_asm6_strongRigidity p (h.xfer hQ) (asm5_uniformEstimates p hQ h.convBernstein)
    (t131m_t21r4Input_of_prelimit p (h.xfer hQ) h.prelimitCoreMoments) h.transferCount

/-- Theorem 1.2 in ASM-0's form from `Theorem12OpenInputs7`. -/
theorem sv01_21_theorem_1_2_open7 (p : Parameters) (hQ : 0 < Q p)
    (h : Theorem12OpenInputs7 p) : Theorem12Statement p :=
  asm7_theorem_1_2_of_rows p hQ (asm5_uniformEstimates p hQ h.convBernstein) (h.xfer hQ)
    (h.canonicalRigidity hQ) (h.strongRigidity hQ)

/-- SV-01.21: the conclusion of the frozen `STMTREC.theorem12`, verbatim, from its premise
`0 < upperExponent p` and `Theorem12OpenInputs7`. -/
theorem sv01_21_frozen_theorem12_open7 (p : Parameters)
    (hQ : 0 < STMTREC.upperExponent p) (h : Theorem12OpenInputs7 p) :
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
  exact sv01_21_frozen_theorem12 p hQ (sv01_21_theorem_1_2_open7 p hQ' h)

/-- What recount 7 gives back of `Theorem12OpenInputs6`'s fields: `stdCapped`,
`cappedOccupation`, `coreMoments`, and `cappedSpan` in the clearance form. S01's form of
`cappedSpan` would also need T15-CONV's boundary remainder `T15ConvBoundarySpanField`, which
neither the paper nor S15 has; `unitWindow` is no longer consumed. -/
theorem Theorem12OpenInputs7.open6Fields {p : Parameters} (hQ : 0 < Q p)
    (h : Theorem12OpenInputs7 p) :
    S11StdCappedInput p ∧ ASM5CappedOccupationField p ∧ T21R4Input p ∧
      T15ConvCappedSpanFieldC p := by
  have est : UniformEstimates p := asm5_uniformEstimates p hQ h.convBernstein
  have hs : S11StdCappedInput p := s10f_stdCappedInput_of_pinnedCore p est h.pinnedCore
  exact ⟨hs, T12LS.t12ls_cappedOccupationField p hQ h.convBernstein hs,
    t131m_t21r4Input_of_prelimit p (h.xfer hQ) h.prelimitCoreMoments,
    t15conv_cappedSpanFieldC p (h.xfer hQ) h.annulusCoreMoments⟩

end PositiveQMetric.S01

#print axioms PositiveQMetric.S01.asm7_theorem_1_2_of_rows
#print axioms PositiveQMetric.S01.Theorem12OpenInputs7.xfer
#print axioms PositiveQMetric.S01.Theorem12OpenInputs7.canonicalRigidity
#print axioms PositiveQMetric.S01.Theorem12OpenInputs7.strongRigidity
#print axioms PositiveQMetric.S01.Theorem12OpenInputs7.open6Fields
#print axioms PositiveQMetric.S01.sv01_21_theorem_1_2_open7
#print axioms PositiveQMetric.S01.sv01_21_frozen_theorem12_open7
