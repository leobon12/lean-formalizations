import PositiveQMetric.S01.OpenInputs3
import PositiveQMetric.Interfaces.I12Close
import PositiveQMetric.Interfaces.I06Close
import PositiveQMetric.Interfaces.I05Close
import PositiveQMetric.Interfaces.I14Close
import PositiveQMetric.Bridges.F0.CoordinateRealizationI03

/-!
# SV-01.21, fourth round: Theorem 1.2 from the inputs still open at commit 6aca5bac3

SV-01.21; Theorem 1.2, paper text lines 144–170, completion p. 98, lines 5146–5156.

Changes from `Theorem12OpenInputs3` (`S01/OpenInputs3.lean`, 15 fields):

* I12 is proved with no named input (`Interfaces.i12_holds_proved`, 8dac6bfa3): its four
  fields go (`rescaledWeakClass`, `uniformCrossingQuantile`, `translatedWeakClass`,
  `centeredCrossingQuantile`).
* I05 in IF-05's closed form `Interfaces.i05_holds_closed` (fa351bdc1): the field
  `I05StationaryInverseCrossingInput` (SV-10.11) is replaced by `Interfaces.I05Section10Input`
  (the §5 thin-shell tails and §10 normalizer comparisons it rests on).
* I06 in IF-06's closed form `Interfaces.i06_holds_closed` (fcc7c8cb3; the XR-F01
  stationary-to-pinned adapter is proved): the four pinned I06 fields are replaced by one
  bundle `Interfaces.I06Section10Input` (§10's own inputs and its outputs for the actual field).
* I14's own input `I14OriginalSpaceGoodInput` is proved from XFER-1's bundle
  (`Interfaces.I14OriginalSpaceGoodInput_holds`, a2663c0f5): its field goes.
* TRANS-1 (77720ca9c) proves the translation-law conjuncts of `I11CloseInputs` for every
  canonical pair (`tl_i11BufferedTranslationInput_both`); IF-11 has not yet committed a smaller
  bundle, so the field `I11CloseInputs` is kept unchanged (no parallel sub-bundle is defined).

The assembly is that of `sv01_21_theorem_1_2_open3` (compactness from XFER-1's bundle; I07 and
I08 not needed), with these providers substituted. §4 (ada0896e7) is proved and is already
reflected in I04 (`i04_holds_all`). I03 needs Proposition 6.2 (`i03_holds_of_prop62`), which
COORD-1 (6aca5bac3) now derives from two §4/§5 inputs once its coordinate-realization input is
discharged (`Bridges.s06_annularPointExponentInput_of_coord`); those two inputs replace the
Proposition 6.2 field.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.S01
open Assembly

/-- The inputs of Theorem 1.2 that no committed theorem supplies (state of commit 6aca5bac3). -/
structure Theorem12OpenInputs4 (p : Parameters) : Prop where
  /-- I03, via Proposition 6.2 (`Bridges.s06_annularPointExponentInput_of_coord`). Owners:
  PR-SV-04 (Lemma 4.5 / (4.10)–(4.11), the raw chain (4.12)) and PR-SV-05-B (the (2.14) tube
  bridge from E-21): point-moment maximum and simultaneous raw chain for the sharp model. -/
  sharpAttachment : S04S05SharpAttachmentInput p
  /-- I03, via Proposition 6.2. Owner: PR-SV-05-B (`lemma54_sharp`, SV-05.13: Lemma 5.4 in the
  source form for the `4d` slabs of SV-06.12). -/
  sharpLemma54 : S05SharpLemma54Input p
  /-- I05 input (closed form). Owners: PR-SV-05 (Lemma 5.2 thin-shell inverse-crossing tails) and
  PR-SV-10 (SV-10.8 integer comparison, SV-10.10 fractional bridge, for the actual stationary
  field at one high point level). -/
  i05Section10 : Interfaces.I05Section10Input p
  /-- I06 input (closed form). Owners: PR-SV-10 (SV-10.8, SV-10.10, SV-10.12 for the actual
  field), with §10's own inputs: E-21 (Lemma 2.5(1) at real depth) and PR-SV-05 (Lemma 5.2). -/
  i06Section10 : Interfaces.I06Section10Input p
  /-- XFER-1's bundle for compactness, I10, I11, I13, I14, I16: `0 < Q p` (Theorem 1.2's own premise)
  and the five §§8, 10–11 inputs of `S11.s11_lfpp_construction`. Owners: PR-SV-10
  (Theorem 11.1(1)–(3), Proposition 11.2) and PR-SV-08 / PR-SV-10 (Proposition 8.2). -/
  xfer : Interfaces.XferS11Inputs p
  /-- I09 input. Owner: PR-SV-15 / IF-09 (Proposition 13.10 on the SV-11.2 enhanced limit,
  SV-15.1–.6 with SV-12.18, retaining the white noise), with PR-SV-11 for the coupling. -/
  enhancedFieldDetermination : Interfaces.XferEnhancedFieldDeterminationInput p
  /-- I11 input (the per-pair inputs left after XFER-1). Owner: IF-11 / PR-SV-18 (SV-18.3–.23
  predecessors), collecting PR-SV-14 (SV-14.18), PR-SV-11 and PR-SV-15 (translation law, spans,
  occupation), PR-SV-13 (crossing quantile) and E-24 (Lemma 2.9 labels). -/
  canonicalRigidityRest : Interfaces.I11CloseInputs p
  /-- Interface I15, no committed theorem. Owner: IF-15 / PR-SV-21, SV-21.4–.19
  (Theorem 13.46). -/
  strongRigidity : StrongRigidityStatement p

/-- Theorem 1.2 in ASM-0's form from the fourth-round open inputs. -/
theorem sv01_21_theorem_1_2_open4 (p : Parameters) (hQ : 0 < Q p)
    (h : Theorem12OpenInputs4 p) : Theorem12Statement p := by
  have normalizer : NormalizerStatement p := Interfaces.i01_holds p
  have exponent : ExponentStatement p := Interfaces.i02_exponent p
  have estimates : UniformEstimates p :=
    Interfaces.i06_holds_closed p hQ h.i06Section10 normalizer exponent
      (Interfaces.i03_holds_of_prop62 p hQ
        (Bridges.s06_annularPointExponentInput_of_coord p h.sharpAttachment h.sharpLemma54))
      (Interfaces.i04_holds_all p)
      (Interfaces.i05_holds_closed p hQ exponent h.i05Section10)
  have compactness : SubsequenceCompactness p :=
    S11.s11_subsequenceCompactness h.xfer.hQ h.xfer.I1 h.xfer.I2c
      (S11.pointMoment_of_internal h.xfer.I3) (fun ε hε => (h.xfer.I2 ε hε).some)
      (fun ε hε => (h.xfer.I8 ε hε).some)
  have determination : FieldDeterminationStatement p :=
    Interfaces.xfer_i09_of_enhanced h.enhancedFieldDetermination
  have reconstruction : ReconstructionStatement p :=
    Interfaces.xfer_i10_holds h.xfer determination
  have canonicalRigidity : CanonicalRigidityStatement p :=
    Interfaces.i11_holds_close p h.xfer h.canonicalRigidityRest
  have covariance : ExactCovarianceStatement p := Interfaces.i12_holds_proved p
  have referenceLaw : ReferenceLawStatement p := Interfaces.xfer_i13_holds h.xfer
  obtain ⟨φ, C, _hφ, hC⟩ := compactness openScales3 openScales3_tendsto
  obtain ⟨D₀, hD₀Borel, hD₀graph⟩ := determination (openScales3 ∘ φ) C hC
  have hD₀ : Canonical p D₀ := ⟨hD₀Borel, openScales3 ∘ φ, C, hC, hD₀graph⟩
  obtain ⟨D, hD, hPre, _hVersion⟩ := reconstruction D₀ hD₀
  have hCov : ExactCovariance p D := covariance estimates canonicalRigidity D hD hPre
  have hStrong : Strong p D := ⟨hQ, hPre, hCov⟩
  have hLaw : ReferenceLawRegular D := referenceLaw D hD hPre hCov
  have hGood : Interfaces.I14OriginalSpaceGoodInput p :=
    Interfaces.I14OriginalSpaceGoodInput_holds h.xfer
  obtain ⟨hNorm, hcubeD⟩ := Interfaces.i14_normalized p hGood D hD hPre hCov
  obtain ⟨hConv, hRefConv⟩ := Interfaces.i14_convergence p compactness determination
    reconstruction canonicalRigidity hGood D hD hPre hNorm hLaw hcubeD
  have hRatios : RegularVariation p := Interfaces.i14_regular_variation p estimates D hPre hCov hConv
  have hUnique : UniqueStrong p D := h.strongRigidity D hD hStrong hNorm
  have hGeometry : Geometry p D := by
    refine Interfaces.i16_geometry_of_ae D ?_
      (Interfaces.I10DeterministicPointFinitenessInput_holds h.xfer D hD)
    filter_upwards [Interfaces.xfer_ae_isLength h.xfer hD,
      Interfaces.I13CanonicalBoundedBallsInput_holds h.xfer D hD,
      Interfaces.xfer_ae_localIntrinsicRationalDensity h.xfer hD] with g h1 h2 h3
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
`0 < upperExponent p` and the fourth-round open inputs. -/
theorem sv01_21_frozen_theorem12_open4 (p : Parameters)
    (hQ : 0 < STMTREC.upperExponent p) (h : Theorem12OpenInputs4 p) :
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
  exact sv01_21_frozen_theorem12 p hQ (sv01_21_theorem_1_2_open4 p hQ' h)

#print axioms sv01_21_theorem_1_2_open4
#print axioms sv01_21_frozen_theorem12_open4

end PositiveQMetric.S01
