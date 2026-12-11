import PositiveQMetric.S01.OpenInputs2
import PositiveQMetric.Interfaces.I04CloseConv
import PositiveQMetric.Interfaces.TransferAssembly
import PositiveQMetric.Interfaces.I11Close
import PositiveQMetric.S11.FieldPairingsAssembly
import PositiveQMetric.S19.Rescaling
import PositiveQMetric.S19.Translation

/-!
# SV-01.21, third round: Theorem 1.2 from the inputs still open at commit e4c2d7057

SV-01.21; Theorem 1.2, paper text lines 144–170, completion p. 98, lines 5146–5156.

Changes from `Theorem12OpenInputs2` (`S01/OpenInputs2.lean`, 18 fields):

* I04 is proved with no inputs (`Interfaces.i04_holds_all`, 038f8d64a): its three fields go.
* XFER-1's bundle `Interfaces.XferS11Inputs p` (the standing `0 < Q p` and the five §§8, 10–11
  inputs of the §§12.1–12.4 construction: Theorem 11.1(1)–(3), Proposition 11.2 and
  Proposition 8.2 along every cutoff sequence) is one field. From it:
  `SubsequenceCompactness p` (`S11.s11_subsequenceCompactness`, which is what I07 and I08 are
  used for in the assembly), I10 (`xfer_i10_holds`, with both I10 transfer inputs proved), I13
  (`xfer_i13_holds`), I16 (the body of `xfer_i16_holds`), and the Corollary 12.12 / geodesic part
  of I11 (`i11_holds_close`). So the fields `cappedCore` (I07), `successBits` (I08),
  `deterministicPointFiniteness` (I10/I13/I16) and `enhancedLimit` (I09/I14/I16) go.
* I09 is supplied by XFER-1's `xfer_i09_of_enhanced` from Proposition 13.10 on the enhanced
  limit, `Interfaces.XferEnhancedFieldDeterminationInput p` (one statement, owner PR-SV-15 /
  IF-09), which replaces the multi-owner `I09EnhancedLimitInput`.
* I11 is supplied by `i11_holds_close` from the bundle and `Interfaces.I11CloseInputs p`, which
  replaces the interface statement `CanonicalRigidityStatement p`.
* The two I12 inputs are supplied by PR-SV-19's committed producers (`s19_rescaling_character`,
  `s19_translation_input`, the latter with I11) from the four inputs they name, which replace
  them: Proposition 13.11's rescaled and translated weak classes (owner PR-SV-15) and SV-13.3's
  uniform and centered crossing quantiles for the canonical raw profile (owner PR-SV-13).

Because I07 and I08 are no longer needed, Theorem 1.2 is assembled here directly, in the same
order as `Assembly.theorem12_of_interfaces`, with the compactness taken from the bundle and the
I14 and I16 conclusions obtained from their landed lemmas (`i14_normalized`, `i14_convergence`,
`i14_regular_variation`; `i16_geometry_of_ae` with XFER-1's almost-sure geometry), whose
statements do not mention I07/I08. I15 (`Interfaces/I15*.lean`) is not committed, so
`StrongRigidityStatement p` stays a field.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.S01
open Assembly

/-- The inputs of Theorem 1.2 that no committed theorem supplies (state of commit e4c2d7057).
Each field is one named statement. -/
structure Theorem12OpenInputs3 (p : Parameters) : Prop where
  /-- I03 input. Owner: PR-SV-06, SV-06.16, Proposition 6.2 (`Qp > 0 ⇒ Qa = Qp`, sharp model). -/
  annularPointExponent : Interfaces.S06AnnularPointExponentInput p
  /-- I05 input. Owner: PR-SV-10, SV-10.11 (uniform inverse crossing moment, stationary field,
  reference annulus). The committed `i05_stationaryInverseCrossing_of_s10` reduces it to
  `I05Section10Input p` (§5/§10 results not yet instantiated for the actual field). -/
  stationaryInverseCrossing : Interfaces.I05StationaryInverseCrossingInput p
  /-- I06 input. Owner: PR-SV-10, SV-10.8 (integer normalizer ratios) with the XR-F01 bounded
  pinned/stationary comparison. -/
  integerNormalizerRatios : Interfaces.I06IntegerNormalizerRatiosInput p
  /-- I06 input. Owner: PR-SV-10, SV-10.9–10.10 (fractional bridge) with XR-F01. -/
  fractionalNormalizerBridge : Interfaces.I06FractionalNormalizerBridgeInput p
  /-- I06 input. Owner: PR-SV-10, SV-10.11 (inverse crossing moments of every order, pinned
  form) with the XR-F01 Hölder transfer and SV-04.1–04.3 shell adapter. -/
  inverseCrossingMoments : Interfaces.I06InverseCrossingMomentsInput p
  /-- I06 input. Owners: PR-SV-07 (SV-07.7/.14/.15) and PR-SV-10 (SV-10.12: uniform endpoint
  moments and the Hölder-type bound (11.2)), with XR-F01. -/
  endpointMoments : Interfaces.I06EndpointMomentsInput p
  /-- XFER-1's bundle for I08 (compactness), I10, I11, I13, I16: `0 < Q p` (Theorem 1.2's own
  premise) and the five §§8, 10–11 inputs of `S11.s11_lfpp_construction`. Owners: PR-SV-10
  (Theorem 11.1(1)–(3), Proposition 11.2) and PR-SV-08 / PR-SV-10 (Proposition 8.2). -/
  xfer : Interfaces.XferS11Inputs p
  /-- I09 input. Owner: PR-SV-15 / IF-09 (Proposition 13.10 on the SV-11.2 enhanced limit,
  SV-15.1–.6 with SV-12.18, retaining the white noise), with PR-SV-11 for the coupling. -/
  enhancedFieldDetermination : Interfaces.XferEnhancedFieldDeterminationInput p
  /-- I14 input. Owner: PR-SV-12, SV-12.18 on projected coupled limits (the subsequence and the
  normalizer `a_ε` retained). -/
  originalSpaceGood : Interfaces.I14OriginalSpaceGoodInput p
  /-- I11 input (the per-pair inputs left after XFER-1). Owner: IF-11 / PR-SV-18 (SV-18.3–.23
  predecessors), collecting PR-SV-14 (SV-14.18), PR-SV-11 and PR-SV-15 (translation law, spans,
  occupation), PR-SV-13 (crossing quantile) and E-24 (Lemma 2.9 labels). -/
  canonicalRigidityRest : Interfaces.I11CloseInputs p
  /-- I12 (rescaling), first input of `s19_rescaling_character`. Owner: PR-SV-15,
  Proposition 13.11 / SV-15.7–.9 applied to the LFPP coordinate change and the bounded
  normalizer ratios: the rescaled canonical assignment is a positive multiple of a canonical
  `PreStrong` rule. -/
  rescaledWeakClass : S19RescaledWeakClassInput p
  /-- I12 (rescaling), second input of `s19_rescaling_character`, at the canonical raw profile.
  Owner: PR-SV-13, SV-13.3 (uniform crossing quantiles, (13.1)–(13.2)). -/
  uniformCrossingQuantile : S19UniformCrossingQuantileInput p (S13.canonicalRaw p)
  /-- I12 (translation), first input of `s19_translation_input`. Owner: PR-SV-15,
  Proposition 13.11 applied to the LFPP translation identity: the recentred canonical
  assignment is a positive multiple of a canonical `PreStrong` rule. -/
  translatedWeakClass : S19TranslatedWeakClassInput p
  /-- I12 (translation), second input of `s19_translation_input`, at the canonical raw profile.
  Owner: PR-SV-13, SV-13.3 (crossing quantiles uniform in the center). -/
  centeredCrossingQuantile : S19CenteredCrossingQuantileInput p (S13.canonicalRaw p)
  /-- Interface I15, no committed theorem. Owner: IF-15 / PR-SV-21, SV-21.4–.19
  (Theorem 13.46). -/
  strongRigidity : StrongRigidityStatement p

/-- A concrete scale sequence tending to zero. -/
def openScales3 (n : ℕ) : Scale := ⟨1 / ((n : ℝ) + 1), div_pos zero_lt_one (by positivity)⟩

theorem openScales3_tendsto : Tendsto openScales3 atTop smallScales := by
  change Tendsto openScales3 atTop (Filter.comap Subtype.val (𝓝 (0 : ℝ)))
  exact tendsto_comap_iff.mpr tendsto_one_div_add_atTop_nhds_zero_nat

/-- Theorem 1.2 in ASM-0's form from the third-round open inputs. -/
theorem sv01_21_theorem_1_2_open3 (p : Parameters) (hQ : 0 < Q p)
    (h : Theorem12OpenInputs3 p) : Theorem12Statement p := by
  have normalizer : NormalizerStatement p := Interfaces.i01_holds p
  have exponent : ExponentStatement p := Interfaces.i02_exponent p
  have estimates : UniformEstimates p :=
    Interfaces.i06_holds p hQ h.integerNormalizerRatios h.fractionalNormalizerBridge
      h.inverseCrossingMoments h.endpointMoments normalizer exponent
      (Interfaces.i03_holds_of_prop62 p hQ h.annularPointExponent) (Interfaces.i04_holds_all p)
      (Interfaces.i05_holds p hQ exponent h.stationaryInverseCrossing)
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
  have covariance : ExactCovarianceStatement p :=
    Interfaces.i12_holds p (S13.canonicalRaw p) (S13.i12RawScaleComparisonInput_canonicalRaw p)
      (s19_rescaling_character p (S13.canonicalRaw p) h.rescaledWeakClass
        h.uniformCrossingQuantile)
      (s19_translation_input p (S13.canonicalRaw p) canonicalRigidity h.translatedWeakClass
        h.centeredCrossingQuantile)
  have referenceLaw : ReferenceLawStatement p := Interfaces.xfer_i13_holds h.xfer
  obtain ⟨φ, C, _hφ, hC⟩ := compactness openScales3 openScales3_tendsto
  obtain ⟨D₀, hD₀Borel, hD₀graph⟩ := determination (openScales3 ∘ φ) C hC
  have hD₀ : Canonical p D₀ := ⟨hD₀Borel, openScales3 ∘ φ, C, hC, hD₀graph⟩
  obtain ⟨D, hD, hPre, _hVersion⟩ := reconstruction D₀ hD₀
  have hCov : ExactCovariance p D := covariance estimates canonicalRigidity D hD hPre
  have hStrong : Strong p D := ⟨hQ, hPre, hCov⟩
  have hLaw : ReferenceLawRegular D := referenceLaw D hD hPre hCov
  obtain ⟨hNorm, hcubeD⟩ := Interfaces.i14_normalized p h.originalSpaceGood D hD hPre hCov
  obtain ⟨hConv, hRefConv⟩ := Interfaces.i14_convergence p compactness determination
    reconstruction canonicalRigidity h.originalSpaceGood D hD hPre hNorm hLaw hcubeD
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
`0 < upperExponent p` and the third-round open inputs. -/
theorem sv01_21_frozen_theorem12_open3 (p : Parameters)
    (hQ : 0 < STMTREC.upperExponent p) (h : Theorem12OpenInputs3 p) :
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
  exact sv01_21_frozen_theorem12 p hQ (sv01_21_theorem_1_2_open3 p hQ' h)

#print axioms sv01_21_theorem_1_2_open3
#print axioms sv01_21_frozen_theorem12_open3

end PositiveQMetric.S01
