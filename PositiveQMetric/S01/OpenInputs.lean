import PositiveQMetric.S01.FrozenBridge
import PositiveQMetric.Frozen.UpperExponent
import PositiveQMetric.Frozen.IsStrongAssignment
import PositiveQMetric.Interfaces.I02Reference
import PositiveQMetric.Interfaces.I03Pinned
import PositiveQMetric.Interfaces.I04Moments
import PositiveQMetric.Interfaces.I05BoundedComparison
import PositiveQMetric.Interfaces.I06QuantitativeOutput
import PositiveQMetric.Interfaces.I07Connectors
import PositiveQMetric.Interfaces.I08MetricConstruction
import PositiveQMetric.Interfaces.I10Reconstruction
import PositiveQMetric.Interfaces.I09FieldDetermination
import PositiveQMetric.Interfaces.I12ExactCovariance
import PositiveQMetric.Interfaces.I13ReferenceLaw

/-!
# SV-01.21: Theorem 1.2 from the inputs that are still open

SV-01.21; Theorem 1.2, paper text lines 144–170, completion p. 98, lines 5146–5156.

ASM-0's sixteen interfaces, with every interface that has a landed theorem supplied by it:
I01 `i01_holds` (proved), I02 `i02_exponent` (proved, commit b18a8ba78), I03
`i03_holds_of_prop62` (62597511c), I04 `i04_holds` (bb9c5d78b), I05 `i05_holds` (a34891ece, its
exponent premise by I02), I06 `i06_holds` (897ca3ba3), I07 `i07_holds`, I08 `i08_holds`
(925bb462a), I09 `i09_holds` (81e6fd589), I10 `i10_holds` (d9dfb5746, its I09 premise from
`i09_holds`), I12 `i12_holds`,
I13 `i13_holds` (26755fa5b; its bounded-balls input is derived by
`i13_boundedBalls_of_originalSpaceGood` from I09 and the I10 original-space input, and its
point-finiteness input is the I10 one, so I13 adds no field).
What remains is collected in `Theorem12OpenInputs p`: (a) the interface statements with no
landed theorem (I11, I14, I15, I16), and (b) the named inputs of the landed conditional
interfaces. Each field's docstring names its producer.

`sv01_21_frozen_theorem12_open` proves the conclusion of the frozen `STMTREC.theorem12`
(`PositiveQMetric/Frozen/Theorem12.lean`), with the frozen definitions `STMTREC.upperExponent`
and `STMTREC.IsStrongAssignment` themselves (definition modules, importable), from
`0 < upperExponent p` and `Theorem12OpenInputs p`.

The structure lives in `Type` only because the two I12 raw-profile inputs share a data
parameter `raw` (the canonical scale profile chosen by their producer); every other field is a
proposition.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.S01
open Assembly

/-- The inputs of Theorem 1.2 that no landed theorem supplies yet (state of commit 81e6fd589). -/
structure Theorem12OpenInputs (p : Parameters) where
  /-- I03 input. Producer: PR-SV-06, SV-06.16, Proposition 6.2 (`Qp > 0 ⇒ Qa = Qp`, sharp model),
  `s06_crossingExponent_eq_upperPointExponent`. -/
  annularPointExponent : Interfaces.S06AnnularPointExponentInput p
  /-- I04 input. Producer: PR-SV-04, SV-04.15 (point moments from limsup growth, (4.10)) with
  SV-04.4's fixed-quantile invariance. -/
  sharpPointMoments : Interfaces.I04SharpPointMomentsInput p
  /-- I04 input. Producer: SV-02.9 (pinning, kernel coupling) and SV-04.4 (equal upper point
  exponents with denominator `t log 2`). -/
  upperPointExponent : Interfaces.I04UpperPointExponentInput p
  /-- I04 input. Producer: SV-02.7 (bounded-variance sharp/convolution difference) and SV-02.9
  (cutoff-uniform pinned correction). -/
  regularization : Interfaces.I04RegularizationInput p
  /-- I05 input. Producer: PR-SV-10, SV-10.11 (uniform inverse crossing moment, stationary
  field, reference annulus). -/
  stationaryInverseCrossing : Interfaces.I05StationaryInverseCrossingInput p
  /-- I06 input. Producer: PR-SV-10, SV-10.8 (integer normalizer ratios) with the XR-F01
  bounded pinned/stationary comparison. -/
  integerNormalizerRatios : Interfaces.I06IntegerNormalizerRatiosInput p
  /-- I06 input. Producer: PR-SV-10, SV-10.9–10.10 (fractional bridge) with XR-F01. -/
  fractionalNormalizerBridge : Interfaces.I06FractionalNormalizerBridgeInput p
  /-- I06 input. Producer: PR-SV-10, SV-10.11 (inverse crossing moments of every order, pinned
  form) with the XR-F01 Hölder transfer and SV-04.1–04.3 shell adapter. -/
  inverseCrossingMoments : Interfaces.I06InverseCrossingMomentsInput p
  /-- I06 input. Producer: PR-SV-07, SV-07.7/07.14/07.15, and PR-SV-10, SV-10.12 (uniform
  endpoint moments and the Hölder-type bound (11.2)), with XR-F01. -/
  endpointMoments : Interfaces.I06EndpointMomentsInput p
  /-- I07 input. Producer: PR-SV-10, SV-10.14 (capped good depth, deterministic finite menu),
  using SV-10.11/10.13 and SV-08.13. -/
  cappedCore : Interfaces.I07CappedCoreInput p
  /-- I08 input. Producer: AP-A12 / F-0, SV-11.2 (continuity of test pairings on the field's
  Polish carrier, Lemma A.1). -/
  fieldRealization : Interfaces.I08FieldRealizationInput p
  /-- I08 input. Producer: SV-11.1/SV-11.3 (Proposition 11.2 success events and Lemma 2.9's
  density bound as used in Lemma 12.1), PR-SV-10/PR-SV-11. -/
  successBits : Interfaces.I08SuccessBitsInput p
  /-- I09 input. Producers: PR-SV-11 (SV-11.2, SV-11.10, SV-11.14–.16, SV-11.23: the enhanced
  extraction and its §12 geometry), PR-SV-12 (SV-12.4, SV-12.17: conditional products),
  PR-SV-14 (SV-14.19–.21, Corollary 13.9: conditional replicas), and the assembly lift. -/
  enhancedLimit : Interfaces.I09EnhancedLimitInput p
  /-- I10 input (with I09, gives I13's bounded balls). Producer: PR-SV-12, SV-12.18
  (Proposition 12.18, original-space convergence with the enhanced §12 conclusions). -/
  originalSpaceGood : Interfaces.I10OriginalSpaceGoodInput p
  /-- I10 and I13 input. Producer: PR-SV-12, SV-12.5 (Corollary 12.12, deterministic-point
  finiteness for every projected canonical rule). -/
  deterministicPointFiniteness : Interfaces.I10DeterministicPointFinitenessInput p
  /-- Interface I11, no landed theorem. Producer: IF-11 / PR-SV-18 (SV-18.13–.25, canonical
  part of Proposition 13.31). -/
  canonicalRigidity : CanonicalRigidityStatement p
  /-- Data shared by the two I12 raw-profile inputs: the raw scale profile `c_r` of each
  canonical rule, chosen by their producer (PR-SV-13/PR-SV-19). -/
  raw : Rule p → ℝ → ℝ
  /-- I12 input. Producer: PR-SV-13, SV-13.3 (raw ratio bound (13.2)). -/
  rawScaleComparison : Interfaces.I12RawScaleComparisonInput p raw
  /-- I12 input. Producer: PR-SV-19, SV-19.4 (rescaled assignment and its deterministic
  multiplicative character). -/
  rescalingCharacter : Interfaces.I12RescalingCharacterInput p raw
  /-- I12 input. Producer: PR-SV-19, SV-19.5's translation-covariance predecessor. -/
  translation : Interfaces.I12TranslationInput p
  /-- Interface I14, no landed theorem. Producer: IF-14 / PR-SV-19, SV-19.9–.12
  (Theorem 13.35, with Lemma 13.32). -/
  normalization : NormalizationStatement p
  /-- Interface I15, no landed theorem. Producer: IF-15 / PR-SV-21, SV-21.4–.19
  (Theorem 13.46). -/
  strongRigidity : StrongRigidityStatement p
  /-- Interface I16, no landed theorem. Producer: IF-16 / PR-SV-11, PR-SV-12 (Lemma 12.2,
  Proposition 12.7, Corollary 12.12). -/
  geometry : GeometryStatement p

/-- The frozen upper exponent is the real number `Q p`. -/
theorem frozen_upperExponent_eq (p : Parameters) :
    STMTREC.upperExponent p = ((Q p : ℝ) : EReal) :=
  frozenUpperExponentBody_eq p

/-- Theorem 1.2 in ASM-0's form from the open inputs. -/
theorem sv01_21_theorem_1_2_open (p : Parameters) (hQ : 0 < Q p)
    (h : Theorem12OpenInputs p) : Theorem12Statement p :=
  theorem12_of_interfaces p hQ (Interfaces.i01_holds p) (Interfaces.i02_exponent p)
    (Interfaces.i03_holds_of_prop62 p hQ h.annularPointExponent)
    (Interfaces.i04_holds p hQ h.sharpPointMoments h.upperPointExponent h.regularization)
    (Interfaces.i05_holds p hQ (Interfaces.i02_exponent p) h.stationaryInverseCrossing)
    (Interfaces.i06_holds p hQ h.integerNormalizerRatios h.fractionalNormalizerBridge
      h.inverseCrossingMoments h.endpointMoments)
    (Interfaces.i07_holds p hQ h.cappedCore)
    (Interfaces.i08_holds p hQ h.fieldRealization h.successBits)
    (Interfaces.i09_holds p h.enhancedLimit)
    (Interfaces.i10_holds p (Interfaces.i09_holds p h.enhancedLimit) h.originalSpaceGood
      h.deterministicPointFiniteness)
    h.canonicalRigidity
    (Interfaces.i12_holds p h.raw h.rawScaleComparison h.rescalingCharacter h.translation)
    (Interfaces.i13_holds p h.deterministicPointFiniteness
      (Interfaces.i13_boundedBalls_of_originalSpaceGood p (Interfaces.i09_holds p h.enhancedLimit)
        h.originalSpaceGood))
    h.normalization h.strongRigidity h.geometry

/-- SV-01.21: the conclusion of the frozen `STMTREC.theorem12`, verbatim, from its premise
`0 < upperExponent p` and the open inputs. -/
theorem sv01_21_frozen_theorem12_open (p : Parameters)
    (hQ : 0 < STMTREC.upperExponent p) (h : Theorem12OpenInputs p) :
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
  exact sv01_21_frozen_theorem12 p hQ (sv01_21_theorem_1_2_open p hQ' h)

#print axioms frozen_upperExponent_eq
#print axioms sv01_21_theorem_1_2_open
#print axioms sv01_21_frozen_theorem12_open

end PositiveQMetric.S01
