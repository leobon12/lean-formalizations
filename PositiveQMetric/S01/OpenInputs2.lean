import PositiveQMetric.S01.OpenInputs
import PositiveQMetric.Interfaces.I08FieldModelInput
import PositiveQMetric.Interfaces.I14
import PositiveQMetric.Interfaces.I14Normalization
import PositiveQMetric.Interfaces.I16EnhancedTransfer
import PositiveQMetric.S13.BridgedProfile

/-!
# SV-01.21, second round: Theorem 1.2 from the inputs still open at commit 23a3412d9

SV-01.21; Theorem 1.2, paper text lines 144–170, completion p. 98, lines 5146–5156.

Compared with `Theorem12OpenInputs` (`S01/OpenInputs.lean`, 22 propositions and one datum),
the following are now supplied by landed theorems:

* `I08FieldRealizationInput` — Lemma A.1's field model, `Interfaces.i08FieldRealization`
  (3774d9725);
* the datum `raw` and `I12RawScaleComparisonInput` — taken as the canonical raw profile
  `S13.canonicalRaw p`, for which `S13.i12RawScaleComparisonInput_canonicalRaw` proves the raw
  ratio bound (80af16222); the I12 rescaling input is now stated for `canonicalRaw`;
* interface I14 — `Interfaces.i14_holds` (23a3412d9), whose inputs are already fields except
  `I14OriginalSpaceGoodInput`, which replaces the weaker `I10OriginalSpaceGoodInput`
  (`i14_originalSpaceGood_to_i10` recovers the latter for I10 and I13);
* interface I16 — `Interfaces.i16_holds_of_i09Input` (769be80c1), from the I09 enhanced-limit
  input and Corollary 12.12, both already fields.

Every remaining field is a proposition, so `Theorem12OpenInputs2 p : Prop`.
`sv01_21_frozen_theorem12_open2` proves the conclusion of the frozen `STMTREC.theorem12`,
verbatim, from `0 < upperExponent p` and `Theorem12OpenInputs2 p`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.S01
open Assembly

/-- The inputs of Theorem 1.2 that no landed theorem supplies (state of commit 23a3412d9). -/
structure Theorem12OpenInputs2 (p : Parameters) : Prop where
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
  /-- I07 and I14 input. Producer: PR-SV-10, SV-10.14 (capped good depth, deterministic finite
  menu), using SV-10.11/10.13 and SV-08.13. -/
  cappedCore : Interfaces.I07CappedCoreInput p
  /-- I08 and I14 input. Producer: SV-11.1/SV-11.3 (Proposition 11.2 success events and
  Lemma 2.9's density bound as used in Lemma 12.1), PR-SV-10/PR-SV-11. -/
  successBits : Interfaces.I08SuccessBitsInput p
  /-- I09, I14 and I16 input. Producers: PR-SV-11 (SV-11.2, SV-11.10, SV-11.14–.16, SV-11.23:
  the enhanced extraction and its §12 geometry), PR-SV-12 (SV-12.4, SV-12.17: conditional
  products), PR-SV-14 (SV-14.19–.21, Corollary 13.9: conditional replicas), and the assembly
  lift. -/
  enhancedLimit : Interfaces.I09EnhancedLimitInput p
  /-- I14 input (gives I10's original-space input and, with I09, I13's bounded balls).
  Producer: PR-SV-12, SV-12.18 on projected coupled limits
  (`exists_originalSpace_good_event_of_noise_graph`) with PR-SV-11 / PR-SV-15 and the
  assembly note-7 transfer. -/
  originalSpaceGood : Interfaces.I14OriginalSpaceGoodInput p
  /-- I10, I13, I14 and I16 input. Producer: PR-SV-12, SV-12.5 (Corollary 12.12,
  deterministic-point finiteness for every projected canonical rule). -/
  deterministicPointFiniteness : Interfaces.I10DeterministicPointFinitenessInput p
  /-- Interface I11, no landed theorem. Producer: IF-11 / PR-SV-18 (SV-18.13–.25, canonical
  part of Proposition 13.31). -/
  canonicalRigidity : CanonicalRigidityStatement p
  /-- I12 input, for the canonical raw profile. Producer: PR-SV-19, SV-19.4 (rescaled
  assignment and its deterministic multiplicative character); the landed
  `s19_rescaling_character` reduces it to `S19RescaledWeakClassInput p` and
  `S19UniformCrossingQuantileInput p (S13.canonicalRaw p)`, both still open. -/
  rescalingCharacter : Interfaces.I12RescalingCharacterInput p (S13.canonicalRaw p)
  /-- I12 input. Producer: PR-SV-19, SV-19.5's translation-covariance predecessor. -/
  translation : Interfaces.I12TranslationInput p
  /-- Interface I15, no landed theorem. Producer: IF-15 / PR-SV-21, SV-21.4–.19
  (Theorem 13.46). -/
  strongRigidity : StrongRigidityStatement p

/-- Theorem 1.2 in ASM-0's form from the second-round open inputs. -/
theorem sv01_21_theorem_1_2_open2 (p : Parameters) (hQ : 0 < Q p)
    (h : Theorem12OpenInputs2 p) : Theorem12Statement p :=
  have hI09 : FieldDeterminationStatement p := Interfaces.i09_holds p h.enhancedLimit
  have hI10orig : Interfaces.I10OriginalSpaceGoodInput p :=
    Interfaces.i14_originalSpaceGood_to_i10 p h.originalSpaceGood
  theorem12_of_interfaces p hQ (Interfaces.i01_holds p) (Interfaces.i02_exponent p)
    (Interfaces.i03_holds_of_prop62 p hQ h.annularPointExponent)
    (Interfaces.i04_holds p hQ h.sharpPointMoments h.upperPointExponent h.regularization)
    (Interfaces.i05_holds p hQ (Interfaces.i02_exponent p) h.stationaryInverseCrossing)
    (Interfaces.i06_holds p hQ h.integerNormalizerRatios h.fractionalNormalizerBridge
      h.inverseCrossingMoments h.endpointMoments)
    (Interfaces.i07_holds p hQ h.cappedCore)
    (Interfaces.i08_holds_of_successBits p hQ h.successBits)
    hI09
    (Interfaces.i10_holds p hI09 hI10orig h.deterministicPointFiniteness)
    h.canonicalRigidity
    (Interfaces.i12_holds p (S13.canonicalRaw p) (S13.i12RawScaleComparisonInput_canonicalRaw p)
      h.rescalingCharacter h.translation)
    (Interfaces.i13_holds p h.deterministicPointFiniteness
      (Interfaces.i13_boundedBalls_of_originalSpaceGood p hI09 hI10orig))
    (Interfaces.i14_holds p hQ h.originalSpaceGood h.cappedCore (Interfaces.i08FieldRealization p)
      h.successBits h.enhancedLimit h.deterministicPointFiniteness)
    h.strongRigidity
    (Interfaces.i16_holds_of_i09Input p h.enhancedLimit h.deterministicPointFiniteness)

/-- SV-01.21: the conclusion of the frozen `STMTREC.theorem12`, verbatim, from its premise
`0 < upperExponent p` and the second-round open inputs. -/
theorem sv01_21_frozen_theorem12_open2 (p : Parameters)
    (hQ : 0 < STMTREC.upperExponent p) (h : Theorem12OpenInputs2 p) :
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
  exact sv01_21_frozen_theorem12 p hQ (sv01_21_theorem_1_2_open2 p hQ' h)

#print axioms sv01_21_theorem_1_2_open2
#print axioms sv01_21_frozen_theorem12_open2

end PositiveQMetric.S01
