import PositiveQMetric.S01.Theorem12

/-!
# The approved frozen statements of (2.9) and Theorem 1.2, from SV-01.18 and SV-01.21

Ruling Q12 approved the statement surface `planning/drafts/STMT-REC/Frozen/`
(`PositiveQMetric.STMTREC.upperExponent`, `IsStrongAssignment`, `upperExponent_finite`,
`theorem12`). Those files are not part of this library's import graph (promotion is packet
FREEZE-1), so the two definitions are unfolded literally below:

* `STMTREC.upperExponent p` is
  `(p.ξ.1⁻¹ : ℝ) * (1 + limsup (fun ε => ((log (a p ε) / log (1/ε) : ℝ) : EReal)) smallScales)`;
* `STMTREC.IsStrongAssignment p q D` is
  `PreStrong p D ∧ (exact covariance (1.4) with the constant q.1)`.

`sv01_18_frozen_upperExponent_finite` proves the frozen `upperExponent_finite` body outright
(SV-01.18; its unique real value is `Assembly.Q p`). `sv01_21_frozen_theorem12` derives the
frozen `theorem12` conclusion, verbatim after unfolding, from `Theorem12Statement p` and
`0 < Q(ξ)`, and `sv01_21_frozen_theorem12_conditional` combines it with SV-01.21.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.S01
open Assembly

/-- The literal body of the frozen `STMTREC.upperExponent p`. -/
abbrev frozenUpperExponentBody (p : Parameters) : EReal :=
  (p.ξ.1⁻¹ : ℝ) * (1 + limsup
    (fun ε : Scale => ((Real.log (a p ε) / Real.log (1 / ε.1) : ℝ) : EReal)) smallScales)

/-- The frozen upper exponent is the real number `Q p`. -/
theorem frozenUpperExponentBody_eq (p : Parameters) :
    frozenUpperExponentBody p = ((Q p : ℝ) : EReal) := by
  have h := normalizerLogRatio_limsup_coe ⟨p.d, p.dimension⟩ p.ξ.1 p.ρ
  have hfilt : smallScales = smallScale := assembly_smallScales_eq
  unfold frozenUpperExponentBody
  rw [hfilt]
  change (p.ξ.1⁻¹ : ℝ) * (1 + limsup (fun ε => (normalizerLogRatio ⟨p.d, p.dimension⟩
    p.ξ.1 p.ρ ε : EReal)) smallScale) = _
  rw [h, assembly_Q_eq]
  change _ = (((1 / p.ξ.1) * (1 + Filter.limsup (normalizerLogRatio ⟨p.d, p.dimension⟩
    p.ξ.1 p.ρ) smallScale) : ℝ) : EReal)
  rw [one_div, EReal.coe_mul, EReal.coe_add, EReal.coe_one]

/-- SV-01.18 in the approved frozen form: `∃! q : ℝ, upperExponent p = q`. -/
theorem sv01_18_frozen_upperExponent_finite (p : Parameters) :
    ∃! q : ℝ, frozenUpperExponentBody p = (q : EReal) :=
  ⟨Q p, frozenUpperExponentBody_eq p, fun _ hq =>
    EReal.coe_injective (hq.symm.trans (frozenUpperExponentBody_eq p))⟩

/-- The literal body of the frozen `STMTREC.IsStrongAssignment p q D`. -/
abbrev FrozenStrong (p : Parameters) (q : Scale) (D : Rule p) : Prop :=
  PreStrong p D ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → Distribution p.d), HigherDimLQGMetric.IsLGFPlusCont g P →
      ∀ (r : Scale) (z : Space p.d), ∀ᵐ ω ∂P, ∀ x y,
        D (g ω) (r.1 • x + z, r.1 • y + z) =
          D (HigherDimLQGMetric.addConst (HigherDimLQGMetric.affineComp r.1 z (g ω))
            (q.1 * Real.log r.1)) (x, y)

/-- At `q = Q(ξ) > 0` the frozen strong predicate is ASM-0's `Strong`. -/
theorem frozenStrong_iff_strong (p : Parameters) (hQ : 0 < Q p) (D : Rule p) :
    FrozenStrong p ⟨Q p, hQ⟩ D ↔ Strong p D :=
  ⟨fun h => ⟨hQ, h.1, h.2⟩, fun h => ⟨h.2.1, h.2.2⟩⟩

/-- SV-01.21 in the approved frozen form: the exact conclusion of the frozen `theorem12`
(after unfolding its two definitions) follows from ASM-0's `Theorem12Statement`. -/
theorem sv01_21_frozen_theorem12 (p : Parameters) (hQ : 0 < frozenUpperExponentBody p)
    (hT : Theorem12Statement p) :
    ∃ q : Scale, frozenUpperExponentBody p = (q.1 : EReal) ∧
      Tendsto (fun ε : Scale => Real.log (a p ε) / Real.log ε.1)
        smallScales (𝓝 (1 - p.ξ.1 * q.1)) ∧
      (∀ r : Scale, Tendsto
        (fun ε : Scale => a p (mulScale r ε) / a p ε)
        smallScales (𝓝 (r.1 ^ (1 - p.ξ.1 * q.1)))) ∧
      ∃ D : Rule p,
        FrozenStrong p q D ∧
        Normalized D ∧
        JointConvergence p D ∧
        ReferenceConvergence p D ∧
        (AEMeasurable (reference D) (HigherDimLQGMetric.normLGFLaw p.d) ∧
          (∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d,
            0 < reference D h ∧ reference D h < ∞) ∧
          (∀ t : ℝ≥0∞, HigherDimLQGMetric.normLGFLaw p.d
            {h | reference D h = t} = 0) ∧
          ∀ m : ℝ≥0∞, SupercriticalLQGUniqueness.IsMedian
            (HigherDimLQGMetric.normLGFLaw p.d) (reference D) m ↔ m = 1) ∧
        (∀ E : Rule p, FrozenStrong p q E →
          (∃ c : ℝ, 0 < c ∧ WeylEquivalent E D c) ∧
          (Normalized E → WeylEquivalent E D 1)) ∧
        ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (h : Ω → Distribution p.d), HigherDimLQGMetric.IsNormalizedLGF h P →
          (∀ᵐ ω ∂P, OneCompleteGeodesicComponent (D (h ω)) ∧
            BoundedSetsEuclideanBounded (D (h ω))) ∧
          ∀ (U : TopologicalSpace.Opens (Space p.d)),
            IsConnected (U : Set (Space p.d)) →
            ∀ (x y : Space p.d), x ∈ U → y ∈ U →
              ∀ᵐ ω ∂P, internal (D (h ω)) U x y < ∞ := by
  have hQ' : 0 < Q p := by
    rw [frozenUpperExponentBody_eq] at hQ
    exact_mod_cast hQ
  obtain ⟨_, hExp, D, hS, hN, hJ, hR, ⟨hLaw, hMed⟩, hRV, hU, hG⟩ := hT
  refine ⟨⟨Q p, hQ'⟩, frozenUpperExponentBody_eq p, hExp, hRV, D,
    (frozenStrong_iff_strong p hQ' D).2 hS, hN, hJ, hR,
    ⟨hLaw.1, hLaw.2.1, hLaw.2.2.1, hMed⟩, fun E hE => hU E ((frozenStrong_iff_strong p hQ' E).1 hE),
    fun P _ h hh => hG P h hh⟩

/-- The frozen `theorem12` conclusion, conditional only on SV-01.21's named inputs. -/
theorem sv01_21_frozen_theorem12_conditional (p : Parameters)
    (hQ : 0 < frozenUpperExponentBody p)
    (referenceComparison : Interfaces.I02ReferenceQuantileComparisonInput p)
    (annularExponent : AnnularExponentInput p)
    (pointMoments : PointMomentsInput p)
    (boundedComparison : BoundedComparisonInput p)
    (quantitativeOutput : QuantitativeOutputInput p)
    (cappedCore : Interfaces.I07CappedCoreInput p)
    (construction : MetricConstructionInput p)
    (determination : FieldDeterminationInput p)
    (reconstruction : ReconstructionInput p)
    (canonicalRigidity : CanonicalRigidityInput p)
    (raw : Rule p → ℝ → ℝ)
    (rawComparison : Interfaces.I12RawScaleComparisonInput p raw)
    (rescalingCharacter : Interfaces.I12RescalingCharacterInput p raw)
    (translation : Interfaces.I12TranslationInput p)
    (referenceLaw : ReferenceLawInput p)
    (normalization : NormalizationInput p)
    (strongRigidity : StrongRigidityInput p)
    (geometry : GeometryInput p) :
    ∃ q : Scale, frozenUpperExponentBody p = (q.1 : EReal) ∧
      Tendsto (fun ε : Scale => Real.log (a p ε) / Real.log ε.1)
        smallScales (𝓝 (1 - p.ξ.1 * q.1)) ∧
      (∀ r : Scale, Tendsto
        (fun ε : Scale => a p (mulScale r ε) / a p ε)
        smallScales (𝓝 (r.1 ^ (1 - p.ξ.1 * q.1)))) ∧
      ∃ D : Rule p,
        FrozenStrong p q D ∧
        Normalized D ∧
        JointConvergence p D ∧
        ReferenceConvergence p D ∧
        (AEMeasurable (reference D) (HigherDimLQGMetric.normLGFLaw p.d) ∧
          (∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d,
            0 < reference D h ∧ reference D h < ∞) ∧
          (∀ t : ℝ≥0∞, HigherDimLQGMetric.normLGFLaw p.d
            {h | reference D h = t} = 0) ∧
          ∀ m : ℝ≥0∞, SupercriticalLQGUniqueness.IsMedian
            (HigherDimLQGMetric.normLGFLaw p.d) (reference D) m ↔ m = 1) ∧
        (∀ E : Rule p, FrozenStrong p q E →
          (∃ c : ℝ, 0 < c ∧ WeylEquivalent E D c) ∧
          (Normalized E → WeylEquivalent E D 1)) ∧
        ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (h : Ω → Distribution p.d), HigherDimLQGMetric.IsNormalizedLGF h P →
          (∀ᵐ ω ∂P, OneCompleteGeodesicComponent (D (h ω)) ∧
            BoundedSetsEuclideanBounded (D (h ω))) ∧
          ∀ (U : TopologicalSpace.Opens (Space p.d)),
            IsConnected (U : Set (Space p.d)) →
            ∀ (x y : Space p.d), x ∈ U → y ∈ U →
              ∀ᵐ ω ∂P, internal (D (h ω)) U x y < ∞ := by
  have hQ' : 0 < Q p := by
    rw [frozenUpperExponentBody_eq] at hQ
    exact_mod_cast hQ
  exact sv01_21_frozen_theorem12 p hQ
    (sv01_21_theorem_1_2 p hQ' referenceComparison annularExponent pointMoments
      boundedComparison quantitativeOutput cappedCore construction determination
      reconstruction canonicalRigidity raw rawComparison rescalingCharacter translation
      referenceLaw normalization strongRigidity geometry)

#print axioms frozenUpperExponentBody_eq
#print axioms sv01_18_frozen_upperExponent_finite
#print axioms frozenStrong_iff_strong
#print axioms sv01_21_frozen_theorem12
#print axioms sv01_21_frozen_theorem12_conditional

end PositiveQMetric.S01
