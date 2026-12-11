import PositiveQMetric.Assembly.Theorem12OfInterfaces
import PositiveQMetric.Interfaces.I01Normalizer
import PositiveQMetric.Interfaces.I02Exponent
import PositiveQMetric.Interfaces.I07Connectors
import PositiveQMetric.Interfaces.I12ExactCovariance
import PositiveQMetric.S01.Inputs
import PositiveQMetric.S01.Strong
import PositiveQMetric.S01.PointMedian

/-!
# The exponent limit and the assembly of Theorem 1.2

SV-01.20–SV-01.21; Theorem 1.2, paper text lines 144–170, with (1.6)–(1.9); the
completion on p. 98, lines 5146–5156.

* SV-01.20: `a_ε = ε^{1-ξQ+o(1)}` along all real `ε ↓ 0`, in both the ratio-limit and the
  little-o form. Proved from `Interfaces.i02_holds` (IF-02), whose only input is the named
  SV-02.12 comparison `Interfaces.I02ReferenceQuantileComparisonInput`. That route needs no
  `Q > 0` hypothesis, so the theorem below holds for every source parameter.
* SV-01.21: `Theorem12Statement p` (ASM-0's exact statement of every clause of Theorem 1.2,
  with one witness for all metric clauses), from `Assembly.theorem12_of_interfaces`. I01 is
  proved (`Interfaces.i01_holds`), I02, I07 and I12 are discharged by their conditional
  interface theorems, and the remaining interfaces are the named inputs of `S01/Inputs.lean`.
* The bridge `strong_iff_isStrongAssignment`: ASM-0's `Strong p D` is exactly SV-01.4's
  `IsStrongAssignment` at `(ξ, Q(ξ))` with `Q(ξ) > 0`; measurability into A.4's epigraph space
  is measurability for the induced Borel structure of `S01/Epigraph.lean`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.S01
open Assembly

/-- SV-01.20: the genuine exponent limit for the pinned convolution point median along all
positive real scales, and its equivalent form `a_ε = ε^{1 - ξ Q + o(1)}`. -/
theorem sv01_20_exponent_limit (p : Parameters)
    (referenceComparison : Interfaces.I02ReferenceQuantileComparisonInput p) :
    Tendsto (fun ε : Scale => Real.log (a p ε) / Real.log ε.1) smallScales
      (𝓝 (1 - p.ξ.1 * Q p)) ∧
    ∃ e : Scale → ℝ, Tendsto e smallScales (𝓝 0) ∧
      ∀ᶠ ε in smallScales, a p ε = ε.1 ^ (1 - p.ξ.1 * Q p + e ε) := by
  have hlim : Tendsto (fun ε : Scale => Real.log (a p ε) / Real.log ε.1) smallScales
      (𝓝 (1 - p.ξ.1 * Q p)) := Interfaces.i02_holds p referenceComparison
  refine ⟨hlim, fun ε => Real.log (a p ε) / Real.log ε.1 - (1 - p.ξ.1 * Q p), ?_, ?_⟩
  · simpa only [sub_self] using hlim.sub_const (1 - p.ξ.1 * Q p)
  · have hval : Tendsto (fun ε : Scale => ε.1) smallScales (𝓝 (0 : ℝ)) := tendsto_comap
    filter_upwards [hval.eventually (Iio_mem_nhds (zero_lt_one' ℝ))] with ε hε
    have hlog : Real.log ε.1 ≠ 0 := (Real.log_neg ε.2 hε).ne
    have hpos : 0 < a p ε := (Interfaces.i01_holds p).1 ε
    rw [add_sub_cancel, Real.rpow_def_of_pos ε.2, mul_div_cancel₀ _ hlog, Real.exp_log hpos]

/-- SV-01.21: Theorem 1.2 in full (ASM-0's `Theorem12Statement`), for `d ≥ 3`, `ξ > 0` and
`Q(ξ) > 0`, conditional only on the named inputs from later sections. -/
theorem sv01_21_theorem_1_2 (p : Parameters) (hQ : 0 < Q p)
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
    Theorem12Statement p :=
  theorem12_of_interfaces p hQ (Interfaces.i01_holds p)
    (Interfaces.i02_holds p referenceComparison) annularExponent pointMoments
    boundedComparison quantitativeOutput (Interfaces.i07_holds p hQ cappedCore)
    construction determination reconstruction canonicalRigidity
    (Interfaces.i12_holds p raw rawComparison rescalingCharacter translation)
    referenceLaw normalization strongRigidity geometry

/-- Measurability of a rule into `LSCMetric` (Borel structure induced from A.4's epigraph
topology) is measurability of its epigraph encoding. -/
theorem measurable_rule_iff_borelRule (p : Parameters) (D : Rule p) :
    Measurable D ↔ BorelRule D := by
  have hinst : (LSCMetric.instEpigraphMeasurableSpace : MeasurableSpace (LSCMetric (Space p.d))) =
      MeasurableSpace.comap LSCMetric.toEpigraph
        (borel (Appendix.EpigraphFun (Space p.d × Space p.d))) := borel_comap
  unfold BorelRule
  rw [measurable_iff_comap_le, measurable_iff_comap_le, hinst, MeasurableSpace.comap_comp]
  rfl

/-- ASM-0's `Strong` is SV-01.4's five-axiom predicate at `(ξ, Q(ξ))`, together with the
measurability field, when `Q(ξ) > 0`. -/
theorem strong_iff_isStrongAssignment (p : Parameters) (D : Rule p) :
    Strong p D ↔ IsStrongAssignment p.d p.ξ.1 (Q p) D := by
  constructor
  · rintro ⟨hQ, hPre, hCov⟩
    exact
      { xi_pos := p.ξ.2
        q_pos := hQ
        measurable := (measurable_rule_iff_borelRule p D).2 hPre.borel
        length := fun P _ g hg => hPre.length P g hg
        locality := fun P _ g hg U => hPre.locality P g hg U
        weyl := fun P _ g hg => hPre.weyl P g hg
        covariance := fun P _ g hg r hr z => hCov P g hg ⟨r, hr⟩ z
        continuum_finite := fun P _ g hg U hU K₁ K₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
          hPre.set_finite P g hg U hU K₁ K₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 }
  · intro h
    exact ⟨h.q_pos,
      { borel := (measurable_rule_iff_borelRule p D).1 h.measurable
        length := fun P _ g hg => h.length P g hg
        locality := fun P _ g hg U => h.locality P g hg U
        weyl := fun P _ g hg => h.weyl P g hg
        set_finite := fun P _ g hg U hU K₁ K₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
          h.continuum_finite P g hg U hU K₁ K₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 },
      fun P _ g hg r z => h.covariance P g hg r.1 r.2 z⟩

/-- SV-01.21 in S01's vocabulary: the same witness is an `IsStrongAssignment` at
`(ξ, Q(ξ))`, median-normalized, with the remaining clauses of `Theorem12Statement`. -/
theorem sv01_21_isStrongAssignment (p : Parameters) (h : Theorem12Statement p) :
    ∃ D : Rule p, IsStrongAssignment p.d p.ξ.1 (Q p) D ∧ Normalized D ∧
      JointConvergence p D ∧ ReferenceConvergence p D ∧ UniqueStrong p D ∧ Geometry p D := by
  obtain ⟨_, _, D, hS, hN, hJ, hR, _, _, hU, hG⟩ := h
  exact ⟨D, (strong_iff_isStrongAssignment p D).1 hS, hN, hJ, hR, hU, hG⟩

#print axioms sv01_20_exponent_limit
#print axioms sv01_21_theorem_1_2
#print axioms measurable_rule_iff_borelRule
#print axioms strong_iff_isStrongAssignment
#print axioms sv01_21_isStrongAssignment

end PositiveQMetric.S01
