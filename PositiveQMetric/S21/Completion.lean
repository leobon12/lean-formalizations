import PositiveQMetric.S21.Uniqueness
import PositiveQMetric.S21.LocalTemplates
import PositiveQMetric.Assembly.Theorem12OfInterfaces
import PositiveQMetric.Interfaces.I01Normalizer

/-!
# SV-21.20: completion of Theorem 1.2

Paper p. 98, text lines 5146–5156 (completion of the proof of Theorem 1.2).
All clauses are assembled jointly for one canonical assignment, using the
kernel-checked conditional assembly `Assembly.theorem12_of_interfaces`:

* clause (1.9)/uniqueness among **all** strong assignments (interface I15) is
  supplied by this packet's `s21_strongRigidity` (SV-21.19), not assumed;
* the normalizer interface I01 is supplied by the landed unconditional
  `Interfaces.i01_holds`;
* the remaining interfaces I02–I14, I16 are the statements of the paper's
  other numbered results (exponent comparison/Theorem 10.3, Theorem 11.1,
  Proposition 12.3, Proposition 13.10, Propositions 12.11/12.16/12.18,
  Proposition 13.31, Proposition 13.33, Lemma 13.34, Theorem 13.35,
  Lemma 12.2/Proposition 12.7/Corollary 12.12) and enter as hypotheses, to be
  bridged by their producers. The same interface I13 (Lemma 13.34) is used for
  the median clause and for SV-21.19's normalization.

No new external theorem, computation or conclusion-shaped bundle is introduced;
the only SV-21-internal hypotheses are those of `s21_strongRigidity`
(SV-21.8 localization `hloc`, SV-21.5/.6/.9/.13/.17 suppression data `hsupp`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal

namespace PositiveQMetric

open Assembly in
/-- **SV-21.20 (Theorem 1.2, all clauses).** -/
theorem s21_theorem12 (p : Parameters) (hQ : 0 < Q p)
    (exponent : ExponentStatement p)
    (annularExponent : AnnularExponentStatement p)
    (pointMoments : PointMomentsStatement p)
    (boundedComparison : BoundedComparisonStatement p)
    (quantitativeOutput : QuantitativeOutputStatement p)
    (connectors : ConnectorsStatement p)
    (construction : MetricConstructionStatement p)
    (determination : FieldDeterminationStatement p)
    (reconstruction : ReconstructionStatement p)
    (canonicalRigidity : CanonicalRigidityStatement p)
    (covariance : ExactCovarianceStatement p)
    (referenceLaw : ReferenceLawStatement p)
    (normalization : NormalizationStatement p)
    (geometry : GeometryStatement p)
    (hcomparison : ∀ Ecan Dcomp : Rule p, Canonical p Ecan →
      Strong p Ecan → Strong p Dcomp →
      S21UpperComparisonInput (HigherDimLQGMetric.normLGFLaw p.d)
        (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric))
    {T : Type} [Countable T]
    (tmpl : Rule p → Rule p → ℝ → T → Set (Distribution p.d))
    (hloc : ∀ Ecan Dcomp : Rule p, Canonical p Ecan →
      Strong p Ecan → Strong p Dcomp → ∀ C : ℝ, 0 < C →
      (∀ᵐ g ∂HigherDimLQGMetric.normLGFLaw p.d, ∀ x y,
        (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y)) →
      (∀ c : ℝ, 0 < c → c < C → 0 < HigherDimLQGMetric.normLGFLaw p.d
        {g | ∃ x y, ENNReal.ofReal c * (Dcomp g).toExtMetric (x, y) <
          (Ecan g).toExtMetric (x, y)}) →
      S21DiscrepancyLocalization (HigherDimLQGMetric.normLGFLaw p.d)
        (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric) C (tmpl Ecan Dcomp C))
    (hsupp : ∀ Ecan Dcomp : Rule p, Canonical p Ecan →
      Strong p Ecan → Strong p Dcomp → ∀ C : ℝ, 0 < C →
      (∀ᵐ g ∂HigherDimLQGMetric.normLGFLaw p.d, ∀ x y,
        (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y)) →
      (∀ c : ℝ, 0 < c → c < C → 0 < HigherDimLQGMetric.normLGFLaw p.d
        {g | ∃ x y, ENNReal.ofReal c * (Dcomp g).toExtMetric (x, y) <
          (Ecan g).toExtMetric (x, y)}) →
      ∀ τ, 0 < HigherDimLQGMetric.normLGFLaw p.d (tmpl Ecan Dcomp C τ) →
        S21SuppressionData (HigherDimLQGMetric.normLGFLaw p.d)
          (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric) C) :
    Theorem12Statement p :=
  theorem12_of_interfaces p hQ (Interfaces.i01_holds p) exponent annularExponent
    pointMoments boundedComparison quantitativeOutput connectors construction determination
    reconstruction canonicalRigidity covariance referenceLaw normalization
    (s21_strongRigidity p referenceLaw hcomparison tmpl hloc hsupp) geometry

open Assembly in
/-- **SV-21.20 with SV-21.8's first paragraph discharged**: the same assembly
as `s21_theorem12`, with I15 supplied by `s21_strongRigidity_of_rational_density`
(localization proved from Proposition 12.7's rational density `hdens`); the
only SV-21-internal hypothesis left is `hsupp` for rational-pair templates. -/
theorem s21_theorem12_of_rational_density (p : Parameters) (hQ : 0 < Q p)
    (exponent : ExponentStatement p)
    (annularExponent : AnnularExponentStatement p)
    (pointMoments : PointMomentsStatement p)
    (boundedComparison : BoundedComparisonStatement p)
    (quantitativeOutput : QuantitativeOutputStatement p)
    (connectors : ConnectorsStatement p)
    (construction : MetricConstructionStatement p)
    (determination : FieldDeterminationStatement p)
    (reconstruction : ReconstructionStatement p)
    (canonicalRigidity : CanonicalRigidityStatement p)
    (covariance : ExactCovarianceStatement p)
    (referenceLaw : ReferenceLawStatement p)
    (normalization : NormalizationStatement p)
    (geometry : GeometryStatement p)
    (hcomparison : ∀ Ecan Dcomp : Rule p, Canonical p Ecan →
      Strong p Ecan → Strong p Dcomp →
      S21UpperComparisonInput (HigherDimLQGMetric.normLGFLaw p.d)
        (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric))
    (hdens : ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan →
      ∀ᵐ g ∂HigherDimLQGMetric.normLGFLaw p.d,
        LocalIntrinsicRationalDensityInput (Ecan g).toExtMetric)
    (hsupp : ∀ Ecan Dcomp : Rule p, Canonical p Ecan →
      Strong p Ecan → Strong p Dcomp → ∀ C : ℝ, 0 < C →
      (∀ᵐ g ∂HigherDimLQGMetric.normLGFLaw p.d, ∀ x y,
        (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y)) →
      (∀ c : ℝ, 0 < c → c < C → 0 < HigherDimLQGMetric.normLGFLaw p.d
        {g | ∃ x y, ENNReal.ofReal c * (Dcomp g).toExtMetric (x, y) <
          (Ecan g).toExtMetric (x, y)}) →
      ∀ τ, 0 < HigherDimLQGMetric.normLGFLaw p.d
          (s21RationalPairTemplate (fun g => (Dcomp g).toExtMetric)
            (fun g => (Ecan g).toExtMetric) C τ) →
        S21SuppressionData (HigherDimLQGMetric.normLGFLaw p.d)
          (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric) C) :
    Theorem12Statement p :=
  theorem12_of_interfaces p hQ (Interfaces.i01_holds p) exponent annularExponent
    pointMoments boundedComparison quantitativeOutput connectors construction determination
    reconstruction canonicalRigidity covariance referenceLaw normalization
    (s21_strongRigidity_of_rational_density p referenceLaw hcomparison hdens hsupp) geometry

open Assembly in
/-- **SV-21.20 with field-local templates**: the Theorem 1.2 assembly with I15
supplied by `s21_strongRigidity_of_local_templates`; the only SV-21-internal
hypothesis is `hsupp` for the field-local annular templates of SV-21.8. -/
theorem s21_theorem12_of_local_templates (p : Parameters) (hQ : 0 < Q p)
    (exponent : ExponentStatement p)
    (annularExponent : AnnularExponentStatement p)
    (pointMoments : PointMomentsStatement p)
    (boundedComparison : BoundedComparisonStatement p)
    (quantitativeOutput : QuantitativeOutputStatement p)
    (connectors : ConnectorsStatement p)
    (construction : MetricConstructionStatement p)
    (determination : FieldDeterminationStatement p)
    (reconstruction : ReconstructionStatement p)
    (canonicalRigidity : CanonicalRigidityStatement p)
    (covariance : ExactCovarianceStatement p)
    (referenceLaw : ReferenceLawStatement p)
    (normalization : NormalizationStatement p)
    (geometry : GeometryStatement p)
    (hcomparison : ∀ Ecan Dcomp : Rule p, Canonical p Ecan →
      Strong p Ecan → Strong p Dcomp →
      S21UpperComparisonInput (HigherDimLQGMetric.normLGFLaw p.d)
        (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric))
    (hdens : ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan →
      ∀ᵐ g ∂HigherDimLQGMetric.normLGFLaw p.d,
        LocalIntrinsicRationalDensityInput (Ecan g).toExtMetric)
    (hsupp : ∀ Ecan Dcomp : Rule p, Canonical p Ecan →
      Strong p Ecan → Strong p Dcomp → ∀ C : ℝ, 0 < C →
      (∀ᵐ g ∂HigherDimLQGMetric.normLGFLaw p.d, ∀ x y,
        (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y)) →
      (∀ c : ℝ, 0 < c → c < C → 0 < HigherDimLQGMetric.normLGFLaw p.d
        {g | ∃ x y, ENNReal.ofReal c * (Dcomp g).toExtMetric (x, y) <
          (Ecan g).toExtMetric (x, y)}) →
      ∀ τ, 0 < HigherDimLQGMetric.normLGFLaw p.d
          (s21LocalTemplateEvent (le_trans (by norm_num) p.dimension)
            (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric) C τ) →
        S21SuppressionData (HigherDimLQGMetric.normLGFLaw p.d)
          (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric) C) :
    Theorem12Statement p :=
  theorem12_of_interfaces p hQ (Interfaces.i01_holds p) exponent annularExponent
    pointMoments boundedComparison quantitativeOutput connectors construction determination
    reconstruction canonicalRigidity covariance referenceLaw normalization
    (s21_strongRigidity_of_local_templates p referenceLaw hcomparison hdens hsupp) geometry

end PositiveQMetric

#print axioms PositiveQMetric.s21_theorem12
#print axioms PositiveQMetric.s21_theorem12_of_rational_density
#print axioms PositiveQMetric.s21_theorem12_of_local_templates
