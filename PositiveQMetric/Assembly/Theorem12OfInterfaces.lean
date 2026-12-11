import PositiveQMetric.Assembly.Interfaces

/-!
# Kernel-checked conditional assembly of Theorem 1.2

This theorem proves only that the sixteen stated interfaces suffice. It does not
supply any of them. The actual intermediate witness is shared through construction,
field determination, Borel reconstruction, covariance, normalization and geometry.
Source: completion of Theorem 1.2, paper p.98, text lines 5146–5156.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.Assembly

/-- A concrete sequence in the source scale carrier. -/
private def assemblyScales (n : ℕ) : Scale :=
  ⟨1 / ((n : ℝ) + 1), div_pos zero_lt_one (by positivity)⟩

private theorem assemblyScales_tendsto : Tendsto assemblyScales atTop smallScales := by
  change Tendsto assemblyScales atTop (Filter.comap Subtype.val (𝓝 (0 : ℝ)))
  exact tendsto_comap_iff.mpr tendsto_one_div_add_atTop_nhds_zero_nat

/-- Conditional assembly: no conclusion-shaped extra hypothesis or unstated
choice of a metric is needed beyond the sixteen explicit source interfaces. -/
theorem theorem12_of_interfaces (p : Parameters) (hQ : 0 < Q p)
    (normalizer : NormalizerStatement p)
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
    (strongRigidity : StrongRigidityStatement p)
    (geometry : GeometryStatement p) : Theorem12Statement p := by
  have estimates : UniformEstimates p :=
    quantitativeOutput normalizer exponent annularExponent pointMoments boundedComparison
  have core : ConnectorEstimates p := connectors estimates
  have compactness : SubsequenceCompactness p := construction normalizer estimates core
  obtain ⟨φ, C, _hφ, hC⟩ := compactness assemblyScales assemblyScales_tendsto
  obtain ⟨D₀, hD₀Borel, hD₀graph⟩ := determination (assemblyScales ∘ φ) C hC
  have hD₀ : Canonical p D₀ := ⟨hD₀Borel, assemblyScales ∘ φ, C, hC, hD₀graph⟩
  obtain ⟨D, hD, hPre, _hVersion⟩ := reconstruction D₀ hD₀
  have hCov : ExactCovariance p D := covariance estimates canonicalRigidity D hD hPre
  have hStrong : Strong p D := ⟨hQ, hPre, hCov⟩
  have hLaw : ReferenceLawRegular D := referenceLaw D hD hPre hCov
  obtain ⟨hNorm, hConv, hRefConv, hRatios⟩ :=
    normalization normalizer estimates canonicalRigidity D hD hPre hCov hLaw
  have hUnique : UniqueStrong p D := strongRigidity D hD hStrong hNorm
  have hGeometry : Geometry p D := geometry estimates core D hD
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

end PositiveQMetric.Assembly

#print axioms PositiveQMetric.Assembly.theorem12_of_interfaces
