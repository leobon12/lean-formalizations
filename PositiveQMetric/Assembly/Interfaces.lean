import PositiveQMetric.Assembly.Vocab

/-!
# Theorem 1.2: sixteen explicit proof interfaces

ASM-0. All `…Statement : Prop` declarations below are conditional proof targets,
not proved source theorems. The consumer interfaces expose their predecessors.
Paper line numbers refer to `source/positive-q-metric-2026-11-16.txt`.
The early quantitative interfaces are the pinned compact-convolution consequences
needed by assembly, not assertions identifying their normalizer with the paper's
stationary `b_t`. Sharp-cutoff and stationary-field adapters remain producer work.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology TopologicalSpace MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.Assembly

/-- I01: elementary well-definedness surrounding (2.8)–(2.9), lines 355–369.
In particular the real limsup in `Q` must not be a totalization of an unbounded
quantity. This is independent of the positive-Q exponent-existence theorem. -/
def NormalizerStatement (p : Parameters) : Prop :=
  (∀ ε : Scale, 0 < a p ε) ∧
  IsBoundedUnder (· ≤ ·) smallScales
    (fun ε : Scale => Real.log (a p ε) / Real.log (1 / ε.1)) ∧
  IsBoundedUnder (· ≥ ·) smallScales
    (fun ε : Scale => Real.log (a p ε) / Real.log (1 / ε.1))

/-- I02: Proposition 6.2, lines 1438–1496, transferred by Lemma 2.6 and
Theorem 11.1's real-cutoff argument (lines 2100–2121). This is the genuine
limit a_ε=ε^(1-ξQ+o(1)), not its defining upper limit. -/
def ExponentStatement (p : Parameters) : Prop :=
  Tendsto (fun ε : Scale => Real.log (a p ε) / Real.log ε.1)
    smallScales (𝓝 (χ p))

/-- A nondegenerate cubical annulus with fixed center and positive radii. -/
structure Annulus (d : ℕ) where
  center : Space d
  inner : Scale
  outer : Scale
  lt : inner.1 < outer.1

/-- Across an annulus: unrestricted distance between its two boundary sets.
Taking a crossing subpath gives the usual annular crossing convention. -/
def crossing (p : Parameters) (ε : Scale) (A : Annulus p.d)
    (h : Distribution p.d) : ℝ≥0∞ :=
  ⨅ x ∈ frontier (box A.inner.1 A.center),
    ⨅ y ∈ frontier (box A.outer.1 A.center), lfppDistance p.ξ.1 p.ρ ε h x y

/-- Lower quantiles on the complete extended order; finite positive values
are established by I03 before taking their real logarithms. -/
def crossingQuantile (p : Parameters) (ε : Scale) (A : Annulus p.d)
    (q : ℝ≥0∞) : ℝ≥0∞ :=
  sInf {m : ℝ≥0∞ | q ≤ HigherDimLQGMetric.normLGFLaw p.d {h | crossing p ε A h ≤ m}}

/-- I03: Proposition 4.4 (lines 1038–1113), after the identification of
Proposition 6.2. A fixed cubical-template specialization, for every fixed quantile. -/
def AnnularExponentStatement (p : Parameters) : Prop :=
  ∀ (A : Annulus p.d) (q : ℝ≥0∞), 0 < q → q < 1 →
    (∀ ε : Scale, 0 < crossingQuantile p ε A q ∧ crossingQuantile p ε A q < ∞) ∧
    Tendsto (fun ε : Scale => Real.log (crossingQuantile p ε A q).toReal / Real.log ε.1)
      smallScales (𝓝 (χ p))

/-- I04: Lemma 4.5, lines 1116–1143, at each fixed buffered deterministic
point problem; compact-uniform and chaining enhancements belong to its provider. -/
def PointMomentsStatement (p : Parameters) : Prop :=
  ∀ (U : Opens (Space p.d)), IsConnected (U : Set (Space p.d)) →
    ∀ (x y : Space p.d), x ∈ U → y ∈ U →
      ∀ q : ℝ, 0 < q → q < 2 * Q p / p.ξ.1 → ∀ δ : ℝ, 0 < δ →
        ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0,
          (∫⁻ h, (lfppDistanceIn p.ξ.1 p.ρ (dyadicScale t) h U x y) ^ q
            ∂HigherDimLQGMetric.normLGFLaw p.d) ≤
              ENNReal.ofReal (C * (2 : ℝ) ^ (-q * (χ p - δ) * t))

/-- The fixed reference shell separates 0 from e₁. -/
def referenceAnnulus (p : Parameters) : Annulus p.d :=
  ⟨0, ⟨1 / 4, by norm_num⟩, ⟨1 / 2, by norm_num⟩, by norm_num⟩

/-- I05: bounded point/crossing comparison (Theorem 10.3, lines 2020–2070),
transferred to pinned compact LFPP using the §2 smooth-field comparison.
The quantile q is chosen with the comparison constant, as in (3.1),(4.3). -/
def BoundedComparisonStatement (p : Parameters) : Prop :=
  ∃ (q : ℝ≥0∞) (C : ℝ), 0 < q ∧ q < 1 ∧ 0 < C ∧
    ∀ ε : Scale, ε.1 ≤ 1 →
      ENNReal.ofReal (a p ε) ≤ ENNReal.ofReal C * crossingQuantile p ε (referenceAnnulus p) q

/-- The numerical part of Theorem 11.1, items 1–3, lines 2074–2100.
The sharper lower tail is not needed by the assembly consumer: every inverse
moment is retained. Item 4 is consumed through I07's finite-candidate form. -/
def UniformEstimates (p : Parameters) : Prop :=
  (∀ η : ℝ, 0 < η → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ s t : ℝ≥0, s ≤ t →
      c * (2 : ℝ) ^ ((χ p - η) * (t - s)) ≤ a p (dyadicScale s) / a p (dyadicScale t) ∧
      a p (dyadicScale s) / a p (dyadicScale t) ≤ C * (2 : ℝ) ^ ((χ p + η) * (t - s))) ∧
  (∀ (A : Annulus p.d) (q : ℝ), 0 < q → ∃ C : ℝ, 0 < C ∧
    ∀ ε : Scale, ε.1 ≤ 1 →
      (∫⁻ h, (ENNReal.ofReal (a p ε) / crossing p ε A h) ^ q
        ∂HigherDimLQGMetric.normLGFLaw p.d) ≤ ENNReal.ofReal C) ∧
  ∃ q β : ℝ, 0 < q ∧ 0 < β ∧
    (∀ U : Opens (Space p.d), IsConnected (U : Set (Space p.d)) →
      ∀ (x y : Space p.d), x ∈ U → y ∈ U → ∃ C : ℝ, 0 < C ∧
        ∀ ε : Scale, ε.1 ≤ 1 →
          (∫⁻ h, (ENNReal.ofReal (a p ε)⁻¹ * lfppDistanceIn p.ξ.1 p.ρ ε h U x y) ^ (2 * q)
            ∂HigherDimLQGMetric.normLGFLaw p.d) ≤ ENNReal.ofReal C) ∧
    ∀ (U : Opens (Space p.d)), IsConnected (U : Set (Space p.d)) →
      ∀ K : Set (Space p.d), IsCompact K → K ⊆ U →
        ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ ε : Scale, ε.1 ≤ 1 →
          ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ r →
            (∫⁻ h, (ENNReal.ofReal (a p ε)⁻¹ * lfppDistanceIn p.ξ.1 p.ρ ε h U x y) ^ q
              ∂HigherDimLQGMetric.normLGFLaw p.d) ≤ ENNReal.ofReal (C * ‖x - y‖ ^ β)

/-- I06: §11's quantitative output, exposing the analytic predecessors. -/
def QuantitativeOutputStatement (p : Parameters) : Prop :=
  NormalizerStatement p → ExponentStatement p → AnnularExponentStatement p →
    PointMomentsStatement p → BoundedComparisonStatement p → UniformEstimates p

/-- An enlarged annular buffer with positive room on both sides. -/
def annularBuffer {d : ℕ} (A : Annulus d) : Set (Space d) :=
  box (2 * A.outer.1) A.center \ closure (box (A.inner.1 / 2) A.center)

/-- Finite-candidate specialization of Proposition 11.2. The eligible subset
is allowed to depend on the field; the candidate menu is deterministic. All
crossing arms are tested on the same outcome, and attach inside the buffer. -/
def ConnectorEvent (p : Parameters) (ε : Scale) (A : Annulus p.d) (δ : ℝ)
    (F : Set (Space p.d)) (C : ℝ) (h : Distribution p.d) : Prop :=
  ∃ G : Set (Space p.d), G ⊆ F ∧ G.Nonempty ∧ G ⊆ annularBuffer A ∧
    (∀ x ∈ G, ∀ y ∈ G,
      lfppDistanceIn p.ξ.1 p.ρ ε h (annularBuffer A) x y ≤ ENNReal.ofReal (C * a p ε)) ∧
    ∀ P : ℝ → Space p.d, HigherDimLFPP.IsPcwC1Path P (P 0) (P 1) →
      MapsTo P (Icc 0 1) (annularBuffer A) →
      P 0 ∈ frontier (box A.inner.1 A.center) → P 1 ∈ frontier (box A.outer.1 A.center) →
      ∃ v ∈ G, ∃ t ∈ Icc (0 : ℝ) 1,
        lfppDistanceIn p.ξ.1 p.ρ ε h (annularBuffer A) (P t) v ≤
          ENNReal.ofReal δ * weightedLength p.ξ.1 (mollify p.ρ ε h) P

/-- High-probability finite connector menus. Local fine-noise realization is
proved in the provider, rather than postulated as independence under a limit. -/
def ConnectorEstimates (p : Parameters) : Prop :=
  ∀ (A : Annulus p.d) (δ failure : ℝ), 0 < δ → 0 < failure → failure < 1 →
    ∃ (F : Set (Space p.d)) (C : ℝ), F.Finite ∧ 0 < C ∧
      ∀ᶠ ε in smallScales, ∃ E : Set (Distribution p.d), MeasurableSet E ∧
        1 - ENNReal.ofReal failure ≤ HigherDimLQGMetric.normLGFLaw p.d E ∧
        ∀ h ∈ E, ConnectorEvent p ε A δ F C h

/-- I07: Proposition 8.2 and Proposition 11.2, lines 1674–1690, 2123–2181.
A fixed buffered-template, piecewise-C¹-arm specialization of their common core. -/
def ConnectorsStatement (p : Parameters) : Prop :=
  UniformEstimates p → ConnectorEstimates p

/-- I08: §§12.1–12.2, especially Proposition 12.3, lines 2186–2282.
Output is only a subsequential random metric, not yet a rule determined by h. -/
def MetricConstructionStatement (p : Parameters) : Prop :=
  NormalizerStatement p → UniformEstimates p → ConnectorEstimates p → SubsequenceCompactness p

/-- I09: Proposition 13.10, lines 3249–3328. Every joint subsequential limit
has a Borel graph version. The enhanced conditional-product proof belongs here. -/
def FieldDeterminationStatement (p : Parameters) : Prop :=
  ∀ (ε : ℕ → Scale) (C : Coupling p), IsCoupledLimit p ε C →
    ∃ D : Rule p, BorelRule D ∧ ∀ᵐ ω ∂C.P, D (C.field ω) = C.metric ω

/-- I10: Propositions 12.11,12.16,12.18 and the Borel extension in 13.35,
lines 2410–2457,2576–2617,2659–2746,4597–4620. A Borel version at pinned h
must be extended, not assumed to behave correctly at h+f. The new version has
its own concrete LFPP-limit witness and satisfies axioms (i),(ii),(iii),(v). -/
def ReconstructionStatement (p : Parameters) : Prop :=
  ∀ D : Rule p, Canonical p D →
    ∃ E : Rule p, Canonical p E ∧ PreStrong p E ∧
      ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d, E h = D h

/-- I11: canonical part of Proposition 13.31, lines 4388–4510.
This is separate from the arbitrary-strong one-sided uniqueness theorem. -/
def CanonicalRigidityStatement (p : Parameters) : Prop :=
  ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d,
      ∀ x y, E h (x, y) = ENNReal.ofReal c * D h (x, y)

/-- I12: Proposition 13.33, lines 4535–4553, with the final simultaneous
Weyl extension of Theorem 13.35. Exact covariance, not covariance modulo scalar. -/
def ExactCovarianceStatement (p : Parameters) : Prop :=
  UniformEstimates p → CanonicalRigidityStatement p →
    ∀ D : Rule p, Canonical p D → PreStrong p D → ExactCovariance p D

/-- I13: Lemma 13.34, lines 4555–4573, plus positivity/finiteness from §12.
The median value has not yet been fixed by the LFPP internal normalizer. -/
def ReferenceLawStatement (p : Parameters) : Prop :=
  ∀ D : Rule p, Canonical p D → PreStrong p D → ExactCovariance p D → ReferenceLawRegular D

/-- I14: Theorem 13.35, lines 4575–4620. Identification of open and closed
reference constraints (Lemma 13.32) and internal-variable convergence are part
of this interface, not consequences of global epigraph convergence alone. -/
def NormalizationStatement (p : Parameters) : Prop :=
  NormalizerStatement p → UniformEstimates p → CanonicalRigidityStatement p →
    ∀ D : Rule p, Canonical p D → PreStrong p D → ExactCovariance p D → ReferenceLawRegular D →
      Normalized D ∧ JointConvergence p D ∧ ReferenceConvergence p D ∧ RegularVariation p

/-- I15: Theorem 13.46, lines 5041–5143. The one-sided comparison/restoration
argument handles every strong assignment, including infinite canonical distances.
Median normalization fixes the scalar. The common event includes every f. -/
def StrongRigidityStatement (p : Parameters) : Prop :=
  ∀ D : Rule p, Canonical p D → Strong p D → Normalized D → UniqueStrong p D

/-- I16: Lemma 12.2, Proposition 12.7, Corollary 12.12, lines 2206–2220,
2332–2353,2448–2457. The conclusion is a law property of any canonical version. -/
def GeometryStatement (p : Parameters) : Prop :=
  UniformEstimates p → ConnectorEstimates p → ∀ D : Rule p, Canonical p D → Geometry p D

/-- All clauses of Theorem 1.2, lines 144–170. No interface hypothesis is
hidden in this conclusion. The same D witnesses every metric-valued clause. -/
def Theorem12Statement (p : Parameters) : Prop :=
  NormalizerStatement p ∧ ExponentStatement p ∧
  ∃ D : Rule p, Strong p D ∧ Normalized D ∧ JointConvergence p D ∧
    ReferenceConvergence p D ∧
    (ReferenceLawRegular D ∧ ∀ m : ℝ≥0∞,
      SupercriticalLQGUniqueness.IsMedian (HigherDimLQGMetric.normLGFLaw p.d) (reference D) m ↔ m = 1) ∧
    RegularVariation p ∧ UniqueStrong p D ∧ Geometry p D

end PositiveQMetric.Assembly
