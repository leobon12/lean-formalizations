import PositiveQMetric.Field.LFPP
import PositiveQMetric.Field.WholeSpace
import HigherDimLQGMetric.LfppTight.MedianBasics
import PositiveQMetric.Metric.LowerSemicontinuous
import PositiveQMetric.Metric.Weighted
import PositiveQMetric.Appendix.A34Topology
import HigherDimLQGMetric.Frozen.NormLGFLawSpec
import HigherDimLQGMetric.Frozen.IsLGFPlusCont
import HigherDimLQGMetric.Frozen.RestrictTo
import HigherDimLQGMetric.Frozen.AddFun
import HigherDimLQGMetric.Frozen.AddConst
import HigherDimLQGMetric.Frozen.AffineComp
import SupercriticalLQGUniqueness.Frozen.IsMedian
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Source-facing vocabulary for the conditional assembly

ASM-0, paper §1, text lines 88–170; §2, lines 355–369.
This module is not the frozen statement surface. It reuses F-0/V-0 and records
only the additional predicates needed to state conditional assembly interfaces.
No existence, limit, measurability, or geometric conclusion is built into data.
See `planning/ASSEMBLY.md` for the precise scope and the reconciliation list.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology TopologicalSpace MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.Assembly

/-- The source parameters, on their actual dimension and positive-ξ carriers. -/
structure Parameters where
  d : ℕ
  dimension : 3 ≤ d
  ξ : Scale
  ρ : Mollifier d

local instance {α : Type*} [TopologicalSpace α] [LocallyCompactSpace α]
    [SecondCountableTopology α] : MeasurableSpace (Appendix.EpigraphFun α) := borel _

abbrev MetricValue (p : Parameters) := LSCMetric (Space p.d)
abbrev Rule (p : Parameters) := Distribution p.d → MetricValue p

/-- The paper's open cubes, not Euclidean balls. -/
def box {d : ℕ} (r : ℝ) (z : Space d) : Set (Space d) :=
  {x | ∀ i : Fin d, |x i - z i| < r}

/-- Positive scales approaching zero; the source's ε↓0. -/
def smallScales : Filter Scale := Filter.comap Subtype.val (𝓝 (0 : ℝ))

/-- Product of two positive physical scales. -/
def mulScale (r s : Scale) : Scale := ⟨r.1 * s.1, mul_pos r.2 s.2⟩

/-- The real lower point median (2.8); the random variable is already finite. -/
def a (p : Parameters) (ε : Scale) : ℝ :=
  HigherDimLQGMetric.lowerMedian (wholeSpaceLaw ⟨p.d, p.dimension⟩)
    (internalPointDistance p.ξ.1 p.ρ ε)

/-- The literal upper exponent (2.9); its boundedness is a separate interface. -/
def Q (p : Parameters) : ℝ :=
  p.ξ.1⁻¹ * (1 + limsup (fun ε : Scale => Real.log (a p ε) / Real.log (1 / ε.1))
    smallScales)

def χ (p : Parameters) : ℝ := 1 - p.ξ.1 * Q p

/-- The normalized global LFPP distance in (1.7). -/
def normalizedLFPP (p : Parameters) (ε : Scale) (h : Distribution p.d)
    (z : Space p.d × Space p.d) : ℝ≥0∞ :=
  ENNReal.ofReal (a p ε)⁻¹ * lfppDistance p.ξ.1 p.ρ ε h z.1 z.2

/-- The normalized actual prelimit reference distance in (1.6). -/
def normalizedReference (p : Parameters) (ε : Scale) (h : Distribution p.d) : ℝ≥0∞ :=
  ENNReal.ofReal (a p ε)⁻¹ * ENNReal.ofReal (internalPointDistance p.ξ.1 p.ρ ε h)

/-- Read a V-0 metric in A.4's Borel epigraph space. -/
def epi {p : Parameters} (D : MetricValue p) :
    Appendix.EpigraphFun (Space p.d × Space p.d) := ⟨D.1, D.2.2⟩

/-- Borel into the subspace of separating metrics in the epigraph space. -/
def BorelRule {p : Parameters} (D : Rule p) : Prop := Measurable (fun h => epi (D h))

/-- Actual open internal distance, using the V-0 path-length definition. -/
def internal {p : Parameters} (D : MetricValue p) (U : Set (Space p.d))
    (x y : Space p.d) : ℝ≥0∞ :=
  LQGMetric.MetricGeometry.internalEDist (D.toExtMetric.pt '' U)
    (D.toExtMetric.pt x) (D.toExtMetric.pt y)

/-- Actual set-to-set internal infimum; this says nothing about diameters. -/
def internalSetDist {p : Parameters} (D : MetricValue p) (U K₁ K₂ : Set (Space p.d)) : ℝ≥0∞ :=
  ⨅ x ∈ K₁, ⨅ y ∈ K₂, internal D U x y

/-- Actual reference internal variable (1.6), on the open cube B₂(0). -/
def reference {p : Parameters} (D : Rule p) (h : Distribution p.d) : ℝ≥0∞ :=
  internal (D h) (HigherDimLFPP.cube p.d) 0 (HigherDimLFPP.e₁ p.d)

/-- Literal clauses (1.1)–(1.2) for raw distance functions. -/
def EpiConverges {α : Type*} [TopologicalSpace α]
    (F : ℕ → α → ℝ≥0∞) (f : α → ℝ≥0∞) : Prop :=
  (∀ (z : ℕ → α) (x : α), Tendsto z atTop (𝓝 x) →
    f x ≤ liminf (fun n => F n (z n)) atTop) ∧
  ∀ x : α, ∃ z : ℕ → α, Tendsto z atTop (𝓝 x) ∧
    Tendsto (fun n => F n (z n)) atTop (𝓝 (f x))

/-- Joint convergence in probability, by the a.s.-subsequence criterion in the
metrizable epigraph topology. The field coordinate is the same h at every ε. -/
def JointConvergence (p : Parameters) (D : Rule p) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Distribution p.d), HigherDimLQGMetric.IsNormalizedLGF h P →
    ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P,
        EpiConverges (fun n => normalizedLFPP p (ε (φ n)) (h ω)) (D (h ω)) ∧
        ∀ ψ : Test p.d,
          Tendsto (fun _ : ℕ => h ω ψ) atTop (𝓝 (h ω ψ))

/-- Convergence of the actual reference internal distance, separately from (1.7). -/
def ReferenceConvergence (p : Parameters) (D : Rule p) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Distribution p.d), HigherDimLQGMetric.IsNormalizedLGF h P →
      ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P,
          Tendsto (fun n => normalizedReference p (ε (φ n)) (h ω)) atTop
            (𝓝 (reference D (h ω)))

/-- Normalization (1.6), expressed using a median, not a pointwise identity. -/
def Normalized {p : Parameters} (D : Rule p) : Prop :=
  SupercriticalLQGUniqueness.IsMedian (HigherDimLQGMetric.normLGFLaw p.d) (reference D) 1

/-- Positivity, finiteness, atomlessness and a unique median, not yet fixed to one. -/
def ReferenceLawRegular {p : Parameters} (D : Rule p) : Prop :=
  AEMeasurable (reference D) (HigherDimLQGMetric.normLGFLaw p.d) ∧
  (∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d, 0 < reference D h ∧ reference D h < ∞) ∧
  (∀ t : ℝ≥0∞, HigherDimLQGMetric.normLGFLaw p.d {h | reference D h = t} = 0) ∧
  ∃! m : ℝ≥0∞,
    SupercriticalLQGUniqueness.IsMedian (HigherDimLQGMetric.normLGFLaw p.d) (reference D) m

/-- Definition 1.1(i),(ii),(iii),(v), before exact covariance is proved.
All random continuous perturbations may depend on the base field. -/
structure PreStrong (p : Parameters) (D : Rule p) : Prop where
  borel : BorelRule D
  length : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → Distribution p.d), HigherDimLQGMetric.IsLGFPlusCont g P →
      ∀ᵐ ω ∂P, (D (g ω)).toExtMetric.IsLength
  locality : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → Distribution p.d), HigherDimLQGMetric.IsLGFPlusCont g P →
      ∀ U : Opens (Space p.d), ∃ F : HigherDimLQGMetric.DistOn U → (U × U → ℝ≥0∞),
        Measurable F ∧ ∀ᵐ ω ∂P, ∀ z : U × U,
          internal (D (g ω)) U z.1 z.2 = F (HigherDimLQGMetric.restrictTo U (g ω)) z
  weyl : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → Distribution p.d), HigherDimLQGMetric.IsLGFPlusCont g P →
      ∀ᵐ ω ∂P, ∀ f : C(Space p.d, ℝ), ∀ x y,
        D (HigherDimLQGMetric.addFun (g ω) f) (x, y) =
          (D (g ω)).toExtMetric.weightedDistOn (fun z => Real.exp (p.ξ.1 * f z)) univ (x, y)
  set_finite : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → Distribution p.d), HigherDimLQGMetric.IsLGFPlusCont g P →
      ∀ U : Opens (Space p.d), IsConnected (U : Set (Space p.d)) →
      ∀ K₁ K₂ : Set (Space p.d), IsCompact K₁ → IsCompact K₂ →
        IsConnected K₁ → IsConnected K₂ → K₁.Nontrivial → K₂.Nontrivial →
        K₁ ⊆ U → K₂ ⊆ U → Disjoint K₁ K₂ →
          ∀ᵐ ω ∂P, internalSetDist (D (g ω)) U K₁ K₂ < ∞

/-- Exact covariance (1.4). Fixed r,z precede the a.s. quantifier. -/
def ExactCovariance (p : Parameters) (D : Rule p) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → Distribution p.d), HigherDimLQGMetric.IsLGFPlusCont g P →
      ∀ (r : Scale) (z : Space p.d), ∀ᵐ ω ∂P, ∀ x y,
        D (g ω) (r.1 • x + z, r.1 • y + z) =
          D (HigherDimLQGMetric.addConst (HigherDimLQGMetric.affineComp r.1 z (g ω))
            (Q p * Real.log r.1)) (x, y)

/-- Definition 1.1 in full, at the source parameter Q(ξ). -/
def Strong (p : Parameters) (D : Rule p) : Prop :=
  0 < Q p ∧ PreStrong p D ∧ ExactCovariance p D

/-- One a.s. event for every continuous perturbation, with the deterministic
scalar outside all probability-space and field quantifiers. -/
def WeylEquivalent {p : Parameters} (D E : Rule p) (c : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Distribution p.d), HigherDimLQGMetric.IsNormalizedLGF h P →
      ∀ᵐ ω ∂P, ∀ f : C(Space p.d, ℝ), ∀ x y,
        D (HigherDimLQGMetric.addFun (h ω) f) (x, y) =
          ENNReal.ofReal c * E (HigherDimLQGMetric.addFun (h ω) f) (x, y)

/-- Uniqueness up to scalar and uniqueness of the median-one representative. -/
def UniqueStrong (p : Parameters) (D : Rule p) : Prop :=
  ∀ E : Rule p, Strong p E →
    (∃ c : ℝ, 0 < c ∧ WeylEquivalent E D c) ∧
    (Normalized E → WeylEquivalent E D 1)

/-- Regular variation (1.8); λ is fixed before ε tends to zero. -/
def RegularVariation (p : Parameters) : Prop :=
  ∀ r : Scale, Tendsto (fun ε : Scale => a p (mulScale r ε) / a p ε)
    smallScales (𝓝 (r.1 ^ χ p))

/-- The nonsingular set, on the metric topology of V-0's type copy. -/
def nonsingular {p : Parameters} (D : MetricValue p) : Set D.toExtMetric.Space :=
  {x | D.toExtMetric.Nonsingular (D.toExtMetric.val x)}

/-- A single nonempty complete finite-distance component, with geodesics in D.
The constant-speed identity includes all times of the path. -/
def OneCompleteGeodesicComponent {p : Parameters} (D : MetricValue p) : Prop :=
  (nonsingular D).Nonempty ∧ IsComplete (nonsingular D) ∧
  ∀ x ∈ nonsingular D, ∀ y ∈ nonsingular D,
    edist x y < ∞ ∧ ∃ P : ℝ → D.toExtMetric.Space,
      ContinuousOn P (Icc 0 1) ∧ P 0 = x ∧ P 1 = y ∧
      MapsTo P (Icc 0 1) (nonsingular D) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        edist (P s) (P t) = ENNReal.ofReal |s - t| * edist x y

/-- Simultaneous all-set boundedness; the bound is a D-diameter bound. -/
def BoundedSetsEuclideanBounded {p : Parameters} (D : MetricValue p) : Prop :=
  ∀ A : Set (Space p.d), (∃ R : ℝ≥0, ∀ x ∈ A, ∀ y ∈ A, D (x, y) ≤ R) →
    Bornology.IsBounded A

/-- The last three clauses of Theorem 1.2, with deterministic-pair quantifiers
outside the a.s. event, and all-set boundedness inside it. -/
def Geometry (p : Parameters) (D : Rule p) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Distribution p.d), HigherDimLQGMetric.IsNormalizedLGF h P →
      (∀ᵐ ω ∂P, OneCompleteGeodesicComponent (D (h ω)) ∧
        BoundedSetsEuclideanBounded (D (h ω))) ∧
      ∀ (U : Opens (Space p.d)), IsConnected (U : Set (Space p.d)) →
        ∀ (x y : Space p.d), x ∈ U → y ∈ U →
          ∀ᵐ ω ∂P, internal (D (h ω)) U x y < ∞

/-- Data in an a.s. subsequential representation. No convergence, law, or
measurability assertion is assumed merely by constructing this record. -/
structure Coupling (p : Parameters) where
  Ω : Type
  measurableSpace : MeasurableSpace Ω
  P : @Measure Ω measurableSpace
  fields : ℕ → Ω → Distribution p.d
  field : Ω → Distribution p.d
  metric : Ω → MetricValue p

attribute [instance] Coupling.measurableSpace

/-- A coupled joint LFPP subsequential limit. Enhanced arrays are deliberately
not a new opaque carrier: providers may retain them, but must prove this concrete
projection. Later interfaces are conclusions for this projection, not assumptions
that an arbitrary conditional law retains independence under weak convergence. -/
def IsCoupledLimit (p : Parameters) (ε : ℕ → Scale) (C : Coupling p) : Prop :=
  Tendsto ε atTop smallScales ∧ IsProbabilityMeasure C.P ∧
  (∀ n, Measurable (C.fields n) ∧ C.P.map (C.fields n) = HigherDimLQGMetric.normLGFLaw p.d) ∧
  Measurable C.field ∧ C.P.map C.field = HigherDimLQGMetric.normLGFLaw p.d ∧
  Measurable (fun ω => epi (C.metric ω)) ∧
  ∀ᵐ ω ∂C.P,
    (∀ ψ : Test p.d, Tendsto (fun n => C.fields n ω ψ) atTop (𝓝 (C.field ω ψ))) ∧
    EpiConverges (fun n => normalizedLFPP p (ε n) (C.fields n ω)) (C.metric ω)

/-- Borel rules agreeing with some joint LFPP subsequential metric on the
pinned field. This imposes no condition on the rule at perturbed inputs. -/
def Canonical (p : Parameters) (D : Rule p) : Prop :=
  BorelRule D ∧ ∃ (ε : ℕ → Scale) (C : Coupling p),
    IsCoupledLimit p ε C ∧ ∀ᵐ ω ∂C.P, D (C.field ω) = C.metric ω

/-- Every scale sequence has a joint coupled subsequential metric. -/
def SubsequenceCompactness (p : Parameters) : Prop :=
  ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales →
    ∃ (φ : ℕ → ℕ) (C : Coupling p), StrictMono φ ∧ IsCoupledLimit p (ε ∘ φ) C

end PositiveQMetric.Assembly
