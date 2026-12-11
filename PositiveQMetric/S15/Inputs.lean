import Mathlib.Probability.Independence.Basic
import PositiveQMetric.Metric.LowerSemicontinuous
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.MeasureTheory.Constructions.UnitInterval
import PositiveQMetric.Field.WhiteNoise
import PositiveQMetric.S12.Inputs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PositiveQMetric.S12.RationalPolycube

/-!
# External geometric inputs for §§13.3–13.4

Only predecessor conclusions are recorded here. These are hypotheses for the
conditional internal proofs, not new assumptions on the paper's competitors.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

/-- SV-11.14, Proposition 12.7 (p. 44): a finite positive rational-pair
distance has a Euclidean-continuous geodesic, parameterized on `[0,1]`.
This is the geometric existence assertion; measurability of a choice is not
part of this input and is proved in SV-15.2. -/
def GeodesicExistenceInput {Z X : Type*} [MeasurableSpace Z] [TopologicalSpace X]
    (μ : Measure Z) (D : Z → ExtMetric X) (p q : X) (L : Z → ℝ≥0) : Prop :=
  ∀ᵐ z ∂μ, ∃ P : C(unitInterval, X),
    0 < L z ∧ P 0 = p ∧ P 1 = q ∧
      ∀ s t, D z (P s, P t) = (L z : ℝ≥0∞) * ENNReal.ofReal |(s : ℝ) - t|

/-- SV-13.2, moment clause of (13.1), text lines 2756–2764: every positive
core coefficient has all positive moments, uniformly in radius and center.
Real representatives are used after almost-sure finiteness. -/
def CanonicalCoreMomentsInput {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (Y : ℝ → Space d → ℝ → Ω → ℝ) : Prop :=
  ∀ ε > 0, (∀ r > 0, ∀ z, AEMeasurable (Y r z ε) μ ∧
      ∀ᵐ ω ∂μ, 0 ≤ Y r z ε ω) ∧
    ∀ (p : ℝ), 0 < p → ∃ C : ℝ, 0 ≤ C ∧ ∀ r > 0, ∀ z,
      ∫⁻ ω, (ENNReal.ofReal |Y r z ε ω|) ^ p ∂μ ≤ ENNReal.ofReal C

/-- SV-13.3, deterministic-point moment clause of item 3, text lines
2765–2772. `H r z i` is the actual point distance in the ith fixed buffered
template, divided by `c_r exp(ξ h_r(z))`. The template menu is fixed and finite.
Only some positive moment is asserted; no dyadic decay is an input. -/
def CanonicalPointMomentsInput {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {d : ℕ}
    (μ : Measure Ω) (H : ℝ → Space d → ι → Ω → ℝ) : Prop :=
  ∃ u : ℝ, 0 < u ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ r > 0, ∀ z i,
    AEMeasurable (H r z i) μ ∧ (∀ᵐ ω ∂μ, 0 ≤ H r z i ω) ∧
      ∫⁻ ω, (ENNReal.ofReal |H r z i ω|) ^ u ∂μ ≤ ENNReal.ofReal C

/-- Proposition 12.11, SV-12.4 buffered reconstruction: actual intrinsic
evaluations for rational polycubes and rational endpoints are measurable in
the retained metric code. No continuity of the global metric is assumed. -/
def BufferedIntrinsicMeasurabilityInput {Z : Type*} [MeasurableSpace Z] {d : ℕ}
    (D : Z → ExtMetric (Space d)) : Prop :=
  ∀ (V : RationalPolycube d) (p q : Fin d → ℚ), Measurable (fun z =>
    LQGMetric.MetricGeometry.internalEDist ((D z).pt '' V.openSet)
      ((D z).pt (HigherDimLFPP.ratPt p)) ((D z).pt (HigherDimLFPP.ratPt q)))

/-- SV-13.3, raw profile ratio (13.2), text lines 2765–2772.
The profile is the actual deterministic profile of the canonical assignment. -/
def RawProfileRatioInput (c : ℝ → ℝ) (ξ Q : ℝ) : Prop :=
  ∀ η > 0, ∃ C : ℝ, 1 ≤ C ∧ ∀ r R : ℝ, 0 < r → r ≤ R →
    C⁻¹ * (r / R) ^ (ξ * Q + η) ≤ c r / c R ∧
      c r / c R ≤ C * (r / R) ^ (ξ * Q - η)

/-- SV-11.18, quantitative finite rational-link recovery, in the proof of
Lemma 12.8 (paper p. 44, text lines 2354–2378). The positive Euclidean error
is smaller than a clearance of the compact path image in the chosen open set.
The conclusion concerns the original sequence `Dn`, keeps its original time
interval, and preserves any rational endpoint. Full sequential recovery and
length convergence are not part of this input (they are SV-11.19 / SV-15.8).
The recovered path is a finite path in the blueprint's sense, hence also
Euclidean continuous (SV-15 common vocabulary; the links of SV-11.18 are
near-minimizing paths kept in Euclidean balls by the exit barrier). In
Proposition 13.11 (text lines 3348–3359) this is applied to the ORIGINAL
weak-metric sequence, whose rational distances converge and whose compact
lower barriers are retained in the enhancement. -/
def QuantitativeRationalLinkRecoveryInput {d : ℕ}
    (Dn : ℕ → ExtMetric (Space d)) (D : ExtMetric (Space d)) : Prop :=
  ∀ (P : ℝ → Space d), D.IsCurve P 0 1 → D.len P 0 1 < ∞ →
    (∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1, P s ≠ P t) →
    ∀ (O : Set (Space d)), IsOpen O → Set.MapsTo P (Set.Icc 0 1) O →
    ∀ a η : ℝ, 0 < a → 0 < η →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Metric.ball (P t) a ⊆ O) →
      ∀ᶠ n in Filter.atTop, ∃ Q : ℝ → Space d,
        (Dn n).IsCurve Q 0 1 ∧ ContinuousOn Q (Set.Icc 0 1) ∧
        Set.MapsTo Q (Set.Icc 0 1) O ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, dist (Q t) (P t) < a) ∧
        (Dn n).len Q 0 1 ≤ D.len P 0 1 + ENNReal.ofReal η ∧
        (∀ p : Fin d → ℚ, P 0 = HigherDimLFPP.ratPt p → Q 0 = P 0) ∧
        (∀ q : Fin d → ℚ, P 1 = HigherDimLFPP.ratPt q → Q 1 = P 1)

/-- SV-12.17, Proposition 12.17 (paper pp. 49–50, text lines 2621–2658), the
disjoint-open product clause used in SV-15.3: for any fixed finite or
countable pairwise disjoint deterministic family of open sets `U i` (touching
boundaries and empty sets allowed), the actual intrinsic codes of the metric
in the `U i` are mutually conditionally independent given the full white
noise. Conditional independence is expressed through a regular conditional
law `κ w` of the metric code given `W = w` (law of `W`: `lawW`). The code of
`U` is the array of actual internal (path-infimum) distances between rational
points, the coding used in the proof of 12.17. It is not a product statement
for arbitrary couplings of marginals (XR-1 row SV-12.17; SV-15.3). -/
def DisjointOpenConditionalProductInput {S M : Type*} [MeasurableSpace S]
    [MeasurableSpace M] {d : ℕ} (lawW : Measure S)
    (κ : ProbabilityTheory.Kernel S M) (code : M → ExtMetric (Space d)) : Prop :=
  ∀ (ι : Type) [Countable ι] (U : ι → Set (Space d)), (∀ i, IsOpen (U i)) →
    Pairwise (Function.onFun Disjoint U) →
    ∀ᵐ w ∂lawW, ProbabilityTheory.iIndepFun
      (fun i m (pq : (Fin d → ℚ) × (Fin d → ℚ)) =>
        LQGMetric.MetricGeometry.internalEDist ((code m).pt '' U i)
          ((code m).pt (HigherDimLFPP.ratPt pq.1))
          ((code m).pt (HigherDimLFPP.ratPt pq.2))) (κ w)

end PositiveQMetric.S15
