import PositiveQMetric.Metric.LowerSemicontinuous
import Mathlib.MeasureTheory.Measure.Map
import PositiveQMetric.S12.RationalCube
import PositiveQMetric.Metric.Internal
import SupercriticalLQGUniqueness.Frozen.LSCTendsto
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# External geometric inputs for §§12.5–12.8

Packet PR-SV-12. These are separately named conclusions of the preceding
blueprint, not assumptions of new within-section results. Proposition 12.7,
paper pp. 42–43 (text lines 2276–2340), is produced by SV-11.14–SV-11.16.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

/-- SV-11.14, Proposition 12.7: the global limit is a length metric, including
pairs at infinite distance. -/
def LengthMetricInput {α : Type*} (D : ExtMetric α) : Prop := D.IsLength

/-- SV-11.15, Proposition 12.7: every finite-distance component is complete
for its own distance. The topology is the metric topology of `D`. -/
def FiniteComponentCompleteInput {α : Type*} (D : ExtMetric α) : Prop :=
  ∀ x : α, CompleteSpace (D.Component x)

/-- SV-11.15, Proposition 12.7: every finite closed distance ball is bounded in
the ambient Euclidean metric. -/
def MetricBallsBoundedInput {α : Type*} [PseudoMetricSpace α] (D : ExtMetric α) : Prop :=
  ∀ (x : α) (R : ℝ≥0∞), R < ∞ → Bornology.IsBounded {y : α | D (x, y) ≤ R}

/-- SV-12.18, Proposition 12.18's conditional premise (ruling Q6): the enhanced
joint noise/metric-code law is the graph of a measurable function of the noise.
No assertion or completed export of Proposition 13.10 is assumed. The code
target may retain the rational array as an additional coordinate. -/
def NoiseGraphInput {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (ν : Measure (S × T)) (lawW : Measure S) (F : S → T) : Prop :=
  Measurable F ∧ ν = lawW.map (fun w => (w, F w))

/-- SV-11.16, Proposition 12.7: rational points are intrinsically dense in
every open neighborhood of a nonsingular point. -/
def LocalIntrinsicRationalDensityInput {d : ℕ} (D : ExtMetric (Space d)) : Prop :=
  ∀ (U : Set (Space d)), IsOpen U → ∀ (x : Space d) (hx : x ∈ U),
    D.Nonsingular x → ∀ η : ℝ, 0 < η →
      ∃ q : Fin d → ℚ, ∃ hq : HigherDimLFPP.ratPt q ∈ U,
        D.internal U (⟨x, hx⟩, ⟨HigherDimLFPP.ratPt q, hq⟩) < ENNReal.ofReal η

/-- SV-11.23, Lemma 12.10: radii chosen independently of the tested path
give an actual contact with arbitrarily cheap access inside any prescribed
pair of open neighborhoods. Cubes are coordinate cubes throughout. -/
def BoundedPathGermAccessInput {d : ℕ} (D : ExtMetric (Space d)) : Prop :=
  ∀ (x : Space d), D.Nonsingular x →
    ∀ (U W : Set (Space d)) (_ : IsOpen U) (hxU : x ∈ U)
      (_ : IsOpen W) (hxW : x ∈ W),
      ∀ (T η : ℝ), 0 < η →
        ∃ ρ r : ℝ, 0 < ρ ∧ ρ < r ∧
          closure (HigherDimLFPP.DGZ.obox x r) ⊆ U ∩ W ∧
          ∀ (P : ℝ → Space d) (a b : ℝ), D.IsCurve P a b →
            D.len P a b < ∞ → (D.len P a b).toReal ≤ T →
            (∃ t ∈ Icc a b, P t ∈ HigherDimLFPP.DGZ.obox x ρ) →
            (∃ t ∈ Icc a b, P t ∉ HigherDimLFPP.DGZ.obox x r) →
              ∃ s ∈ Icc a b, ∃ hs : P s ∈ U ∩ W,
                D.internal (U ∩ W) (⟨x, ⟨hxU, hxW⟩⟩, ⟨P s, hs⟩) <
                  ENNReal.ofReal η

/-- SV-11.1–SV-11.2, retained coordinates in §12.2: every rational-endpoint
internal coordinate of a rational cube converges to a finite retained value.
This does not identify that value with the limit's internal metric. -/
def FiniteRationalCubeCoordinateInput {d : ℕ}
    (Dn : ℕ → ExtMetric (Space d)) : Prop :=
  ∀ (c : RationalCube d) (p q : Fin d → ℚ)
    (hp : HigherDimLFPP.ratPt p ∈ c.openSet)
    (hq : HigherDimLFPP.ratPt q ∈ c.openSet),
      ∃ L : ℝ≥0∞, L < ∞ ∧
        Tendsto (fun n => (Dn n).internal c.openSet
          (⟨HigherDimLFPP.ratPt p, hp⟩, ⟨HigherDimLFPP.ratPt q, hq⟩)) atTop (𝓝 L)

/-- SV-11.12, Lemma 12.5: compact extraction of constant-speed paths and
the lower bound on their lengths, stable under deterministic subsequences.
Both uniform path convergence and compactness use the Euclidean topology. -/
def CompactPathExtractionInput {d : ℕ}
    (Dn : ℕ → ExtMetric (Space d)) (D : ExtMetric (Space d)) : Prop :=
  ∀ (φ : ℕ → ℕ), StrictMono φ →
    ∀ (K : Set (Space d)), IsCompact K → ∀ (M : ℝ≥0) (Pn : ℕ → ℝ → Space d),
      (∀ n, (Dn (φ n)).IsCurve (Pn n) 0 1) →
      (∀ n, MapsTo (Pn n) (Icc 0 1) K) →
      (∀ n, LipschitzOnWith M ((Dn (φ n)).pt ∘ Pn n) (Icc (0 : ℝ) 1)) →
        ∃ (ψ : ℕ → ℕ), StrictMono ψ ∧ ∃ P : ℝ → Space d,
          D.IsCurve P 0 1 ∧ MapsTo P (Icc 0 1) K ∧
          TendstoUniformlyOn (fun n => Pn (ψ n)) P atTop (Icc 0 1) ∧
          D.len P 0 1 ≤ liminf (fun n => (Dn (φ (ψ n))).len (Pn (ψ n)) 0 1) atTop

/-- SV-11.19, Lemma 12.8: every finite metric-continuous path has uniform
Euclidean recovery with convergent lengths in every prescribed open
neighborhood of its compact image. Each rational endpoint may be fixed. -/
def FinitePathRecoveryInput {d : ℕ}
    (Dn : ℕ → ExtMetric (Space d)) (D : ExtMetric (Space d)) : Prop :=
  ∀ (P : ℝ → Space d) (a b : ℝ), D.IsCurve P a b → D.len P a b < ∞ →
    ∀ (O : Set (Space d)), IsOpen O → MapsTo P (Icc a b) O →
      ∃ Qn : ℕ → ℝ → Space d,
        (∀ n, (Dn n).IsCurve (Qn n) a b ∧ MapsTo (Qn n) (Icc a b) O) ∧
        TendstoUniformlyOn Qn P atTop (Icc a b) ∧
        Tendsto (fun n => (Dn n).len (Qn n) a b) atTop (𝓝 (D.len P a b)) ∧
        (∀ p : Fin d → ℚ, P a = HigherDimLFPP.ratPt p → ∀ n, Qn n a = P a) ∧
        (∀ q : Fin d → ℚ, P b = HigherDimLFPP.ratPt q → ∀ n, Qn n b = P b)

/-- SV-11.7, Proposition 12.3, clauses (1.1)–(1.2): the global extended
distances converge epigraphically in the Euclidean endpoint topology. -/
def EpigraphConvergenceInput {d : ℕ}
    (Dn : ℕ → ExtMetric (Space d)) (D : ExtMetric (Space d)) : Prop :=
  SupercriticalLQGUniqueness.LSCTendsto
    (fun n p => (Dn n p : EReal)) (fun p => (D p : EReal))

/-- SV-11.12, Lemma 12.5, the large-annular confinement conclusion:
bounded-cost paths starting in a fixed compact set eventually remain in
one common Euclidean compact, uniformly over the tested paths. -/
def BoundedCostConfinementInput {d : ℕ}
    (Dn : ℕ → ExtMetric (Space d)) : Prop :=
  ∀ (K₀ : Set (Space d)), IsCompact K₀ → ∀ L : ℝ≥0,
    ∃ K : Set (Space d), IsCompact K ∧
      ∃ N : ℕ, ∀ n ≥ N, ∀ (P : ℝ → Space d) (a b : ℝ),
        (Dn n).IsCurve P a b → P a ∈ K₀ → (Dn n).len P a b ≤ ENNReal.ofReal L →
          MapsTo P (Icc a b) K

/-- SV-11.13, Lemma 12.6: finite rectifiable metric paths with distinct
endpoints contain a simple arc with those endpoints and no greater length. -/
def SimpleArcExtractionInput {α : Type*} (D : ExtMetric α) : Prop :=
  ∀ (P : ℝ → α) (a b : ℝ), D.IsCurve P a b → D.len P a b < ∞ → P a ≠ P b →
    ∃ Q : ℝ → α, D.IsCurve Q 0 1 ∧ InjOn Q (Icc 0 1) ∧
      Q 0 = P a ∧ Q 1 = P b ∧ Q '' Icc 0 1 ⊆ P '' Icc a b ∧
      D.len Q 0 1 ≤ D.len P a b

/-- Theorem 11.1(3), the positive upper-moment estimate on the retained
normalized prelimit sequence: one common positive moment order works for
every fixed buffered point geometry, uniformly in the cutoff index. -/
def PointUpperMomentInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Dn : ℕ → Ω → ExtMetric (Space d)) : Prop :=
  ∃ q : ℝ, 0 < q ∧ ∀ (U : Set (Space d)), IsOpen U → IsConnected U →
    ∀ (x y : Space d) (hx : x ∈ U) (hy : y ∈ U),
      ∃ C : ℝ, 0 < C ∧ ∀ n,
        (∫⁻ ω, ((Dn n ω).internal U (⟨x, hx⟩, ⟨y, hy⟩)) ^ (2 * q) ∂μ) ≤
          ENNReal.ofReal C

/-- Theorem 11.1(1), specialized to the retained cutoffs and dyadic inner
scales. In the source application `c n t = t * a (ε n / t) / a (ε n)`;
no limit-metric scale covariance is included. -/
def RelativeNormalizerDecayInput (c : ℕ → ℝ → ℝ) (r ξ Q : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 < A ∧ ∀ j : ℕ,
    ∀ᶠ n in atTop,
      0 < c n r ∧ 0 < c n ((2 : ℝ) ^ (-(j : ℝ)) * r) ∧
      c n ((2 : ℝ) ^ (-(j : ℝ)) * r) / c n r ≤
        A * (2 : ℝ) ^ (-(j : ℝ) * (ξ * Q - η))

/-- Lemma 2.1, (2.5), for the actual coarse increments
`h_(2^-j r)(y_j) - h_r(z)`: centered Gaussian laws and the common geometric
variance bound. This does not assert independence from the point coordinate. -/
def CoarseIncrementGaussianInput {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Δ : ℕ → ℕ → Ω → ℝ) (V : ℕ → ℝ≥0) (Cgeom : ℝ) : Prop :=
  (∀ j n, ProbabilityTheory.HasLaw (Δ j n)
    (ProbabilityTheory.gaussianReal 0 (V j)) μ) ∧
  ∀ j, (V j : ℝ) ≤ (j : ℝ) * Real.log 2 + Cgeom

/-- Lemma 2.1 and the exact prelimit coordinate change (2.7). `X` denotes
the actual buffered distance divided by the outer prelimit unit; `Z` denotes
the normalized fixed-shape coordinate in the rescaled, recentered field.
The source-facing specialization must supply these literal coordinates. -/
def PrelimitScaleCoordinateInput {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X Z : ℕ → ℕ → Ω → ℝ≥0∞)
    (c : ℕ → ℝ → ℝ) (r ξ : ℝ) (Δ : ℕ → ℕ → Ω → ℝ) : Prop :=
  ∀ j n, ∀ᵐ ω ∂μ,
    X j n ω = ENNReal.ofReal (c n ((2 : ℝ) ^ (-(j : ℝ)) * r) / c n r) *
      ENNReal.ofReal (Real.exp (ξ * Δ j n ω)) * Z j n ω

/-- Theorem 11.1(3), for the finite normalized fixed-shape buffered point
menu under the rescaled field law. The point-moment order and bound are
common to this menu and all retained cutoffs. -/
def BufferedPointMomentInput {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Z : ℕ → ℕ → Ω → ℝ≥0∞) (q B : ℝ) : Prop :=
  0 < q ∧ 0 < B ∧ ∀ j n,
    (∫⁻ ω, (Z j n ω) ^ (2 * q) ∂μ) ≤ ENNReal.ofReal B

/-- SV-11.18–SV-11.19, Lemma 12.8 (paper p. 44, text lines 2355–2372), in the
deterministic form applied by SV-12.18 on the original probability space
(Proposition 12.18, text lines 2675–2677: "The rational-link argument of
Lemma 12.8 ... now apply on this original-space event, using only the global
metric and global rational array just retained").  Its proof uses exactly:
epigraph convergence (prelimit exit barriers), convergence of every rational
pair distance to its finite limit (12.4), the limit's length property,
bounded metric balls and local intrinsic rational density (Proposition 12.7),
prelimit length metrics, and Euclidean continuity of the prelimit metrics
(for the finitely many initial polygonal recoveries). Conclusion: "Every
finite D-length path P admits prelimit paths Pn converging uniformly
Euclideanly, with lenDn(Pn) → lenD(P). Rational endpoints can be kept fixed.
The recoveries can be confined to any open neighborhood of the compact
image of P." -/
def RationalLinkRecoveryInput (d : ℕ) : Prop :=
  ∀ (Dn : ℕ → ExtMetric (Space d)) (D : LSCMetric (Space d)),
    (∀ n, Continuous (Dn n).val) → (∀ n, Continuous (Dn n).pt) →
    (∀ n, (Dn n).IsLength) →
    EpigraphConvergenceInput Dn D.toExtMetric →
    (∀ p q : Fin d → ℚ,
      D.toExtMetric (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q) < ∞ ∧
      Tendsto (fun n => Dn n (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q)) atTop
        (𝓝 (D.toExtMetric (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q)))) →
    LengthMetricInput D.toExtMetric → MetricBallsBoundedInput D.toExtMetric →
    LocalIntrinsicRationalDensityInput D.toExtMetric →
    FinitePathRecoveryInput Dn D.toExtMetric

end PositiveQMetric
