import PositiveQMetric.Metric.Length
import PositiveQMetric.Metric.Internal
import Mathlib.Topology.Semicontinuity.Basic
import HigherDimLFPP.Paths.Measurable
import HigherDimLFPP.Exist.Discretize
import PositiveQMetric.S12.RationalCube
import HigherDimLQGMetric.DGZ.NiceBoxShell

/-!
# Exact upstream inputs for SV-16

The rational buffered-box clause below is the simultaneous deterministic-box
construction in SV-12.2 (paper §12.2, Lemmas 12.5 and 12.7), used in SV-16.2
(paper Lemma 13.17, lines 3564–3574). No random open domain indexes this input.
-/

set_option autoImplicit false
noncomputable section
open Set LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric

/-- SV-12.2, rational-cube construction: simultaneously for rational centers,
rational positive radii, and rational endpoints in the inner box, a finite
metric-continuous path exists in the doubled closed buffer. This is the
countable-box input used by SV-16.2, before propagation to arbitrary open sets. -/
def S16RationalBufferedBoxInput {d : ℕ} (E : ExtMetric (HigherDimLFPP.Rd d)) : Prop :=
  ∀ (c : Fin d → ℚ) (r : ℚ), 0 < r →
    ∀ (p q : Fin d → ℚ),
      HigherDimLFPP.ratPt p ∈ HigherDimLFPP.DGZ.obox (HigherDimLFPP.ratPt c) r →
      HigherDimLFPP.ratPt q ∈ HigherDimLFPP.DGZ.obox (HigherDimLFPP.ratPt c) r →
      ∃ P : Path (E.pt (HigherDimLFPP.ratPt p)) (E.pt (HigherDimLFPP.ratPt q)),
        (∀ t, E.val (P t) ∈ HigherDimLFPP.DGZ.cbox (HigherDimLFPP.ratPt c) (2 * r)) ∧
        pathLength P ≠ ∞

/-- SV-15.10, the bounded-path conclusion of paper Lemma 13.12 (text lines
3372–3383), under the canonical construction event and its all-arm annuli.
Every nonsingular anchor admits a sufficiently small trigger for actual access
from every bounded finite path crossing the surrounding buffer. The connector
is an actual metric-continuous and ambient-continuous path in the prescribed
open set. This is an upstream germ-access input, not a signed local contract. -/
def S16BoundedPathGermAccessInput {X : Type*} [MetricSpace X] (E : ExtMetric X) : Prop :=
  ∀ x : X, E.Nonsingular x →
    ∀ O : Set X, IsOpen O → x ∈ O →
      ∀ T : ℝ, 0 ≤ T → ∀ η : ℝ, 0 < η →
        ∃ ρ R : ℝ, 0 < ρ ∧ ρ < R ∧ closure (Metric.ball x R) ⊆ O ∧
          ∀ (P : ℝ → X) (s t : ℝ),
            E.IsCurve P s t → ContinuousOn P (Icc s t) → E.len P s t ≠ ∞ →
            E.len P s t ≤ ENNReal.ofReal T →
            (∃ u ∈ Icc s t, P u ∈ Metric.ball x ρ) →
            (∃ u ∈ Icc s t, P u ∉ Metric.ball x R) →
            ∃ u ∈ Icc s t, ∃ (Q : ℝ → X) (a b : ℝ),
              E.IsCurve Q a b ∧ ContinuousOn Q (Icc a b) ∧ MapsTo Q (Icc a b) O ∧
              Q a = x ∧ Q b = P u ∧ E.len Q a b < ENNReal.ofReal η

/-- Proposition 12.7, the local intrinsic rational-density clause (SV-12
common input 2): every nonsingular point of an open set can be joined
intrinsically to rational points with arbitrarily small cost. This is used
to start the SV-16.5 attachment inside an open left stub, rather than at
its excluded parameter-zero endpoint. -/
def S16LocalRationalDensityInput {d : ℕ} (E : ExtMetric (HigherDimLFPP.Rd d)) : Prop :=
  ∀ U : Set (HigherDimLFPP.Rd d), IsOpen U → ∀ x : U, E.Nonsingular x →
    ∀ η : ℝ, 0 < η → ∃ q : Fin d → ℚ, ∃ hq : HigherDimLFPP.ratPt q ∈ U,
      E.internal U (x, ⟨HigherDimLFPP.ratPt q, hq⟩) < ENNReal.ofReal η

/-- Literal rational annulus geometry for the clipped templates of §12.1 and
Lemma 12.14. The enlarged working buffer is separate from the closed test band. -/
structure S16ClippedAnnulusGeometry (d : ℕ) where
  center : Fin d → ℚ
  innerRadius : ℝ
  outerRadius : ℝ
  inner_pos : 0 < innerRadius
  inner_lt_outer : innerRadius < outerRadius
  working : Set (Space d)
  working_open : IsOpen working
  band_subset_working : ∀ z : Space d,
    HigherDimLQGMetric.DGZ.linfDist (HigherDimLFPP.ratPt center) z ∈
      Icc innerRadius outerRadius → z ∈ working

namespace S16ClippedAnnulusGeometry

/-- The source's maximum-coordinate radius about the rational annulus center. -/
def radial {d : ℕ} (g : S16ClippedAnnulusGeometry d) (x : Space d) : ℝ :=
  HigherDimLQGMetric.DGZ.linfDist (HigherDimLFPP.ratPt g.center) x

/-- The filled outer cube, used only to say that an original germ exits the annulus. -/
def outerFill {d : ℕ} (g : S16ClippedAnnulusGeometry d) : Set (Space d) :=
  {x | g.radial x ≤ g.outerRadius}

end S16ClippedAnnulusGeometry

/-- A point lies in one open face, away from every edge of the rational cube. -/
def S16OnOpenCubeFace {d : ℕ} (V : RationalCube d) (y : Space d) : Prop :=
  ∃ k : Fin d, |y k - HigherDimLFPP.ratPt V.1 k| = (V.2.1 : ℝ) ∧
    ∀ j : Fin d, j ≠ k → |y j - HigherDimLFPP.ratPt V.1 j| < (V.2.1 : ℝ)

/-- The literal augmented clipped-core event of Lemma 12.14 (SV-12.8,
text lines 2520–2546), together with the universal menu-attachment clause
retained from (12.2) / Lemma 12.9. No collector-contact-to-port access is
part of this event. The arms tested here are actual paths inside the closed
exterior test band, with their two prescribed radial boundary endpoints. -/
def S16AnchoredClippedCoreEvent {d : ℕ} (E : ExtMetric (Space d))
    (V : RationalCube d) (g : S16ClippedAnnulusGeometry d) (unit C H a : ℝ) : Prop :=
  ∃ (F : Finset (Fin d → ℚ)) (q p y : Fin d → ℚ),
    F.Nonempty ∧ HigherDimLFPP.ratPt q ∉ closure V.openSet ∧
      HigherDimLFPP.ratPt p ∈ V.openSet ∧
      S16OnOpenCubeFace V (HigherDimLFPP.ratPt y) ∧
      HigherDimLFPP.ratPt y ∈ frontier V.openSet ∧
      ∃ (outward : Path (E.pt (HigherDimLFPP.ratPt y)) (E.pt (HigherDimLFPP.ratPt q)))
        (inward : Path (E.pt (HigherDimLFPP.ratPt y)) (E.pt (HigherDimLFPP.ratPt p)))
        (core : ∀ v : F, Path (E.pt (HigherDimLFPP.ratPt q))
          (E.pt (HigherDimLFPP.ratPt v))),
        (∀ t : unitInterval, E.val (outward t) ∈ g.working ∧
          (t ≠ 0 → E.val (outward t) ∉ closure V.openSet)) ∧
        (∀ t : unitInterval, E.val (inward t) ∈ g.working ∧
          (t ≠ 0 → E.val (inward t) ∈ V.openSet)) ∧
        (∀ (v : F) t, E.val (core v t) ∈ g.working ∧
          E.val (core v t) ∉ closure V.openSet) ∧
        pathLength outward + pathLength inward + (∑ v : F, pathLength (core v)) ≤
          ENNReal.ofReal (H * unit) ∧
        ∀ (P : ℝ → Space d) (s t : ℝ),
          E.IsCurve P s t → ContinuousOn P (Icc s t) → E.len P s t ≠ ∞ →
          MapsTo P (Icc s t)
            {z | g.radial z ∈ Icc g.innerRadius g.outerRadius ∧ z ∉ V.openSet} →
          g.radial (P s) = g.innerRadius → g.radial (P t) = g.outerRadius →
          ENNReal.ofReal (a * unit) ≤ E.len P s t ∧
            ∃ u ∈ Icc s t, ∃ v : F,
              ∃ link : Path (E.pt (P u)) (E.pt (HigherDimLFPP.ratPt v)),
                (∀ r, E.val (link r) ∈ g.working ∧ E.val (link r) ∉ V.openSet) ∧
                pathLength link ≤ ENNReal.ofReal C * E.len P s t

/-- SV-12.8 / Lemma 12.14, the augmented-success event clause on a fixed
realization. `good` denotes the very same admissible normalized local test
whose all-point density is supplied separately by SV-12.1. Quantitative
parameters and the raw local units are fixed before any tested arm. -/
def S16AnchoredClippedCoreInput {d : ℕ} {Λ : Type*} (E : ExtMetric (Space d))
    (V : RationalCube d) (geometry : Λ → S16ClippedAnnulusGeometry d)
    (good : Set Λ) (unit : Λ → ℝ) (C H a : ℝ) : Prop :=
  ∀ l ∈ good, 0 < unit l ∧ S16AnchoredClippedCoreEvent E V (geometry l) (unit l) C H a

/-- Lemma 12.1 (paper §12.1, text lines 2185–2191; blueprint SV-11.3, from the
annular density Lemma 2.9 / E-24), the realized all-point shrinking-annulus
conclusion, applied to the admissible augmented local tests of Lemma 12.14
(SV-12.8). (Earlier drafts labelled this "SV-12.1"; blueprint SV-12.1 is the
rational polycube step.) Every boundary anchor has infinitely many successful rational
annuli, pairwise disjoint enlarged buffers, and a positive inner hole about
the anchor. Both the filled outer cube and its working buffer shrink to it. -/
def S16AllPointClippedDensityInput {d : ℕ} {Λ : Type*}
    (V : RationalCube d) (geometry : Λ → S16ClippedAnnulusGeometry d)
    (good : Set Λ) : Prop :=
  ∀ x ∈ frontier V.openSet, ∃ l : ℕ → Λ,
    Function.Injective l ∧
      (∀ n, l n ∈ good ∧ (geometry (l n)).radial x < (geometry (l n)).innerRadius) ∧
      Pairwise (fun m n => Disjoint (geometry (l m)).working (geometry (l n)).working) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop,
        (geometry (l n)).outerFill ∪ (geometry (l n)).working ⊆ Metric.ball x ε

/-- SV-12.3 / Proposition 12.11 (paper lines 2409–2438): the actual internal
distance in every open data buffer is lower semicontinuous for its relative
ambient topology. This is used by SV-16.10–12 only on compact spatial carriers
and compact anchor sets inside the open buffer; no extension by infinity to
the ambient boundary is asserted. -/
def S16InternalLowerSemicontinuityInput {X : Type*} [TopologicalSpace X]
    (E : ExtMetric X) : Prop :=
  ∀ U : Set X, IsOpen U → LowerSemicontinuous (E.internal U)

/-- SV-12.9, first clause (with SV-12 common input 2 / Proposition 12.7, paper
lines 2409–2438: `D`-bounded sets are Euclidean-bounded): the identity
`forget : E.Space → ℝᵈ` is continuous, i.e. the metric topology of the canonical
metric is finer than the Euclidean one. This is the "inverse-modulus bridge"
that SV-16 retains when passing from metric-continuous paths to Euclidean paths.
`LSCMetric.continuous_val_of_bounded_balls` (`Metric/LowerSemicontinuous.lean`)
derives it from Euclidean-bounded unit balls. -/
def S16ForgetContinuityInput {X : Type*} [TopologicalSpace X] (E : ExtMetric X) : Prop :=
  Continuous E.val

end PositiveQMetric
