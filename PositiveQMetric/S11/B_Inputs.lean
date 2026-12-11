import PositiveQMetric.Metric.LowerSemicontinuous
import PositiveQMetric.S12.RationalCube
import Mathlib.Analysis.Convex.Hull
import PositiveQMetric.S11.NetworksReduction
import SupercriticalLQGUniqueness.Frozen.LSCTendsto

/-!
# Explicit predecessor inputs for the backward SV-11 prover

These are conditional internal interfaces, not closed source theorems. The
SV-11.3, .14, .15 and .20 clauses below are the conclusions used in SV-11.23
(Lemma 12.10, PDF p. 45, text lines 2397–2407). No literature is assumed.

There is not yet a shared rational-annulus carrier. Its index type and literal
inner/outer rational cubes and compact working sets are therefore parameters.
The band is the closed outer cube minus the open inner cube. The elementary convex-hull geometry of the band is proved in B_23,
rather than assumed as an additional construction input.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal

namespace PositiveQMetric.S11

/-- The literal closed wider band used by a fixed cubical annular template. -/
def B_band {d : ℕ} (inner outer : RationalCube d) : Set (Space d) :=
  outer.closedSet \ inner.openSet

/-- A finite metric-continuous arm crossing the two boundary levels, in either
orientation. Its interval, continuity and partition length are the shared API. -/
def B_IsArm {d : ℕ} (D : ExtMetric (Space d)) (inner outer : RationalCube d)
    (P : ℝ → Space d) (a b : ℝ) : Prop :=
  D.IsCurve P a b ∧ D.len P a b < ∞ ∧
  MapsTo P (Icc a b) (B_band inner outer) ∧
  ((P a ∈ frontier inner.openSet ∧ P b ∈ frontier outer.openSet) ∨
    (P b ∈ frontier inner.openSet ∧ P a ∈ frontier outer.openSet))

/-- SV-11.3, deterministic all-point finite-annulus conclusion on Ωgood:
for every x, N and positive r, N successful annuli have inner holes containing
x, enlarged working sets inside the cube at x of radius r, and pairwise
disjoint enlarged working sets. Openness supplies positive inner clearance. -/
def B_AnnularDensityInput {d : ℕ} {A : Type*}
    (inner : A → RationalCube d) (work : A → Set (Space d)) (success : A → Prop) : Prop :=
  ∀ (x : Space d) (N : ℕ) (r : ℝ), 0 < r →
    ∃ ann : Fin N → A,
      (∀ i, success (ann i)) ∧ (∀ i, x ∈ (inner (ann i)).openSet) ∧
      (∀ i, work (ann i) ⊆ HigherDimLFPP.DGZ.obox x r) ∧
      Pairwise (fun i j => Disjoint (work (ann i)) (work (ann j)))

/-- SV-11.14, finite-pair geodesic clause: there is a metric-continuous
geodesic on [0,1] with exact speed D(x,y). The prelimit-realization clause is
not needed by the germ argument and is not assumed here. -/
def B_GeodesicInput {d : ℕ} (D : ExtMetric (Space d)) : Prop :=
  ∀ x y, D (x, y) < ∞ → ∃ P : ℝ → Space d,
    D.IsCurve P 0 1 ∧ P 0 = x ∧ P 1 = y ∧ D.len P 0 1 = D (x, y) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      D (P s, P t) = D (x, y) * ENNReal.ofReal |s - t|

/-- SV-11.15, Euclidean-bounded metric-ball clause, at every finite radius.
No whole-space ordinary metric or metric properness is assumed. -/
def B_BoundedBallsInput {d : ℕ} (D : ExtMetric (Space d)) : Prop :=
  ∀ (x : Space d) (R : ℝ), 0 ≤ R →
    Bornology.IsBounded {y : Space d | D (x, y) ≤ ENNReal.ofReal R}

/-- SV-11.20, actual confined all-arm connector conclusion: contact parameters
and a metric-continuous path in the compact working set with cost at most
C0 times the sum of arm lengths, simultaneously for every finite arm pair.
The single realization is fixed before any of these paths are chosen. -/
def B_ActualConnectorInput {d : ℕ} {A : Type*} (D : ExtMetric (Space d))
    (inner outer : A → RationalCube d) (work : A → Set (Space d))
    (success : A → Prop) (C0 : ℝ≥0) : Prop :=
  ∀ (ann : A), success ann →
    ∀ (P R : ℝ → Space d) (a b c e : ℝ),
      B_IsArm D (inner ann) (outer ann) P a b →
      B_IsArm D (inner ann) (outer ann) R c e →
      ∃ s ∈ Icc a b, ∃ t ∈ Icc c e,
        ∃ γ : Path (D.pt (P s)) (D.pt (R t)),
          (∀ u, D.val (γ u) ∈ work ann) ∧
          LQGMetric.MetricGeometry.pathLength γ ≤
            (C0 : ℝ≥0∞) * (D.len P a b + D.len R c e)

/-- A finite list of labelled abstract graph types, including the empty and
singleton cases. The two spare vertices only simplify the finite code; the
sharp SV-11.21 bounds remain explicit in B_ReducedNetworkInput below. -/
abbrev B_NetworkCode (k : ℕ) :=
  Σ n : Fin (2 * k + 1), SimpleGraph (Fin n.val) × (Fin k → Fin n.val)

/-- SV-11.21: reduction to bounded labelled finite type, preserving all marked
locations and a single sum of edge budgets. Marked degree-two vertices remain.
The provider `reduced_network_input` in NetworksNormalize now proves this
interface; it is not a conclusion assumed by the reduced limit export. -/
def B_ReducedNetworkInput {d : ℕ} : Prop := by
  classical
  exact
    ∀ (E : ExtMetric (Space d)) (K : Set (Space d)) (v : ℕ)
      (loc : Fin v → Space d) (net : FinitePathNetwork E K loc)
      (k : ℕ) (contact : Fin k → Fin v),
      (∀ i, contact i ∈ net.vertices) →
      ∃ (code : B_NetworkCode k) (loc' : Fin code.1.val → Space d)
        (red : FinitePathNetwork E K loc'),
        red.vertices = Finset.univ ∧ red.graph = code.2.1 ∧ red.graph.IsAcyclic ∧
        (∀ i, loc' (code.2.2 i) = loc (contact i)) ∧ red.total ≤ net.total ∧
        (2 ≤ k → code.1.val ≤ 2 * k - 2 ∧ red.graph.edgeFinset.card ≤ 2 * k - 3) ∧
        (k ≤ 1 → code.1.val ≤ k) ∧
        (Finset.univ \ Finset.univ.image code.2.2).card ≤ k - 2

/-- SV-11.19 / Lemma 12.8: full path recovery on the original compact
interval, in any prescribed open neighborhood, retaining rational endpoints.
It includes constant paths at singular points. -/
def B_FinitePathRecoveryInput {d : ℕ} (D : ExtMetric (Space d))
    (Dn : ℕ → ExtMetric (Space d)) : Prop :=
  ∀ (P : ℝ → Space d) (a b : ℝ), D.IsCurve P a b → D.len P a b < ∞ →
    ∀ O : Set (Space d), IsOpen O → MapsTo P (Icc a b) O →
    ∃ Pn : ℕ → ℝ → Space d,
      (∀ n, (Dn n).IsCurve (Pn n) a b ∧ (Dn n).len (Pn n) a b < ∞ ∧
        MapsTo (Pn n) (Icc a b) O) ∧
      TendstoUniformlyOn Pn P atTop (Icc a b) ∧
      Tendsto (fun n => (Dn n).len (Pn n) a b) atTop (𝓝 (D.len P a b)) ∧
      (∀ q : Fin d → ℚ, P a = HigherDimLFPP.ratPt q → ∀ n, Pn n a = P a) ∧
      (∀ q : Fin d → ℚ, P b = HigherDimLFPP.ratPt q → ∀ n, Pn n b = P b)

/-- The all-outcomes prelimit network conclusion of 8.2 / 11.1(4), in its
actual upstream units. The same M_n serves every finite arm family and is
charged once. No capped success bit or independence assumption occurs. -/
def B_PrelimitCoreNetworkInput {d : ℕ} (Dn : ℕ → ExtMetric (Space d))
    (inner outer : RationalCube d) (K : Set (Space d))
    (αn Mn : ℕ → ℝ≥0∞) : Prop :=
  ∀ᶠ n in atTop, ∀ (k : ℕ) (P : Fin k → ℝ → Space d) (a b : Fin k → ℝ),
    (∀ i, B_IsArm (Dn n) inner outer (P i) (a i) (b i)) →
    ∃ (v : ℕ) (loc : Fin v → Space d) (net : FinitePathNetwork (Dn n) K loc)
      (contact : Fin k → Fin v) (τ : Fin k → ℝ),
      (∀ i, contact i ∈ net.vertices ∧ τ i ∈ Icc (a i) (b i) ∧ loc (contact i) = P i (τ i)) ∧
      net.total ≤ αn n * ∑ i, (Dn n).len (P i) (a i) (b i) + Mn n

/-- SV-11.7, the lower/recovery epigraph convergence conclusion. -/
def B_EpigraphInput {d : ℕ} (D : ExtMetric (Space d))
    (Dn : ℕ → ExtMetric (Space d)) : Prop :=
  SupercriticalLQGUniqueness.LSCTendsto
    (fun n p => (Dn n p : EReal)) (fun p => (D p : EReal))

end PositiveQMetric.S11
