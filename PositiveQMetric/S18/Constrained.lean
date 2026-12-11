import PositiveQMetric.Metric.Internal
import PositiveQMetric.Field.WhiteNoise
import LQGMetric.Metric.Geodesic

/-!
# SV-18.2: actual constrained geodesics and witness predicates

Lemma 13.29 and the preceding buffered-witness paragraph, paper text lines
4173–4233. All distances use `ExtMetric.internal`, including on closed sets;
all lengths use the shared variation length. The capped predicate has no
unqualified lower bound on its middle length.

The subconstraint lemma is generic: the displayed curve is an arbitrary
extension of the subpath to the smaller carrier. Values outside the parameter
interval have no effect on any length or continuity assertion.
-/

set_option autoImplicit false
noncomputable section
open Set LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric

/-- A minimizing curve in the actual constrained length metric. -/
def ConstrainedGeodesic {X : Type*} (D : ExtMetric X) (K : Set X)
    (P : ℝ → K) (a b : ℝ) : Prop :=
  D.IsCurve (fun t => (P t : X)) a b ∧
    D.len (fun t => (P t : X)) a b = D.internal K (P a, P b)

/-- SV-18.2: a finite constrained minimizer remains minimizing in every smaller
constraint containing the subpath. No existence of other minimizers is used. -/
theorem constrained_geodesic_subconstraint {X : Type*} (D : ExtMetric X)
    {V K : Set X} (hVK : V ⊆ K) (P : ℝ → V) {a b u v : ℝ}
    (hP : ConstrainedGeodesic D K (fun t => ⟨P t, hVK (P t).property⟩) a b)
    (hfinite : D.internal K
      (⟨P a, hVK (P a).property⟩, ⟨P b, hVK (P b).property⟩) ≠ ∞)
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) :
    ConstrainedGeodesic D V P u v := by
  let Q : ℝ → K := fun t => ⟨P t, hVK (P t).property⟩
  have hc : D.IsCurve (fun t => (P t : X)) u v :=
    ⟨huv, hP.1.2.mono (Icc_subset_Icc hau hvb)⟩
  have hwhole : curveLength ((D.internalMetric K).pt ∘ Q) a b =
      edist ((D.internalMetric K).pt (Q a)) ((D.internalMetric K).pt (Q b)) := by
    change (D.internalMetric K).len Q a b = D.internal K (Q a, Q b)
    rw [D.len_internalMetric K Q a b hP.1.2]
    exact hP.2
  have hsub := curveLength_eq_edist_of_subinterval hwhole hfinite hau huv hvb
  change (D.internalMetric K).len Q u v = D.internal K (Q u, Q v) at hsub
  rw [D.len_internalMetric K Q u v hc.2] at hsub
  refine ⟨hc, le_antisymm ?_ ?_⟩
  · exact hsub.le.trans (D.internal_anti hVK (P u) (P v))
  · exact D.internal_le_len V hc (fun _ _ => (P _).property)

/-- SV-18.2: finite constrained infima admit arbitrarily accurate actual curves.
The competitor need not be a geodesic. -/
theorem exists_constrained_curve_lt {X : Type*} (D : ExtMetric X) (K : Set X)
    (p : K × K) {B : ℝ≥0∞} (hB : D.internal K p < B) :
    ∃ (P : ℝ → X) (a b : ℝ), D.IsCurve P a b ∧ MapsTo P (Icc a b) K ∧
      P a = (p.1 : X) ∧ P b = (p.2 : X) ∧ D.len P a b < B := by
  rw [D.internal_eq_iInf_len] at hB
  simpa only [iInf_lt_iff, exists_prop] using hB

/-- The finite chain estimate underlying replacement of disjoint time intervals.
Each link is an actual constrained endpoint distance, so approximating each
link and taking the error to zero never requires an attained path infimum. -/
theorem constrained_chain_le {X : Type*} (D : ExtMetric X) (K : Set X)
    (x : ℕ → K) (n : ℕ) (cost : ℕ → ℝ≥0∞)
    (hc : ∀ i < n, D.internal K (x i, x (i + 1)) ≤ cost i) :
    D.internal K (x 0, x n) ≤ ∑ i ∈ Finset.range n, cost i := by
  exact edist_le_range_sum_of_edist_le
    (f := fun i => (D.internalMetric K).pt (x i)) n (fun {i} hi => hc i hi)

/-- SV-18.2: finitely many finite constrained infima can be approximated by
actual curves with an arbitrarily small *total* error. No internal minimizer
is selected or presumed to exist. -/
theorem exists_finite_constrained_connections {X ι : Type*} [Fintype ι]
    (D : ExtMetric X) (K : Set X) (p : ι → K × K)
    (hfinite : ∀ i, D.internal K (p i) ≠ ∞) {η : ℝ} (hη : 0 < η) :
    ∃ (P : ι → ℝ → X) (a b : ι → ℝ),
      (∀ i, D.IsCurve (P i) (a i) (b i) ∧ MapsTo (P i) (Icc (a i) (b i)) K ∧
        P i (a i) = ((p i).1 : X) ∧ P i (b i) = ((p i).2 : X)) ∧
      (∑ i, D.len (P i) (a i) (b i)) < (∑ i, D.internal K (p i)) + ENNReal.ofReal η := by
  classical
  let ε : ℝ := η / ((Fintype.card ι : ℝ) + 1)
  have hε : 0 < ε := div_pos hη (by positivity)
  have hchoices (i : ι) : ∃ (P : ℝ → X) (a b : ℝ),
      D.IsCurve P a b ∧ MapsTo P (Icc a b) K ∧
        P a = ((p i).1 : X) ∧ P b = ((p i).2 : X) ∧
        D.len P a b < D.internal K (p i) + ENNReal.ofReal ε :=
    exists_constrained_curve_lt D K (p i)
      (ENNReal.lt_add_right (hfinite i) (ENNReal.ofReal_pos.mpr hε).ne')
  choose P a b hcurve hmaps hleft hright hcost using hchoices
  refine ⟨P, a, b, fun i => ⟨hcurve i, hmaps i, hleft i, hright i⟩, ?_⟩
  have hsum : (∑ i, D.len (P i) (a i) (b i)) ≤
      (∑ i, D.internal K (p i)) + ENNReal.ofReal ((Fintype.card ι : ℝ) * ε) := by
    calc
      _ ≤ ∑ i, (D.internal K (p i) + ENNReal.ofReal ε) :=
        Finset.sum_le_sum fun i _ => (hcost i).le
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ENNReal.ofReal_mul (by positivity : 0 ≤ (Fintype.card ι : ℝ)),
          ENNReal.ofReal_natCast]
  have htotal : (Fintype.card ι : ℝ) * ε < η := by
    dsimp [ε]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : 0 < (Fintype.card ι : ℝ) + 1)).mpr
    nlinarith
  exact hsum.trans_lt (ENNReal.add_lt_add_left
    (by exact ENNReal.sum_ne_top.mpr (fun i _ => hfinite i))
    ((ENNReal.ofReal_lt_ofReal_iff hη).mpr htotal))

/-- The paper's cubical radius; the `Space d` norm itself remains Euclidean. -/
def cubicalRadius {d : ℕ} (x : Space d) : ℝ := ‖fun i : Fin d => x i‖

/-- The closed annular constraint in the literal capped predicate. -/
def cappedConstraint {d : ℕ} (z : Space d) (r : ℝ) : Set (Space d) :=
  {x | r / 4 ≤ cubicalRadius (x - z) ∧ cubicalRadius (x - z) ≤ 4 * r}

/-- The buffered witness of the paragraph preceding Lemma 13.29. All margins
are explicit; they are deterministic normalized geometric data. -/
def BufferedWitness {X : Type*} [MetricSpace X] (A B : ExtMetric X)
    (K : Set X) (c s aBuf ABuf ρBuf ρEnd : ℝ) : Prop :=
  0 < ρBuf ∧ 0 < ρEnd ∧
    ∃ (L : ℝ) (P : ℝ → K),
      0 < aBuf * s ∧ aBuf * s ≤ L ∧ L ≤ ABuf * s ∧
      ConstrainedGeodesic A K P 0 L ∧
      HasUnitSpeedOn (A.pt ∘ fun t => (P t : X)) (Icc 0 L) ∧
      ContinuousOn (fun t => (P t : X)) (Icc 0 L) ∧
      ENNReal.ofReal c * ENNReal.ofReal L < B.internal K (P 0, P L) ∧
      (∀ t ∈ Icc 0 L, ∀ y ∉ K, ρBuf ≤ dist (P t : X) y) ∧
      ∀ t ∈ Icc (L / 4) (3 * L / 4),
        ρEnd ≤ dist (P t : X) (P 0) ∧ ρEnd ≤ dist (P t : X) (P L)

/-- The literal capped witness of Lemma 13.29. Its lower middle-crossing bound
is a separate regularity event, as required by SV-18.2 and SV-18.5. The
parent is parametrized on an arbitrary interval `[a,b]` by `A`-arclength
(the predicate is invariant under time shifts, so this is the paper's parent
"of length at most `AH s`"); `P` takes values in the closed constraint
`K_{z,r}` at every time. -/
def CappedWitness {d : ℕ} (A B : ExtMetric (Space d))
    (z : Space d) (r c s AH : ℝ) : Prop :=
  ∃ (a b : ℝ) (P : ℝ → cappedConstraint z r) (u v : ℝ),
    a ≤ b ∧ ConstrainedGeodesic A (cappedConstraint z r) P a b ∧
    HasUnitSpeedOn (A.pt ∘ fun t => (P t : Space d)) (Icc a b) ∧
    ContinuousOn (fun t => (P t : Space d)) (Icc a b) ∧
    b - a ≤ AH * s ∧
    cubicalRadius ((P a : Space d) - z) = r / 2 ∧
    cubicalRadius ((P b : Space d) - z) = 3 * r ∧
    a ≤ u ∧ u < v ∧ v ≤ b ∧
    cubicalRadius ((P u : Space d) - z) = r ∧
    cubicalRadius ((P v : Space d) - z) = 2 * r ∧
    (∀ t ∈ Icc u v, r ≤ cubicalRadius ((P t : Space d) - z) ∧
      cubicalRadius ((P t : Space d) - z) ≤ 2 * r) ∧
    ENNReal.ofReal c * A.len (fun t => (P t : Space d)) u v <
      B.internal (cappedConstraint z r) (P u, P v)

/-- The literal lower crossing event of the middle shell of `(z,r)`: every
pair of points on the inner and outer middle boundaries is `A`-separated by
at least `aH s` (the source's lower crossing quantile). -/
def MiddleShellLowerCrossing {d : ℕ} (A : ExtMetric (Space d)) (z : Space d)
    (r m : ℝ) : Prop :=
  ∀ x y : Space d, cubicalRadius (x - z) = r → cubicalRadius (y - z) = 2 * r →
    ENNReal.ofReal m ≤ A (x, y)

/-- The local label of SV-18.5 at the point `x` and level `j` (radius `64^j`):
some site `z` with `ρ(x-z) < r/2` has no capped witness at threshold `c` and
the middle-shell lower crossing bound `aH s_r(z)`. `s r z` is the raw unit
`s_r(z)`. -/
def LocalLabel {d : ℕ} (A B : ExtMetric (Space d)) (s : ℝ → Space d → ℝ)
    (c aH AH : ℝ) (x : Space d) (j : ℤ) : Prop :=
  ∃ z : Space d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
    ¬ CappedWitness A B z ((64 : ℝ) ^ j) c (s ((64 : ℝ) ^ j) z) AH ∧
    MiddleShellLowerCrossing A z ((64 : ℝ) ^ j) (aH * s ((64 : ℝ) ^ j) z)

/-- The span envelope of Lemma 13.14 at the point `x` and radius `r` for the
path `P` on `[0,L]`: for every site `z` with `ρ(x-z) < r/2`, the
first-to-last visit span of the closed ball `{ρ(·-z) ≤ 3r}` is at most
`AH s_r(z)`. -/
def SpanGood {d : ℕ} (s : ℝ → Space d → ℝ) (AH : ℝ) (P : ℝ → Space d) (L : ℝ)
    (x : Space d) (r : ℝ) : Prop :=
  ∀ z : Space d, cubicalRadius (x - z) < r / 2 →
    ∀ t₁ ∈ Icc 0 L, ∀ t₂ ∈ Icc 0 L, cubicalRadius (P t₁ - z) ≤ 3 * r →
      cubicalRadius (P t₂ - z) ≤ 3 * r → t₂ - t₁ ≤ AH * s r z

end PositiveQMetric

#print axioms PositiveQMetric.constrained_geodesic_subconstraint
#print axioms PositiveQMetric.exists_constrained_curve_lt
#print axioms PositiveQMetric.constrained_chain_le
#print axioms PositiveQMetric.exists_finite_constrained_connections
