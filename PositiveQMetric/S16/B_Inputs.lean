import PositiveQMetric.S16.Span
import Mathlib.Data.Fintype.BigOperators

/-!
# Backward interfaces for SV-16.17

Proposition 13.19, paper pp. 68–69, source lines 3611–3685.
The three `…Input` declarations below are pending earlier blueprint conclusions,
explicitly permitted by packet PR-SV-16-B. They are propositions, not axioms.
Their producers are SV-16.15 and SV-16.16. In particular this file does not
assert or prove the wall/contact construction of SV-16.12.

A replacement records an actual finite `E` curve and its original endpoint
labels. Coverage is coverage by paid closed original intervals: the endpoints
of an inserted curve are paid contacts, rather than unpaid retained visits.
Lengths are converted to real numbers only for curves certified finite.
-/

set_option autoImplicit false
noncomputable section

open Set
open scoped ENNReal BigOperators

namespace PositiveQMetric

/-- Literal original-time surgery data. No avoidance, coverage or cost bound
is assumed as a field; these are separate conclusions of restoration. -/
structure S16BOriginalLedger {X : Type*} (E : ExtMetric X)
    (P : ℝ → X) (a b : ℝ) where
  count : ℕ
  left : Fin count → ℝ
  right : Fin count → ℝ
  curve : Fin count → ℝ → X
  start : Fin count → ℝ
  finish : Fin count → ℝ
  left_mem : ∀ i, left i ∈ Icc a b
  right_mem : ∀ i, right i ∈ Icc a b
  ordered : ∀ i j, i < j → right i ≤ left j
  interval : ∀ i, left i ≤ right i
  isCurve : ∀ i, E.IsCurve (curve i) (start i) (finish i)
  finite_length : ∀ i, E.len (curve i) (start i) (finish i) ≠ ∞
  source : ∀ i, curve i (start i) = P (left i)
  target : ∀ i, curve i (finish i) = P (right i)

namespace S16BOriginalLedger

variable {X : Type*} {E : ExtMetric X} {P : ℝ → X} {a b : ℝ}

/-- Sum of original `E` lengths, justified by `finite_length`. -/
def insertedCost (L : S16BOriginalLedger E P a b) : ℝ :=
  ∑ i, (E.len (L.curve i) (L.start i) (L.finish i)).toReal

/-- Original times already charged to inserted paths. -/
def paidTimes (L : S16BOriginalLedger E P a b) : Set ℝ :=
  ⋃ i, Icc (L.left i) (L.right i)

/-- Every original visit to the specified carrier is in a paid interval. -/
def Covers (L : S16BOriginalLedger E P a b) (K : Set X) : Prop :=
  ∀ t ∈ Icc a b, P t ∈ K → t ∈ L.paidTimes

/-- All actual replacement curves lie in the specified local buffer. -/
def InRegion (L : S16BOriginalLedger E P a b) (W : Set X) : Prop :=
  ∀ i, MapsTo (L.curve i) (Icc (L.start i) (L.finish i)) W

/-- A prior insertion is retained whole, or swallowed whole by a new deletion.
This is a condition on original labels, not on a new parametrization. -/
def KeepsOrSwallows (L old : S16BOriginalLedger E P a b) : Prop :=
  ∀ j, (∀ i, old.right j ≤ L.left i ∨ L.right i ≤ old.left j) ∨
    ∃ i, L.left i ≤ old.left j ∧ old.right j ≤ L.right i

/-- New deletion endpoints lie on retained original pieces. -/
def OriginalEndpoints (L old : S16BOriginalLedger E P a b) : Prop :=
  ∀ i j, L.left i ∉ Ioo (old.left j) (old.right j) ∧
    L.right i ∉ Ioo (old.left j) (old.right j)

/-- In a hybrid only original visits not paid by earlier insertions remain. -/
def CoversRemaining (L old : S16BOriginalLedger E P a b) (K : Set X) : Prop :=
  ∀ t ∈ Icc a b, P t ∈ K → t ∉ old.paidTimes → t ∈ L.paidTimes

end S16BOriginalLedger

/-- The original path class of Proposition 13.19. Its finite length and
continuity use `D.Space`; the span is the actual weighted first-to-last span. -/
def S16BAdmissibleOriginalPath {X : Type*} (D : ExtMetric X)
    (w : X → ℝ) (W : Set X) (A : ℝ) (P : ℝ → X) (a b : ℝ) : Prop :=
  D.IsCurve P a b ∧ D.len P a b ≠ ∞ ∧ P a ∉ W ∧ P b ∉ W ∧
    D.weightedVisitSpan w P a b W ≤ ENNReal.ofReal A

/-- Literal active interval and actual finite shortcut of SV-16.14.
Both the original interval and the shortcut are inside `U`. -/
def S16BActiveWitness {X : Type*} (D E : ExtMetric X) (w : X → ℝ)
    (U : Set X) (threshold c₁ : ℝ) (P : ℝ → X) (a b : ℝ) : Prop :=
  ∃ s t : ℝ, a ≤ s ∧ s < t ∧ t ≤ b ∧ MapsTo P (Icc s t) U ∧
    ENNReal.ofReal threshold < D.weightedLen w P s t ∧
    ∃ (Q : ℝ → X) (q₀ q₁ : ℝ), E.IsCurve Q q₀ q₁ ∧
      E.len Q q₀ q₁ ≠ ∞ ∧ MapsTo Q (Icc q₀ q₁) U ∧
      Q q₀ = P s ∧ Q q₁ = P t ∧
      E.weightedLen w Q q₀ q₁ < ENNReal.ofReal c₁ * D.weightedLen w P s t

/-- SV-16.15, exactly the inactive restoration conclusion: at most `n`
ordered original intervals, actual paths in their respective gate buffers,
coverage of the compact carrier and the inserted original-`E` cost bound.
`budget` is the already fixed finite sum `∑ i (2δ + lengthE Kᵢ)`, below ε₀. -/
def S16BInactiveRestorationInput {X I : Type*} [Fintype I]
    (D E : ExtMetric X) (w : X → ℝ) (W U K : Set X) (gate : I → Set X)
    (A threshold c₁ budget : ℝ) : Prop :=
  ∀ (P : ℝ → X) (a b : ℝ), S16BAdmissibleOriginalPath D w W A P a b →
    ¬ S16BActiveWitness D E w U threshold c₁ P a b →
    ∃ L : S16BOriginalLedger E P a b, L.count ≤ Fintype.card I ∧
      L.Covers K ∧ (∃ label : Fin L.count → I, Function.Injective label ∧
        ∀ i, MapsTo (L.curve i) (Icc (L.start i) (L.finish i)) (gate (label i))) ∧
      L.insertedCost < budget

/-- SV-16.16, general restoration: for the same admissible original class,
one replacement suffices, with original-`E` cost at most `2δ + L_T + 1`.
There is no inactive hypothesis and no length assertion about inserted arms. -/
def S16BGeneralRestorationInput {X : Type*} (D E : ExtMetric X) (w : X → ℝ)
    (W K : Set X) (A δ L_T : ℝ) : Prop :=
  ∀ (P : ℝ → X) (a b : ℝ), S16BAdmissibleOriginalPath D w W A P a b →
    ∃ L : S16BOriginalLedger E P a b, L.count ≤ 1 ∧ L.Covers K ∧
      L.InRegion W ∧ L.insertedCost ≤ 2 * δ + L_T + 1

/-- SV-16.16, disjoint-profile and finite original-contact hybrid stability.
An arbitrary extra profile zero on `W` includes every finite sum supported
in working regions disjoint from `W`. Prior actual paths avoid `W`; new
intervals keep or swallow each of them whole and retain original endpoints.
The span cap belongs to the combined weight of the ORIGINAL path. -/
def S16BDisjointHybridStability {X : Type*} (D E : ExtMetric X) (f : X → ℝ)
    (W U K : Set X) (ξ A threshold c₁ ε₀ δ L_T : ℝ) : Prop :=
  ∀ g : X → ℝ, (∀ x ∈ W, g x = 0) →
    ∀ (P : ℝ → X) (a b : ℝ),
      S16BAdmissibleOriginalPath D (fun x => Real.exp (-ξ * (f x + g x))) W A P a b →
      ∀ old : S16BOriginalLedger E P a b, old.InRegion Wᶜ →
        (S16BActiveWitness D E (fun x => Real.exp (-ξ * (f x + g x)))
            U threshold c₁ P a b ∨
          ∃ L : S16BOriginalLedger E P a b, L.CoversRemaining old K ∧
            L.InRegion W ∧ L.OriginalEndpoints old ∧ L.KeepsOrSwallows old ∧
            L.insertedCost < ε₀) ∧
        ∃ L : S16BOriginalLedger E P a b, L.CoversRemaining old K ∧
          L.InRegion W ∧ L.OriginalEndpoints old ∧ L.KeepsOrSwallows old ∧
          L.insertedCost ≤ 2 * δ + L_T + 1

/-- Named pending conclusion of SV-16.16. Its body is exactly the literal
hybrid stability formula above; this alias asserts no theorem. -/
def S16BDisjointHybridInput {X : Type*} (D E : ExtMetric X) (f : X → ℝ)
    (W U K : Set X) (ξ A threshold c₁ ε₀ δ L_T : ℝ) : Prop :=
  S16BDisjointHybridStability D E f W U K ξ A threshold c₁ ε₀ δ L_T

/-- The general pointwise original-gate reading used in SV-16.12: before
and after a carrier visit, each original subwindow ending outside `W` has
an actual gate contact. This is the outer-wall/leaf-chart consequence of
SV-16.10 and SV-16.12.1, without the same-leaf restriction of inactivity. -/
def S16BGeneralContactReadingInput {X : Type*} (P : ℝ → X) (a b : ℝ)
    (W K : Set X) (C : Set ℝ) : Prop :=
  (∀ t ∈ Icc a b, P t ∈ K → ∀ r ∈ Icc a t, P r ∉ W →
    ∃ s ∈ C, r ≤ s ∧ s ≤ t) ∧
  (∀ t ∈ Icc a b, P t ∈ K → ∀ r ∈ Icc t b, P r ∉ W →
    ∃ s ∈ C, t ≤ s ∧ s ≤ r)

/-- SV-16.12.3's same-leaf original bracketing, with the fresh readings
used by SV-16.15: start at an exterior original label or an actual contact
of another gate. The outgoing reading can stop at any exterior original
label. Arbitrary points outside a gate are NOT asserted to be contacts. -/
def S16BInactiveContactReadingInput {X I : Type*} (P : ℝ → X) (a b : ℝ)
    (W K : Set X) (C : I → Set ℝ)
    (label : {t | t ∈ Icc a b ∧ P t ∈ K} → I) : Prop :=
  (∀ t : {t | t ∈ Icc a b ∧ P t ∈ K}, ∀ r ∈ Icc a (t : ℝ),
    (P r ∉ W ∨ ∃ j, j ≠ label t ∧ r ∈ C j) →
      ∃ s ∈ C (label t), r ≤ s ∧ s ≤ (t : ℝ)) ∧
  (∀ t : {t | t ∈ Icc a b ∧ P t ∈ K}, ∀ r ∈ Icc (t : ℝ) b,
    P r ∉ W → ∃ s ∈ C (label t), (t : ℝ) ≤ s ∧ s ≤ r)

/-- Backward input from SV-16.6/10/12, expanded to LOCAL conclusions only:
closed original contact sets, actual gate-to-gate connectors along short
stubs, the full-tree internal upper bound, and general/inactive original
contact readings. The connector clauses are the two accesses plus the
unique tree/stub route, not a restoration assertion. No finite deletion
list, paid length sum, hybrid stability or local contract occurs here.

This adapter remains a producing obligation: in particular the fresh
reading clauses must be proved from the actual original-arm charts and
wall routing. Pointwise access to a Euclidean-near point is insufficient.
-/
def S16BLocalContactDataInput {X I : Type*} [Fintype I]
    (D E : ExtMetric X) (w : X → ℝ) (W U K : Set X) (gate : I → Set X)
    (A threshold c₁ δ L_T : ℝ) (stub : I → ℝ) : Prop :=
  ∀ (P : ℝ → X) (a b : ℝ), S16BAdmissibleOriginalPath D w W A P a b →
    ∃ C : I → Set ℝ,
      (∀ i, IsCompact (C i)) ∧ (∀ i, C i ⊆ Icc a b) ∧
      Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      (∀ i t, t ∈ C i → P t ∈ W) ∧
      S16BGeneralContactReadingInput P a b W K (⋃ i, C i) ∧
      (∀ s (hs : s ∈ ⋃ i, C i) t (ht : t ∈ ⋃ i, C i)
        (hPs : P s ∈ W) (hPt : P t ∈ W),
          E.internal W (⟨P s, hPs⟩, ⟨P t, hPt⟩) ≤ ENNReal.ofReal (2 * δ + L_T)) ∧
      (¬ S16BActiveWitness D E w U threshold c₁ P a b →
        ∃ label : {t | t ∈ Icc a b ∧ P t ∈ K} → I,
          S16BInactiveContactReadingInput P a b W K C label) ∧
      (∀ i s, s ∈ C i → ∀ t, t ∈ C i → s ≤ t →
        ∃ Q : Path (E.pt (P s)) (E.pt (P t)),
          (∀ u, E.val (Q u) ∈ gate i) ∧
          LQGMetric.MetricGeometry.pathLength Q < ENNReal.ofReal (2 * δ + stub i))

end PositiveQMetric
