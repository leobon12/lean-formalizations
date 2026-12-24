import ThickPoints.StatementDim

/-!
# Statements of the steps C3 and C4 (zero-dimensional sum, decomposition)

`StC3`: a normal space which is a countable union of closed subsets of covering dimension at most zero
has covering dimension at most zero. `StC4`: a (pseudo-)metric space which is a union of `n + 1` subsets
of covering dimension at most zero has covering dimension at most `n`. The other statements are the
forms in which these two are used. They are proved in `ThickPoints.DbMain`.
-/

open Set Topology TopologicalSpace

namespace ThickPoints.Db

universe u

/-- **C3.** Countable closed sum theorem in dimension zero. Second countability is not needed. -/
def StC3 : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y] [NormalSpace Y] (A : ℕ → Set Y), (∀ n, IsClosed (A n)) →
    (∀ n, coveringDim (A n) ≤ 0) → ⋃ n, A n = univ → coveringDim Y ≤ 0

/-- **C4.** A union of `n + 1` arbitrary subsets of dimension at most zero has dimension at most `n`. -/
def StC4 : Prop :=
  ∀ (X : Type u) [PseudoEMetricSpace X] (n : ℕ) (A : Fin (n + 1) → Set X), ⋃ i, A i = univ →
    (∀ i, coveringDim (A i) ≤ 0) → coveringDim X ≤ n

/-- Dimension at most zero means: every finite open cover has a pairwise disjoint open shrinking
with the same indices. -/
def StShrink : Prop :=
  ∀ (X : Type u) [TopologicalSpace X], coveringDim X ≤ 0 ↔
    ∀ (m : ℕ) (U : Fin m → Set X), (∀ l, IsOpen (U l)) → ⋃ l, U l = univ →
      ∃ V : Fin m → Set X, (∀ l, IsOpen (V l)) ∧ (∀ l, V l ⊆ U l) ∧ ⋃ l, V l = univ ∧
        Pairwise (Function.onFun Disjoint V)

/-- A Lindelöf space (for example a second countable one) with a basis of clopen sets has covering
dimension at most zero. -/
def StClopenBasis : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [LindelofSpace X], IsTopologicalBasis {s : Set X | IsClopen s} →
    coveringDim X ≤ 0

/-- C3 with the hypothesis "basis of clopen sets" and the conclusion "disjoint shrinking". -/
def StC3Basis : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y] [NormalSpace Y] [SecondCountableTopology Y] (A : ℕ → Set Y),
    (∀ n, IsClosed (A n)) → (∀ n, HasSmallInductiveDimensionLT (A n) 1) → ⋃ n, A n = univ →
    ∀ (m : ℕ) (U : Fin m → Set Y), (∀ l, IsOpen (U l)) → ⋃ l, U l = univ →
      ∃ V : Fin m → Set Y, (∀ l, IsOpen (V l)) ∧ (∀ l, V l ⊆ U l) ∧ ⋃ l, V l = univ ∧
        Pairwise (Function.onFun Disjoint V)

/-- C3 for a subset `S` of a space: the pieces are `S ∩ A n` with `A n` closed. -/
def StC3Set : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y] (S : Set Y) [NormalSpace S] (A : ℕ → Set Y),
    (∀ n, IsClosed (A n)) → (∀ n, coveringDim ↥(S ∩ A n) ≤ 0) → S ⊆ ⋃ n, A n → coveringDim S ≤ 0

/-- C4 for a subset `S` of a metric space: the pieces are `S ∩ A i`. -/
def StC4Set : Prop :=
  ∀ (X : Type u) [PseudoEMetricSpace X] (S : Set X) (n : ℕ) (A : Fin (n + 1) → Set X),
    S ⊆ ⋃ i, A i → (∀ i, coveringDim ↥(S ∩ A i) ≤ 0) → coveringDim S ≤ n

end ThickPoints.Db
