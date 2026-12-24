import ThickPoints.StatementDim

/-!
# C5: the dimension bound by slices along rational coordinate planes — statements

* `StSlices` (C5): if every slice of `S ⊆ ℝ^d` by a rational coordinate `j`-plane
  `{x | x_i = q_i for i ∈ I}`, `|I| = d - j`, lies in a countable union of compact totally disconnected sets,
  then every subset of `S` has covering dimension at most `d - j`.
* `StCountableUnion`: every subset of a countable union of compact totally disconnected subsets of `ℝ^d` has
  covering dimension at most `0` (Corollary 3.3; the case `j = d`).
* `StSlicesTwo`: the case `j = 2`: planar slices give the bound `d - 2`.
* `StPlanes`: the form with parametrized planes: the hypothesis is about the preimages of `S` under the maps
  `planeMap e q : ℝ^j → ℝ^d`, `e : Fin j ↪ Fin d`, `q ∈ ℚ^d`.

The proofs are in `DcMain.lean` (from C3 and C4) and `DcFinal.lean` (without hypotheses).
-/

open Set

namespace ThickPoints.Dc

/-- **C5.** Bound by slices along rational coordinate `j`-planes. -/
def StSlices : Prop :=
  ∀ {d j : ℕ}, j ≤ d → ∀ {S : Set (EuclideanSpace ℝ (Fin d))},
    (∀ (I : Finset (Fin d)) (q : Fin d → ℚ), I.card = d - j → ∃ K : ℕ → Set (EuclideanSpace ℝ (Fin d)),
      (∀ n, IsCompact (K n) ∧ IsTotallyDisconnected (K n)) ∧ S ∩ {x | ∀ i ∈ I, x i = q i} ⊆ ⋃ n, K n) →
    ∀ {T : Set (EuclideanSpace ℝ (Fin d))}, T ⊆ S → coveringDim T ≤ (d - j : ℕ)

/-- **Corollary (`j = d`)**, used in Corollary 3.3 of the paper. -/
def StCountableUnion : Prop :=
  ∀ {d : ℕ} {K : ℕ → Set (EuclideanSpace ℝ (Fin d))},
    (∀ n, IsCompact (K n) ∧ IsTotallyDisconnected (K n)) →
    ∀ {T : Set (EuclideanSpace ℝ (Fin d))}, T ⊆ ⋃ n, K n → coveringDim T ≤ 0

/-- **Corollary (`j = 2`)**, used for the union of the positive levels. -/
def StSlicesTwo : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {S : Set (EuclideanSpace ℝ (Fin d))},
    (∀ (I : Finset (Fin d)) (q : Fin d → ℚ), I.card = d - 2 → ∃ K : ℕ → Set (EuclideanSpace ℝ (Fin d)),
      (∀ n, IsCompact (K n) ∧ IsTotallyDisconnected (K n)) ∧ S ∩ {x | ∀ i ∈ I, x i = q i} ⊆ ⋃ n, K n) →
    ∀ {T : Set (EuclideanSpace ℝ (Fin d))}, T ⊆ S → coveringDim T ≤ (d - 2 : ℕ)

/-- The rational coordinate plane `ℝ^j → ℝ^d` which puts `u_k` at the place `e k` and `q_i` at the other places. -/
noncomputable def planeMap {d j : ℕ} (e : Fin j ↪ Fin d) (q : Fin d → ℚ) (u : EuclideanSpace ℝ (Fin j)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (Function.extend e (fun k => u k) fun i => (q i : ℝ))

/-- **C5 with parametrized planes**: the slices are sets in `ℝ^j`. -/
def StPlanes : Prop :=
  ∀ {d j : ℕ}, j ≤ d → ∀ {S : Set (EuclideanSpace ℝ (Fin d))},
    (∀ (e : Fin j ↪ Fin d) (q : Fin d → ℚ), ∃ K : ℕ → Set (EuclideanSpace ℝ (Fin j)),
      (∀ n, IsCompact (K n) ∧ IsTotallyDisconnected (K n)) ∧ planeMap e q ⁻¹' S ⊆ ⋃ n, K n) →
    ∀ {T : Set (EuclideanSpace ℝ (Fin d))}, T ⊆ S → coveringDim T ≤ (d - j : ℕ)

end ThickPoints.Dc
