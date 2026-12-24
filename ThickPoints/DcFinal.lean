import ThickPoints.DcMain
import ThickPoints.DbMain

/-!
# C5 without hypotheses

`coveringDim_le_of_slices` (C5), `coveringDim_le_zero_of_subset_iUnion` (the case `j = d`),
`coveringDim_le_of_slices_two` (the case `j = 2`), `coveringDim_le_of_planes` (parametrized planes).
-/

open Set Topology

namespace ThickPoints.Dc

theorem stSlices : StSlices := stSlices_of Db.stC3 Db.stClopenBasis Db.stC4
theorem stCountableUnion : StCountableUnion := stCountableUnion_of Db.stC3 Db.stClopenBasis
theorem stSlicesTwo : StSlicesTwo := stSlicesTwo_of Db.stC3 Db.stClopenBasis Db.stC4
theorem stPlanes : StPlanes := stPlanes_of Db.stC3 Db.stClopenBasis Db.stC4

/-- **C5.** If every slice of `S` by a rational coordinate `j`-plane lies in a countable union of compact totally
disconnected sets, every subset of `S` has covering dimension at most `d - j`. -/
theorem coveringDim_le_of_slices {d j : ℕ} (hj : j ≤ d) {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : ∀ (I : Finset (Fin d)) (q : Fin d → ℚ), I.card = d - j → ∃ K : ℕ → Set (EuclideanSpace ℝ (Fin d)),
      (∀ n, IsCompact (K n) ∧ IsTotallyDisconnected (K n)) ∧ S ∩ {x | ∀ i ∈ I, x i = q i} ⊆ ⋃ n, K n)
    {T : Set (EuclideanSpace ℝ (Fin d))} (hT : T ⊆ S) : coveringDim T ≤ (d - j : ℕ) :=
  stSlices hj hS hT

/-- The same with the codimension `k` of the slices, which may be larger than `d`. -/
theorem coveringDim_le_of_codim (k : ℕ) {d : ℕ} {T : Set (EuclideanSpace ℝ (Fin d))}
    (hT : ∀ (I : Finset (Fin d)) (q : Fin d → ℚ), I.card = k → ∃ K : ℕ → Set (EuclideanSpace ℝ (Fin d)),
      (∀ n, IsCompact (K n) ∧ IsTotallyDisconnected (K n)) ∧ T ∩ {x | ∀ i ∈ I, x i = q i} ⊆ ⋃ n, K n) :
    coveringDim T ≤ k :=
  slices_of Db.stC3 Db.stClopenBasis Db.stC4 k hT

/-- Every subset of a countable union of compact totally disconnected sets has covering dimension at most `0`,
in every metric space and for every countable index type. -/
theorem coveringDim_le_zero_of_subset_iUnion {E : Type*} [MetricSpace E] {ι : Type*} [Countable ι] {K : ι → Set E}
    (hK : ∀ i, IsCompact (K i) ∧ IsTotallyDisconnected (K i)) {T : Set E} (hT : T ⊆ ⋃ i, K i) :
    coveringDim T ≤ 0 := by
  have hsep : TopologicalSpace.IsSeparable T :=
    (TopologicalSpace.IsSeparable.iUnion fun i => (hK i).1.isSeparable).mono hT
  have := hsep.secondCountableTopology
  exact dim_zero_of_compacts Db.stC3 Db.stClopenBasis (f := ((↑) : T → E)) IsInducing.subtypeVal hK
    fun y => mem_iUnion.1 (hT y.2)

/-- **The case `j = 2`**: planar slices. -/
theorem coveringDim_le_of_slices_two {d : ℕ} (hd : 2 ≤ d) {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : ∀ (I : Finset (Fin d)) (q : Fin d → ℚ), I.card = d - 2 → ∃ K : ℕ → Set (EuclideanSpace ℝ (Fin d)),
      (∀ n, IsCompact (K n) ∧ IsTotallyDisconnected (K n)) ∧ S ∩ {x | ∀ i ∈ I, x i = q i} ⊆ ⋃ n, K n)
    {T : Set (EuclideanSpace ℝ (Fin d))} (hT : T ⊆ S) : coveringDim T ≤ (d - 2 : ℕ) :=
  stSlicesTwo hd hS hT

/-- **C5 with parametrized planes**: the slices are the preimages of `S` in `ℝ^j`. -/
theorem coveringDim_le_of_planes {d j : ℕ} (hj : j ≤ d) {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : ∀ (e : Fin j ↪ Fin d) (q : Fin d → ℚ), ∃ K : ℕ → Set (EuclideanSpace ℝ (Fin j)),
      (∀ n, IsCompact (K n) ∧ IsTotallyDisconnected (K n)) ∧ planeMap e q ⁻¹' S ⊆ ⋃ n, K n)
    {T : Set (EuclideanSpace ℝ (Fin d))} (hT : T ⊆ S) : coveringDim T ≤ (d - j : ℕ) :=
  stPlanes hj hS hT

end ThickPoints.Dc
