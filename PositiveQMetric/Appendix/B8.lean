import PositiveQMetric.Appendix.B8Interval

/-!
# Theorem B.8: nonseparation by finite unions of embedded interval subsets

Source: *Existence and uniqueness of positive-Q log-correlated metrics in
dimension d ≥ 3*, 16 November 2026, Appendix B, Theorem B.8, p. 112.

We use the elementary nonseparation results of `HigherDimLQGMetric`, adapted
to compact real subsets in `B8Interval`, instead of the cochain route B.4–B.7.
The statements apply to arbitrary embeddings, independently of any field or
metric under construction. Obstacles need not lie in the open set.
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric.Appendix

open Set Metric
open HigherDimLFPP (Rd)
open HigherDimLQGMetric.Topology

variable {X : Type*} [TopologicalSpace X] {d : ℕ}

/-- The compact obstacles in Theorem B.8 (paper p. 112): a subspace homeomorphic
to a compact subset of the real line. A compact real subset is exactly a
closed subset of some compact real interval; empty sets are allowed. -/
def IsEmbeddedIntervalSubset (A : Set X) : Prop :=
  ∃ K : Set ℝ, IsCompact K ∧ Nonempty (K ≃ₜ A)

/-- Compactness is part of the obstacle class in Theorem B.8. -/
theorem IsEmbeddedIntervalSubset.isCompact {A : Set X} (hA : IsEmbeddedIntervalSubset A) :
    IsCompact A := by
  obtain ⟨K, hK, ⟨e⟩⟩ := hA
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hrange : range (fun t : K => (e t : X)) = A := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact (e t).2
    · intro hx
      exact ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
  rw [← hrange]
  exact isCompact_range (continuous_subtype_val.comp e.continuous)

private lemma IsEmbeddedIntervalSubset.parametrization {A : Set X}
    (hA : IsEmbeddedIntervalSubset A) :
    ∃ (K : Set ℝ) (_ : IsCompact K) (α : C(K, X)),
      Function.Injective α ∧ range α = A := by
  obtain ⟨K, hK, ⟨e⟩⟩ := hA
  refine ⟨K, hK, ⟨fun t => (e t : X), continuous_subtype_val.comp e.continuous⟩,
    fun _ _ h => e.injective (Subtype.ext h), ?_⟩
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact (e t).2
  · intro hx
    exact ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩

/-- The no-open-ball assertion in the proof of Theorem B.8 (paper p. 112),
also used on p. 90 for compact traces homeomorphic to interval subsets. -/
theorem IsEmbeddedIntervalSubset.not_ball_subset (hd : 2 ≤ d) {A : Set (Rd d)}
    (hA : IsEmbeddedIntervalSubset A) (c : Rd d) {r : ℝ} (hr : 0 < r) :
    ¬ ball c r ⊆ A := by
  obtain ⟨K, hK, α, hα, hrange⟩ := hA.parametrization
  rw [← hrange]
  exact not_ball_subset_intervalSubset hd hK α hα c hr

/-- Empty interior of an individual obstacle, proved in Theorem B.8, p. 112. -/
theorem IsEmbeddedIntervalSubset.interior_eq_empty (hd : 2 ≤ d) {A : Set (Rd d)}
    (hA : IsEmbeddedIntervalSubset A) : interior A = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  exact hA.not_ball_subset hd x hr (hsub.trans interior_subset)

/-- The single-obstacle case of Theorem B.8 (paper p. 112), in path-connected
form. The obstacle is not required to be contained in `O`. -/
theorem IsEmbeddedIntervalSubset.isPathConnected_sdiff (hd : 3 ≤ d)
    {A O : Set (Rd d)} (hA : IsEmbeddedIntervalSubset A)
    (hOo : IsOpen O) (hOc : IsConnected O) : IsPathConnected (O \ A) := by
  obtain ⟨K, hK, α, hα, hrange⟩ := hA.parametrization
  have hdense : Dense Aᶜ := interior_eq_empty_iff_dense_compl.mp (hA.interior_eq_empty (by omega))
  have hint : ∀ U : Set (Rd d), IsOpen U → U.Nonempty → (U \ A).Nonempty := by
    intro U hU hne
    exact hdense.inter_open_nonempty U hU hne
  obtain ⟨x, hx⟩ := hint O hOo hOc.nonempty
  refine ⟨x, hx, fun {y} hy => joinedIn_diff_of_ball hOo hOc.isPreconnected ?_ hint hx hy⟩
  intro c ρ u hu v hv
  rw [← hrange] at hu hv ⊢
  exact joinedIn_ball_diff_intervalSubset hd hK α hα c ρ hu hv

/-- Theorem B.8 (paper p. 112): a finite union of compact embedded closed
interval subsets can be removed from a connected open set in dimension at
least three. The remaining set is connected and open. No intersection or
containment conditions are imposed on the obstacles. -/
theorem theorem_B8 (hd : 3 ≤ d) {O : Set (Rd d)} (hOo : IsOpen O)
    (hOc : IsConnected O) {ι : Type*} (s : Finset ι) (A : ι → Set (Rd d))
    (hA : ∀ i ∈ s, IsEmbeddedIntervalSubset (A i)) :
    IsConnected (O \ ⋃ i ∈ s, A i) ∧ IsOpen (O \ ⋃ i ∈ s, A i) := by
  classical
  revert hA
  induction s using Finset.induction_on with
  | empty =>
      intro _
      simpa using And.intro hOc hOo
  | @insert i s hi ih =>
      intro hA
      obtain ⟨hconn, hopen⟩ := ih (fun j hj => hA j (Finset.mem_insert_of_mem hj))
      have hiA := hA i (Finset.mem_insert_self i s)
      have hconn' := (hiA.isPathConnected_sdiff hd hopen hconn).isConnected
      have hopen' := hopen.sdiff hiA.isCompact.isClosed
      simpa only [Finset.set_biUnion_insert, Set.sdiff_sdiff, union_comm] using
        And.intro hconn' hopen'

/-- The density assertion in Theorem B.8 (paper p. 112): the full finite
obstacle has empty interior, already in dimension at least two. -/
theorem interior_biUnion_intervalSubsets (hd : 2 ≤ d) {ι : Type*}
    (s : Finset ι) (A : ι → Set (Rd d))
    (hA : ∀ i ∈ s, IsEmbeddedIntervalSubset (A i)) :
    interior (⋃ i ∈ s, A i) = ∅ := by
  classical
  revert hA
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | @insert i s hi ih =>
      intro hA
      have hs : ∀ j ∈ s, IsEmbeddedIntervalSubset (A j) :=
        fun j hj => hA j (Finset.mem_insert_of_mem hj)
      rw [Finset.set_biUnion_insert, union_comm,
        interior_union_isClosed_of_interior_empty
          (s.isCompact_biUnion fun j hj => (hs j hj).isCompact).isClosed
          ((hA i (Finset.mem_insert_self i s)).interior_eq_empty hd)]
      exact ih hs

/-- Dense complement of the full finite obstacle in Theorem B.8, p. 112. -/
theorem dense_compl_biUnion_intervalSubsets (hd : 2 ≤ d) {ι : Type*}
    (s : Finset ι) (A : ι → Set (Rd d))
    (hA : ∀ i ∈ s, IsEmbeddedIntervalSubset (A i)) :
    Dense (⋃ i ∈ s, A i)ᶜ :=
  interior_eq_empty_iff_dense_compl.mp (interior_biUnion_intervalSubsets hd s A hA)

/-- Final clause of Theorem B.8 (paper p. 112): the obstacle inside `O` may
be replaced by any relatively closed subset of itself. Relative closedness
is expressed in the subspace `O ∩ ⋃ i ∈ s, A i`, exactly as in the source.
In particular, the removed subset need not be closed in the whole space. -/
theorem theorem_B8_relativelyClosed (hd : 3 ≤ d) {O : Set (Rd d)} (hOo : IsOpen O)
    (hOc : IsConnected O) {ι : Type*} (s : Finset ι) (A : ι → Set (Rd d))
    (hA : ∀ i ∈ s, IsEmbeddedIntervalSubset (A i)) {K : Set (Rd d)}
    (hK : K ⊆ O ∩ ⋃ i ∈ s, A i)
    (hKclosed : IsClosed ((↑) ⁻¹' K : Set ↥(O ∩ ⋃ i ∈ s, A i))) :
    IsConnected (O \ K) ∧ IsOpen (O \ K) := by
  have hobs : IsClosed (⋃ i ∈ s, A i) :=
    (s.isCompact_biUnion fun i hi => (hA i hi).isCompact).isClosed
  have hdense := dense_compl_biUnion_intervalSubsets (by omega) s A hA
  have hclosure : O ⊆ closure (O \ ⋃ i ∈ s, A i) :=
    hdense.open_subset_closure_inter hOo
  have hconn := (theorem_B8 hd hOo hOc s A hA).1.subset_closure
    (sdiff_subset_sdiff_right fun z hz => (hK hz).2)
    (sdiff_subset.trans hclosure)
  obtain ⟨F, hF, hFK⟩ := Topology.IsInducing.subtypeVal.isClosed_iff.mp hKclosed
  have hKeq : K = (O ∩ ⋃ i ∈ s, A i) ∩ F := by
    ext z
    constructor
    · intro hz
      refine ⟨hK hz, ?_⟩
      have hmem : (⟨z, hK hz⟩ : ↥(O ∩ ⋃ i ∈ s, A i)) ∈ ((↑) ⁻¹' K) := hz
      rwa [← hFK] at hmem
    · rintro ⟨hz, hzF⟩
      have hmem : (⟨z, hz⟩ : ↥(O ∩ ⋃ i ∈ s, A i)) ∈ ((↑) ⁻¹' F) := hzF
      rwa [hFK] at hmem
  have hdiff : O \ K = O \ ((⋃ i ∈ s, A i) ∩ F) := by
    rw [hKeq]
    ext z
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  exact ⟨hconn, hdiff ▸ hOo.sdiff (hobs.inter hF)⟩

/-- Compact embedded arcs belong to the obstacle class of Theorem B.8,
including wild embeddings (paper p. 112). -/
theorem IsEmbeddedIntervalSubset.of_arc [T2Space X] (α : C(unitInterval, X))
    (hα : Function.Injective α) : IsEmbeddedIntervalSubset (range α) :=
  ⟨Icc 0 1, isCompact_Icc, ⟨(α.continuous.isClosedEmbedding hα).isEmbedding.toHomeomorph⟩⟩

/-- Embedded-arc specialization explicitly asserted in Theorem B.8 (paper
p. 112). The arcs may overlap arbitrarily and may meet or cross `∂O`. -/
theorem theorem_B8_arcs (hd : 3 ≤ d) {O : Set (Rd d)} (hOo : IsOpen O)
    (hOc : IsConnected O) {ι : Type*} (s : Finset ι)
    (α : ι → C(unitInterval, Rd d)) (hα : ∀ i ∈ s, Function.Injective (α i)) :
    IsConnected (O \ ⋃ i ∈ s, range (α i)) ∧
      IsOpen (O \ ⋃ i ∈ s, range (α i)) :=
  theorem_B8 hd hOo hOc s (fun i => range (α i))
    (fun i hi => IsEmbeddedIntervalSubset.of_arc (α i) (hα i hi))

end PositiveQMetric.Appendix
