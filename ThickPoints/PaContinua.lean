import ThickPoints.SkelRT4

/-!
# Step P11: continua in a decreasing sequence of compact sets
-/

set_option autoImplicit false
open Filter Topology Set

namespace ThickPoints.Pa

/-- In a compact Hausdorff space: if no component meets both closed sets `A` and `B`, a clopen set separates them. -/
theorem exists_isClopen_of_components {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {A B : Set Y} (hA : IsClosed A) (hB : IsClosed B)
    (h : ∀ x ∈ A, Disjoint (connectedComponent x) B) : ∃ Z : Set Y, IsClopen Z ∧ A ⊆ Z ∧ Disjoint Z B := by
  refine hA.isCompact.induction_on (p := fun s => ∃ Z : Set Y, IsClopen Z ∧ s ⊆ Z ∧ Disjoint Z B) ⟨∅, isClopen_empty, Subset.rfl, empty_disjoint _⟩
    (fun s t hst ⟨Z, h1, h2, h3⟩ => ⟨Z, h1, hst.trans h2, h3⟩)
    (fun s t ⟨Z, h1, h2, h3⟩ ⟨Z', h1', h2', h3'⟩ => ⟨Z ∪ Z', h1.union h1', union_subset_union h2 h2', h3.union_left h3'⟩) fun x hx => ?_
  have hx' := h x hx
  rw [connectedComponent_eq_iInter_isClopen] at hx'
  have : Nonempty { s : Set Y // IsClopen s ∧ x ∈ s } := ⟨⟨univ, isClopen_univ, mem_univ x⟩⟩
  obtain ⟨Z, hZ⟩ := exists_subset_nhds_of_isCompact' (V := fun s : { s : Set Y // IsClopen s ∧ x ∈ s } => s.1) (U := Bᶜ)
    (fun s t => ⟨⟨s.1 ∩ t.1, s.2.1.inter t.2.1, s.2.2, t.2.2⟩, inter_subset_left, inter_subset_right⟩)
    (fun s => s.2.1.isClosed.isCompact) (fun s => s.2.1.isClosed) (hB.isOpen_compl.mem_nhdsSet.2 fun y hy => disjoint_left.1 hx' hy)
  exact ⟨Z.1, mem_nhdsWithin_of_mem_nhds (Z.2.1.isOpen.mem_nhds Z.2.2), Z.1, Z.2.1, Subset.rfl, disjoint_left.2 hZ⟩

/-- **P11, stronger form**: any universe, only infinitely many `n` are needed, and the connected set is compact. -/
theorem exists_continuum_iInter {X : Type*} [TopologicalSpace X] [T2Space X] {F : ℕ → Set X} {A B : Set X} (hF : ∀ n, IsCompact (F n)) (hm : Antitone F)
    (hA : IsClosed A) (hB : IsClosed B) (h : ∃ᶠ n in atTop, ∃ C ⊆ F n, IsPreconnected C ∧ (C ∩ A).Nonempty ∧ (C ∩ B).Nonempty) :
    ∃ C ⊆ ⋂ n, F n, IsCompact C ∧ IsConnected C ∧ (C ∩ A).Nonempty ∧ (C ∩ B).Nonempty := by
  have hK : IsCompact (⋂ n, F n) := (hF 0).of_isClosed_subset (isClosed_iInter fun n => (hF n).isClosed) (iInter_subset F 0)
  have : CompactSpace ↥(⋂ n, F n) := isCompact_iff_compactSpace.1 hK
  by_contra hcon
  obtain ⟨Z, hZ, hAZ, hZB⟩ := exists_isClopen_of_components (Y := ↥(⋂ n, F n)) (hA.preimage continuous_subtype_val) (hB.preimage continuous_subtype_val)
    fun x hx => disjoint_left.2 fun y hy hyB => hcon ⟨Subtype.val '' connectedComponent x, Subtype.coe_image_subset _ _,
      isClosed_connectedComponent.isCompact.image continuous_subtype_val, isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn,
      ⟨x, mem_image_of_mem _ mem_connectedComponent, hx⟩, ⟨y, mem_image_of_mem _ hy, hyB⟩⟩
  obtain ⟨U, V, hU, hV, hZU, hZV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact (hZ.isClosed.isCompact.image continuous_subtype_val)
    (hZ.compl.isClosed.isCompact.image continuous_subtype_val) (disjoint_image_of_injective Subtype.val_injective disjoint_compl_right)
  obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact' (V := F) (U := (U ∪ V) ∩ ((Aᶜ ∪ U) ∩ (Bᶜ ∪ V))) hm.directed_ge hF (fun n => (hF n).isClosed) (by
    refine ((hU.union hV).inter ((hA.isOpen_compl.union hU).inter (hB.isOpen_compl.union hV))).mem_nhdsSet.2 fun x hx => ?_
    by_cases hxZ : (⟨x, hx⟩ : ↥(⋂ n, F n)) ∈ Z
    · have h1 : x ∈ U := hZU ⟨_, hxZ, rfl⟩
      exact ⟨Or.inl h1, Or.inr h1, Or.inl fun hxB => disjoint_left.1 hZB hxZ hxB⟩
    · have h1 : x ∈ V := hZV ⟨_, hxZ, rfl⟩
      exact ⟨Or.inr h1, Or.inl fun hxA => hxZ (hAZ hxA), Or.inr h1⟩)
  obtain ⟨m, hnm, C, hCF, hC, ⟨x, hxC, hxA⟩, ⟨y, hyC, hyB⟩⟩ := frequently_atTop.1 h n
  have hCn : C ⊆ (U ∪ V) ∩ ((Aᶜ ∪ U) ∩ (Bᶜ ∪ V)) := (hCF.trans (hm hnm)).trans hn
  obtain ⟨z, -, hzU, hzV⟩ := hC U V hU hV (fun z hz => (hCn hz).1) ⟨x, hxC, (hCn hxC).2.1.resolve_left fun h => h hxA⟩
    ⟨y, hyC, (hCn hyC).2.2.resolve_left fun h => h hyB⟩
  exact disjoint_left.1 hUV hzU hzV

/-- **Step P11.** -/
theorem main_P11 : RT4.StP11 := fun F A B hF hm hA hB h => by
  obtain ⟨C, h1, -, h2⟩ := exists_continuum_iInter hF hm hA hB
    (Frequently.of_forall fun n => let ⟨C, h1, h2, h3⟩ := h n; ⟨C, h1, h2.isPreconnected, h3⟩)
  exact ⟨C, h1, h2⟩

end ThickPoints.Pa
