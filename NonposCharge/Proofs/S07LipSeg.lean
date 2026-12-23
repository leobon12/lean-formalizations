import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Connected.Basic

/-!
# Lemma 7.5 (`lem:marklip`), part 3: subdivision of a finite union of segments

`exists_subdivision`: a finite union of segments is a finite union of segments (edges) with endpoints in a finite set `V` such that two different edges
meet in `V` only and an edge contains no points of `V` except its endpoints.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology Set

namespace NonposCharge.Proofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A nonempty compact convex subset of a segment is a segment. -/
theorem exists_eq_segment {a b : E} {s : Set E} (hs : s ⊆ segment ℝ a b) (hne : s.Nonempty) (hc : IsCompact s) (hconv : Convex ℝ s) :
    ∃ u v, s = segment ℝ u v := by
  rcases eq_or_ne a b with rfl | hab
  · rw [segment_same] at hs
    exact ⟨a, a, by rw [segment_same]; exact (Set.Nonempty.subset_singleton_iff hne).1 hs⟩
  have hinj := AffineMap.lineMap_injective ℝ hab
  have hcont : Continuous (AffineMap.lineMap a b : ℝ → E) := AffineMap.lineMap_continuous
  set T : Set ℝ := (AffineMap.lineMap a b : ℝ →ᵃ[ℝ] E) ⁻¹' s with hT
  have hsT : (AffineMap.lineMap a b : ℝ →ᵃ[ℝ] E) '' T = s := by
    rw [image_preimage_eq_iff]
    intro x hx
    have := hs hx
    rw [segment_eq_image_lineMap] at this
    exact image_subset_range _ _ this
  have hTI : T ⊆ Icc 0 1 := fun t ht => by
    have := hs ht
    rw [segment_eq_image_lineMap] at this
    obtain ⟨t', ht', h⟩ := this
    rwa [← hinj h]
  have hTc : IsCompact T := isCompact_Icc.of_isClosed_subset (hc.isClosed.preimage hcont) hTI
  have hTne : T.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    rw [← hsT] at hx
    exact hx.imp fun _ h => h.1
  have hTconv : Convex ℝ T := hconv.affine_preimage _
  have h1 := eq_Icc_of_connected_compact ⟨hTne, hTconv.isPreconnected⟩ hTc
  have hle : sInf T ≤ sSup T := (csInf_le hTc.bddBelow hTne.some_mem).trans (le_csSup hTc.bddAbove hTne.some_mem)
  rw [← segment_eq_Icc hle] at h1
  exact ⟨_, _, by rw [← hsT, h1, image_segment]⟩

/-- Two open intervals which meet and contain no endpoint of each other have the same endpoints. -/
theorem endpoints_eq {p q u v x : ℝ} (hx : x ∈ openSegment ℝ p q) (hx' : x ∈ openSegment ℝ u v) (hu : u ∉ openSegment ℝ p q)
    (hv : v ∉ openSegment ℝ p q) (hp : p ∉ openSegment ℝ u v) (hq : q ∉ openSegment ℝ u v) :
    p = u ∧ q = v ∨ p = v ∧ q = u := by
  have key : ∀ {p q u v : ℝ}, p < q → u < v → x ∈ Ioo p q → x ∈ Ioo u v → u ∉ Ioo p q → v ∉ Ioo p q → p ∉ Ioo u v → q ∉ Ioo u v →
      p = u ∧ q = v := by
    intro p q u v h1 h2 hx hx' hu hv hp hq
    simp only [mem_Ioo, not_and, not_lt] at *
    constructor
    · refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
      · linarith [hp h]
      · linarith [hu h]
    · refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
      · by_cases hh : p < v
        · linarith [hv hh]
        · linarith
      · by_cases hh : u < q
        · linarith [hq hh]
        · linarith
  rcases lt_trichotomy p q with h | rfl | h
  · rcases lt_trichotomy u v with h' | rfl | h'
    · rw [openSegment_eq_Ioo h, openSegment_eq_Ioo h'] at *
      exact Or.inl (key h h' hx hx' hu hv hp hq)
    · rw [openSegment_same] at hx'
      exact absurd (hx' ▸ hx) hu
    · rw [openSegment_symm ℝ u v] at *
      rw [openSegment_eq_Ioo h, openSegment_eq_Ioo h'] at *
      exact Or.inr (key h h' hx hx' hv hu hp hq)
  · rw [openSegment_same] at hx
    exact absurd (hx ▸ hx') hp
  · rw [openSegment_symm ℝ p q] at *
    rcases lt_trichotomy u v with h' | rfl | h'
    · rw [openSegment_eq_Ioo h, openSegment_eq_Ioo h'] at *
      exact Or.inr (key h h' hx hx' hu hv hq hp).symm
    · rw [openSegment_same] at hx'
      exact absurd (hx' ▸ hx) hu
    · rw [openSegment_symm ℝ u v] at *
      rw [openSegment_eq_Ioo h, openSegment_eq_Ioo h'] at *
      exact Or.inl (key h h' hx hx' hv hu hq hp).symm

/-- The same on a segment in `E`. -/
theorem endpoints_eq' {a b p q u v x : E} (hp0 : p ∈ segment ℝ a b) (hq0 : q ∈ segment ℝ a b) (hu0 : u ∈ segment ℝ a b)
    (hv0 : v ∈ segment ℝ a b) (hx : x ∈ openSegment ℝ p q) (hx' : x ∈ openSegment ℝ u v) (hu : u ∉ openSegment ℝ p q)
    (hv : v ∉ openSegment ℝ p q) (hp : p ∉ openSegment ℝ u v) (hq : q ∉ openSegment ℝ u v) :
    p = u ∧ q = v ∨ p = v ∧ q = u := by
  rcases eq_or_ne a b with rfl | hab
  · simp only [segment_same, mem_singleton_iff] at hp0 hq0 hu0 hv0
    exact Or.inl ⟨hp0.trans hu0.symm, hq0.trans hv0.symm⟩
  have hinj : Function.Injective (AffineMap.lineMap a b : ℝ →ᵃ[ℝ] E) := AffineMap.lineMap_injective ℝ hab
  rw [segment_eq_image_lineMap] at hp0 hq0 hu0 hv0
  obtain ⟨p, -, rfl⟩ := hp0
  obtain ⟨q, -, rfl⟩ := hq0
  obtain ⟨u, -, rfl⟩ := hu0
  obtain ⟨v, -, rfl⟩ := hv0
  rw [← image_openSegment] at *
  obtain ⟨x, hx, rfl⟩ := hx
  simp only [hinj.mem_set_image] at hx' hu hv hp hq
  rcases endpoints_eq hx hx' hu hv hp hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- `x` is in an open edge of a finite set `V`, if it is between two points of `V`. -/
theorem exists_edge {V : Finset E} {s : Set E} (hs : Convex ℝ s) {a b x : E} (ha : a ∈ V) (hb : b ∈ V) (has : a ∈ s) (hbs : b ∈ s)
    (hx : x ∈ openSegment ℝ a b) (hxV : x ∉ V) :
    ∃ p ∈ V, ∃ q ∈ V, p ∈ s ∧ q ∈ s ∧ x ∈ openSegment ℝ p q ∧ ∀ u ∈ V, u ∉ openSegment ℝ p q := by
  classical
  obtain ⟨⟨p, q⟩, hpq, hmin⟩ := Finset.exists_min_image ((V ×ˢ V).filter fun e => e.1 ∈ s ∧ e.2 ∈ s ∧ x ∈ openSegment ℝ e.1 e.2)
    (fun e => dist e.1 e.2) ⟨(a, b), by simp [ha, hb, has, hbs, hx]⟩
  simp only [Finset.mem_filter, Finset.mem_product] at hpq
  obtain ⟨⟨hp, hq⟩, hps, hqs, hxpq⟩ := hpq
  refine ⟨p, hp, q, hq, hps, hqs, hxpq, fun u hu hupq => ?_⟩
  have hne : p ≠ q := by
    rintro rfl
    rw [openSegment_same] at hxpq
    exact hxV (hxpq ▸ hp)
  have hus : u ∈ s := hs.openSegment_subset hps hqs hupq
  rw [openSegment_eq_image_lineMap] at hupq
  obtain ⟨t, ht, rfl⟩ := hupq
  have hd : 0 < dist p q := dist_pos.2 hne
  rcases openSegment_subset_union (𝕜 := ℝ) p q (z := AffineMap.lineMap p q t) ⟨t, rfl⟩ hxpq with rfl | h | h
  · exact hxV hu
  · have := hmin (p, AffineMap.lineMap p q t) (by simp [hp, hu, hps, hus, h])
    rw [dist_left_lineMap, Real.norm_of_nonneg ht.1.le] at this
    nlinarith [ht.2]
  · have := hmin (AffineMap.lineMap p q t, q) (by simp [hq, hu, hqs, hus, h])
    rw [dist_lineMap_right, Real.norm_of_nonneg (by linarith [ht.2])] at this
    nlinarith [ht.1]

/-- Subdivision. -/
theorem exists_subdivision (F : Finset (E × E)) :
    ∃ (V : Finset E) (D : Finset (E × E)), (∀ e ∈ D, e.1 ∈ V ∧ e.2 ∈ V) ∧
      (⋃ e ∈ F, segment ℝ e.1 e.2) = ⋃ e ∈ D, segment ℝ e.1 e.2 ∧
      (∀ e ∈ D, ∀ x ∈ V, x ∈ segment ℝ e.1 e.2 → x = e.1 ∨ x = e.2) ∧
      ∀ e ∈ D, ∀ e' ∈ D, e ≠ e' → segment ℝ e.1 e.2 ∩ segment ℝ e'.1 e'.2 ⊆ V := by
  classical
  have hint : ∀ e f : E × E, ∃ W : Finset E, (W : Set E) ⊆ segment ℝ e.1 e.2 ∩ segment ℝ f.1 f.2 ∧
      ((segment ℝ e.1 e.2 ∩ segment ℝ f.1 f.2).Nonempty → ∃ u ∈ W, ∃ v ∈ W, segment ℝ e.1 e.2 ∩ segment ℝ f.1 f.2 = segment ℝ u v) := by
    intro e f
    by_cases h : (segment ℝ e.1 e.2 ∩ segment ℝ f.1 f.2).Nonempty
    · have hc : ∀ a b : E, IsCompact (segment ℝ a b) := fun a b => by
        rw [segment_eq_image_lineMap]; exact isCompact_Icc.image AffineMap.lineMap_continuous
      obtain ⟨u, v, huv⟩ := exists_eq_segment inter_subset_left h ((hc _ _).inter (hc _ _)) ((convex_segment _ _).inter (convex_segment _ _))
      refine ⟨{u, v}, ?_, fun _ => ⟨u, by simp, v, by simp, huv⟩⟩
      rw [huv]
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact left_mem_segment ℝ _ _
      · exact right_mem_segment ℝ _ _
    · exact ⟨∅, by simp, fun h' => absurd h' h⟩
  choose W hW hWne using hint
  set V : Finset E := (F.biUnion fun e => F.biUnion fun f => W e f) ∪ (F.image Prod.fst ∪ F.image Prod.snd) with hV
  have hWV : ∀ e ∈ F, ∀ f ∈ F, W e f ⊆ V := fun e he f hf x hx =>
    Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨e, he, Finset.mem_biUnion.2 ⟨f, hf, hx⟩⟩)
  have h1V : ∀ e ∈ F, e.1 ∈ V := fun e he =>
    Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he))
  have h2V : ∀ e ∈ F, e.2 ∈ V := fun e he =>
    Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))
  have hVF : ∀ x ∈ V, ∃ e ∈ F, x ∈ segment ℝ e.1 e.2 := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · obtain ⟨e, he, h⟩ := Finset.mem_biUnion.1 h
      obtain ⟨f, hf, h⟩ := Finset.mem_biUnion.1 h
      exact ⟨e, he, (hW e f h).1⟩
    · rcases Finset.mem_union.1 h with h | h <;> obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 h
      · exact ⟨e, he, left_mem_segment ℝ _ _⟩
      · exact ⟨e, he, right_mem_segment ℝ _ _⟩
  obtain ⟨idx, hidx⟩ : ∃ idx : E → ℕ, InjOn idx V := countable_iff_exists_injOn.1 V.countable_toSet
  set D : Finset (E × E) := (V ×ˢ V).filter fun e => e.1 = e.2 ∨
    (idx e.1 < idx e.2 ∧ (∃ f ∈ F, e.1 ∈ segment ℝ f.1 f.2 ∧ e.2 ∈ segment ℝ f.1 f.2) ∧ ∀ u ∈ V, u ∉ openSegment ℝ e.1 e.2) with hD
  have hDmem : ∀ e, e ∈ D ↔ (e.1 ∈ V ∧ e.2 ∈ V) ∧ (e.1 = e.2 ∨
    (idx e.1 < idx e.2 ∧ (∃ f ∈ F, e.1 ∈ segment ℝ f.1 f.2 ∧ e.2 ∈ segment ℝ f.1 f.2) ∧ ∀ u ∈ V, u ∉ openSegment ℝ e.1 e.2)) := by
    intro e; rw [hD, Finset.mem_filter, Finset.mem_product]
  have hends : ∀ e ∈ D, ∀ x ∈ V, x ∈ segment ℝ e.1 e.2 → x = e.1 ∨ x = e.2 := by
    intro e he x hx hxe
    obtain ⟨-, h | ⟨-, -, h⟩⟩ := (hDmem e).1 he
    · rw [h, segment_same] at hxe; exact Or.inr hxe
    · by_contra hne
      rw [not_or] at hne
      exact h x hx (mem_openSegment_of_ne_left_right (Ne.symm hne.1) (Ne.symm hne.2) hxe)
  refine ⟨V, D, fun e he => ((hDmem e).1 he).1, ?_, hends, ?_⟩
  · apply Subset.antisymm
    · refine iUnion₂_subset fun e he x hx => ?_
      by_cases hxV : x ∈ V
      · exact mem_iUnion₂.2 ⟨(x, x), (hDmem _).2 ⟨⟨hxV, hxV⟩, Or.inl rfl⟩, left_mem_segment ℝ _ _⟩
      have hx1 : x ∈ openSegment ℝ e.1 e.2 := mem_openSegment_of_ne_left_right
        (fun h => hxV (h ▸ h1V e he)) (fun h => hxV (h ▸ h2V e he)) hx
      obtain ⟨p, hp, q, hq, hps, hqs, hxpq, hno⟩ := exists_edge (convex_segment e.1 e.2) (h1V e he) (h2V e he)
        (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) hx1 hxV
      have hne : p ≠ q := by
        rintro rfl
        rw [openSegment_same] at hxpq
        exact hxV (hxpq ▸ hp)
      rcases lt_or_gt_of_ne (hidx.ne hp hq hne) with h | h
      · exact mem_iUnion₂.2 ⟨(p, q), (hDmem _).2 ⟨⟨hp, hq⟩, Or.inr ⟨h, ⟨e, he, hps, hqs⟩, hno⟩⟩, openSegment_subset_segment ℝ _ _ hxpq⟩
      · refine mem_iUnion₂.2 ⟨(q, p), (hDmem _).2 ⟨⟨hq, hp⟩, Or.inr ⟨h, ⟨e, he, hqs, hps⟩, fun u hu => ?_⟩⟩, ?_⟩
        · rw [openSegment_symm]; exact hno u hu
        · rw [segment_symm]; exact openSegment_subset_segment ℝ _ _ hxpq
    · refine iUnion₂_subset fun e he => ?_
      obtain ⟨⟨h1, -⟩, h | ⟨-, ⟨f, hf, h2, h3⟩, -⟩⟩ := (hDmem e).1 he
      · obtain ⟨f, hf, h2⟩ := hVF _ h1
        rw [← h, segment_same, singleton_subset_iff]
        exact mem_iUnion₂.2 ⟨f, hf, h2⟩
      · exact ((convex_segment f.1 f.2).segment_subset h2 h3).trans (subset_biUnion_of_mem (u := fun e : E × E => segment ℝ e.1 e.2) hf)
  · rintro e he e' he' hne x ⟨hx, hx'⟩
    by_contra hxV
    have hop : ∀ e ∈ D, x ∈ segment ℝ e.1 e.2 → x ∈ openSegment ℝ e.1 e.2 ∧ idx e.1 < idx e.2 ∧
        (∃ f ∈ F, e.1 ∈ segment ℝ f.1 f.2 ∧ e.2 ∈ segment ℝ f.1 f.2) ∧ ∀ u ∈ V, u ∉ openSegment ℝ e.1 e.2 := by
      intro e he hx
      obtain ⟨⟨h1, h2⟩, h⟩ := (hDmem e).1 he
      refine ⟨mem_openSegment_of_ne_left_right (fun h => hxV (h ▸ h1)) (fun h => hxV (h ▸ h2)) hx, h.resolve_left fun h => ?_⟩
      rw [← h, segment_same] at hx
      exact hxV (hx ▸ h1)
    obtain ⟨hx, hi, ⟨f, hf, hf1, hf2⟩, hno⟩ := hop e he hx
    obtain ⟨hx', hi', ⟨f', hf', hf1', hf2'⟩, hno'⟩ := hop e' he' hx'
    have hxf := (convex_segment f.1 f.2).openSegment_subset hf1 hf2 hx
    have hxf' := (convex_segment f'.1 f'.2).openSegment_subset hf1' hf2' hx'
    obtain ⟨u, hu, v, hv, huv⟩ := hWne f f' ⟨x, hxf, hxf'⟩
    have huV := hWV f hf f' hf' hu
    have hvV := hWV f hf f' hf' hv
    have hxuv : x ∈ openSegment ℝ u v := mem_openSegment_of_ne_left_right (fun h => hxV (h ▸ huV)) (fun h => hxV (h ▸ hvV))
      (huv ▸ ⟨hxf, hxf'⟩)
    -- the edge `e` is contained in `segment u v`, hence in `f'`
    have hsub : ∀ {a b p q : E}, p ∈ segment ℝ a b → q ∈ segment ℝ a b → u ∈ segment ℝ a b → v ∈ segment ℝ a b →
        x ∈ openSegment ℝ p q → u ∉ openSegment ℝ p q → v ∉ openSegment ℝ p q → p ∈ segment ℝ u v ∧ q ∈ segment ℝ u v := by
      intro a b p q hp hq hu hv hx hu' hv'
      rcases eq_or_ne a b with rfl | hab
      · simp only [segment_same, mem_singleton_iff] at hp hq hu hv
        subst hp hq hu hv; simp
      have hinj : Function.Injective (AffineMap.lineMap a b : ℝ →ᵃ[ℝ] E) := AffineMap.lineMap_injective ℝ hab
      rw [segment_eq_image_lineMap] at hp hq hu hv
      obtain ⟨p, -, rfl⟩ := hp
      obtain ⟨q, -, rfl⟩ := hq
      obtain ⟨u, -, rfl⟩ := hu
      obtain ⟨v, -, rfl⟩ := hv
      rw [← image_openSegment] at hxuv hx hu' hv'
      obtain ⟨x, hx1, rfl⟩ := hx
      rw [hinj.mem_set_image] at hxuv hu' hv'
      rw [← image_segment, hinj.mem_set_image, hinj.mem_set_image, segment_eq_uIcc, mem_uIcc, mem_uIcc]
      have aux : ∀ {p q u v : ℝ}, x ∈ openSegment ℝ p q → x ∈ openSegment ℝ u v → u ≤ v → u ∉ openSegment ℝ p q → v ∉ openSegment ℝ p q →
          (u ≤ p ∧ p ≤ v) ∧ (u ≤ q ∧ q ≤ v) := by
        have aux' : ∀ {p q u v : ℝ}, x ∈ openSegment ℝ p q → x ∈ openSegment ℝ u v → u ≤ v → p ≤ q → u ∉ openSegment ℝ p q →
            v ∉ openSegment ℝ p q → (u ≤ p ∧ p ≤ v) ∧ (u ≤ q ∧ q ≤ v) := by
          intro p q u v hx hxuv huv hpq hu hv
          rcases hpq.eq_or_lt with rfl | hpq
          · rw [openSegment_same, mem_singleton_iff] at hx
            subst hx
            have := openSegment_subset_segment ℝ _ _ hxuv
            rw [segment_eq_Icc huv] at this
            exact ⟨this, this⟩
          rcases huv.eq_or_lt with rfl | huv
          · rw [openSegment_same, mem_singleton_iff] at hxuv
            exact absurd (hxuv ▸ hx) hu
          rw [openSegment_eq_Ioo hpq] at hx hu hv
          rw [openSegment_eq_Ioo huv] at hxuv
          have h1 : u ≤ p := not_lt.1 fun h => hu ⟨h, hxuv.1.trans hx.2⟩
          have h2 : q ≤ v := not_lt.1 fun h => hv ⟨hx.1.trans hxuv.2, h⟩
          exact ⟨⟨h1, hpq.le.trans h2⟩, h1.trans hpq.le, h2⟩
        intro p q u v hx hxuv huv hu hv
        rcases le_total p q with h | h
        · exact aux' hx hxuv huv h hu hv
        · rw [openSegment_symm] at hx hu hv
          exact (aux' hx hxuv huv h hu hv).symm
      rcases le_total u v with h | h
      · exact ⟨Or.inl (aux hx1 hxuv h hu' hv').1, Or.inl (aux hx1 hxuv h hu' hv').2⟩
      · rw [openSegment_symm] at hxuv
        exact ⟨Or.inr (aux hx1 hxuv h hv' hu').1, Or.inr (aux hx1 hxuv h hv' hu').2⟩
    have hu1 := hW f f' hu
    have hv1 := hW f f' hv
    obtain ⟨hp, hq⟩ := hsub hf1 hf2 hu1.1 hv1.1 hx (hno u huV) (hno v hvV)
    rw [← huv] at hp hq
    obtain ⟨⟨h1, h2⟩, -⟩ := (hDmem e).1 he
    obtain ⟨⟨h1', h2'⟩, -⟩ := (hDmem e').1 he'
    rcases endpoints_eq' hp.2 hq.2 hf1' hf2' hx hx' (hno _ h1') (hno _ h2') (hno' _ h1) (hno' _ h2) with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact hne (Prod.ext h3 h4)
    · rw [h3, h4] at hi; exact absurd hi hi'.asymm

end NonposCharge.Proofs
