import ThickPoints.DbShrink

/-!
# The decomposition theorem (C4), clopen bases, forms for subsets
-/

open Set Topology TopologicalSpace Metric

namespace ThickPoints.Db

universe u

section decomposition

variable {X : Type*} [PseudoEMetricSpace X]

/-- The points nearer to `W` than to the rest of `A`: an open set of the whole space. -/
def nearer (A W : Set X) : Set X := {x | infEDist x W < infEDist x (A \ W)}

theorem isOpen_nearer (A W : Set X) : IsOpen (nearer A W) :=
  isOpen_lt continuous_infEDist continuous_infEDist

theorem disjoint_nearer {A W W' : Set X} (hW : W ⊆ A) (hW' : W' ⊆ A) (h : Disjoint W W') :
    Disjoint (nearer A W) (nearer A W') := by
  refine Set.disjoint_left.2 fun x hx hx' => ?_
  change infEDist x W < infEDist x (A \ W) at hx
  change infEDist x W' < infEDist x (A \ W') at hx'
  have h1 : infEDist x (A \ W) ≤ infEDist x W' := infEDist_anti (subset_sdiff.2 ⟨hW', h.symm⟩)
  have h2 : infEDist x (A \ W') ≤ infEDist x W := infEDist_anti (subset_sdiff.2 ⟨hW, h⟩)
  exact lt_irrefl _ (((hx.trans_le h1).trans hx').trans_le h2)

theorem subset_nearer {A : Set X} {W : Set A} (hW : IsOpen W) :
    Subtype.val '' W ⊆ nearer A (Subtype.val '' W) := by
  obtain ⟨G, hG, rfl⟩ := isOpen_induced_iff.1 hW
  rintro _ ⟨x, hx, rfl⟩
  have h0 : infEDist x.1 (Subtype.val '' (Subtype.val ⁻¹' G : Set A)) = 0 :=
    infEDist_zero_of_mem ⟨x, hx, rfl⟩
  change infEDist x.1 _ < infEDist x.1 _
  rw [h0, pos_iff_ne_zero, Ne, ← mem_closure_iff_infEDist_zero]
  have hsub : A \ (Subtype.val '' (Subtype.val ⁻¹' G : Set A)) ⊆ Gᶜ :=
    fun y hy hyG => hy.2 ⟨⟨y, hy.1⟩, hyG, rfl⟩
  exact fun h => closure_minimal hsub hG.isClosed_compl h hx

/-- **C4**, with any finite index type: if `X` is the union of the sets `A i` of dimension at most zero,
every finite open cover has a finite open refinement of order at most the number of the `A i`. -/
theorem exists_refinement_of_decomp {κ : Type*} [Finite κ] {A : κ → Set X} (hX : ⋃ k, A k = univ)
    (h : ∀ k, coveringDim (A k) ≤ 0) (𝒰 : Set (Set X)) (h1 : 𝒰.Finite) (h2 : ∀ U ∈ 𝒰, IsOpen U)
    (h3 : ⋃₀ 𝒰 = univ) :
    ∃ 𝒱 : Set (Set X), 𝒱.Finite ∧ (∀ V ∈ 𝒱, IsOpen V) ∧ ⋃₀ 𝒱 = univ ∧
      (∀ V ∈ 𝒱, ∃ U ∈ 𝒰, V ⊆ U) ∧ ∀ x : X, {V ∈ 𝒱 | x ∈ V}.encard ≤ Nat.card κ := by
  have := h1.to_subtype
  have key : ∀ k, ∃ V : 𝒰 → Set (A k), (∀ i, IsOpen (V i)) ∧ (∀ i, V i ⊆ Subtype.val ⁻¹' i.1) ∧
      ⋃ i, V i = univ ∧ Pairwise (Function.onFun Disjoint V) := fun k =>
    exists_disjoint_shrink (h k) (fun i : 𝒰 => (Subtype.val ⁻¹' i.1 : Set (A k)))
      (fun i => (h2 i.1 i.2).preimage continuous_subtype_val) (eq_univ_of_forall fun x => by
        obtain ⟨U, hU, hx⟩ : x.1 ∈ ⋃₀ 𝒰 := h3 ▸ mem_univ _
        exact mem_iUnion.2 ⟨⟨U, hU⟩, hx⟩)
  choose V a b c d using key
  let G : κ × 𝒰 → Set X := fun p => p.2.1 ∩ nearer (A p.1) (Subtype.val '' V p.1 p.2)
  refine ⟨range G, finite_range G, ?_, eq_univ_of_forall fun x => ?_, ?_, fun x => ?_⟩
  · rintro _ ⟨p, rfl⟩; exact (h2 _ p.2.2).inter (isOpen_nearer _ _)
  · obtain ⟨k, hk⟩ := mem_iUnion.1 (hX ▸ mem_univ x : x ∈ ⋃ k, A k)
    obtain ⟨i, hi⟩ := mem_iUnion.1 (c k ▸ mem_univ (⟨x, hk⟩ : A k) : (⟨x, hk⟩ : A k) ∈ ⋃ i, V k i)
    exact ⟨_, ⟨(k, i), rfl⟩, b k i hi, subset_nearer (a k i) ⟨_, hi, rfl⟩⟩
  · rintro _ ⟨p, rfl⟩; exact ⟨_, p.2.2, inter_subset_left⟩
  · have hinj : InjOn Prod.fst {p : κ × 𝒰 | x ∈ G p} := by
      rintro ⟨k, i⟩ hp ⟨k', j⟩ hq (rfl : k = k')
      by_contra hne
      have hij : i ≠ j := fun h => hne (by rw [h])
      exact Set.disjoint_left.1 (disjoint_nearer (Subtype.coe_image_subset _ _)
        (Subtype.coe_image_subset _ _) ((disjoint_image_iff Subtype.val_injective).2 (d k hij)))
        hp.2 hq.2
    calc {V ∈ range G | x ∈ V}.encard ≤ (G '' {p | x ∈ G p}).encard :=
          encard_le_encard (by rintro _ ⟨⟨p, rfl⟩, hx⟩; exact ⟨p, hx, rfl⟩)
      _ ≤ {p : κ × 𝒰 | x ∈ G p}.encard := encard_image_le _ _
      _ = (Prod.fst '' {p : κ × 𝒰 | x ∈ G p}).encard := hinj.encard_image.symm
      _ ≤ (univ : Set κ).encard := encard_le_encard (subset_univ _)
      _ = Nat.card κ := by rw [encard_univ, ENat.card_eq_coe_natCard]

/-- **C4** with any finite index type with at most `n + 1` elements. -/
theorem coveringDim_le_of_decomp {κ : Type*} [Finite κ] {n : ℕ} (hn : Nat.card κ ≤ n + 1)
    {A : κ → Set X} (hX : ⋃ k, A k = univ) (h : ∀ k, coveringDim (A k) ≤ 0) : coveringDim X ≤ n := by
  rw [coveringDim_le_natCast_iff]
  intro 𝒰 h1 h2 h3
  obtain ⟨𝒱, a, b, c, d, e⟩ := exists_refinement_of_decomp hX h 𝒰 h1 h2 h3
  exact ⟨𝒱, a, b, c, d, fun x => (e x).trans (by exact_mod_cast hn)⟩

end decomposition

section subsets

variable {Y : Type*} [TopologicalSpace Y]

/-- A piece of the subspace `S` has the same dimension as the corresponding subset of the space. -/
theorem coveringDim_preimage_val (S A : Set Y) :
    coveringDim ↥(Subtype.val ⁻¹' A : Set S) = coveringDim ↥(S ∩ A) := by
  have he : IsEmbedding fun x : (Subtype.val ⁻¹' A : Set S) => x.1.1 :=
    IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hr : range (fun x : (Subtype.val ⁻¹' A : Set S) => x.1.1) = S ∩ A := by
    ext y; constructor
    · rintro ⟨x, rfl⟩; exact ⟨x.1.2, x.2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨⟨y, h1⟩, h2⟩, rfl⟩
  exact coveringDim_congr (he.toHomeomorph.trans (Homeomorph.setCongr hr))

/-- C3 for a subset `S`, covered by countably many closed sets `A n`. -/
theorem coveringDim_set_le_zero {S : Set Y} [NormalSpace S] {A : ℕ → Set Y} (hA : ∀ n, IsClosed (A n))
    (h0 : ∀ n, coveringDim ↥(S ∩ A n) ≤ 0) (hS : S ⊆ ⋃ n, A n) : coveringDim S ≤ 0 :=
  coveringDim_le_zero_of_iUnion (A := fun n => (Subtype.val ⁻¹' A n : Set S))
    (fun n => (hA n).preimage continuous_subtype_val)
    (fun n => (coveringDim_preimage_val S (A n)).trans_le (h0 n))
    (by rw [← preimage_iUnion]; exact eq_univ_of_forall fun x => hS x.2)

/-- C4 for a subset `S`, covered by at most `n + 1` sets `A k`. -/
theorem coveringDim_set_le {X : Type*} [PseudoEMetricSpace X] {κ : Type*} [Finite κ] {n : ℕ}
    (hn : Nat.card κ ≤ n + 1) {S : Set X} {A : κ → Set X} (hS : S ⊆ ⋃ k, A k)
    (h : ∀ k, coveringDim ↥(S ∩ A k) ≤ 0) : coveringDim S ≤ n :=
  coveringDim_le_of_decomp hn (A := fun k => (Subtype.val ⁻¹' A k : Set S))
    (by rw [← preimage_iUnion]; exact eq_univ_of_forall fun x => hS x.2)
    (fun k => (coveringDim_preimage_val S (A k)).trans_le (h k))

end subsets

/-- A Lindelöf space with a basis of clopen sets has covering dimension at most zero. -/
theorem coveringDim_le_zero_of_clopen_basis {X : Type*} [TopologicalSpace X] [LindelofSpace X]
    (hb : IsTopologicalBasis {s : Set X | IsClopen s}) : coveringDim X ≤ 0 := by
  rcases isEmpty_or_nonempty X with hX | hX
  · rw [coveringDim_eq_bot_iff.2 hX]; exact bot_le
  refine coveringDim_le_zero_of_shrink fun m U hU hc => ?_
  have hloc : ∀ x, ∃ l, ∃ s : Set X, IsClopen s ∧ x ∈ s ∧ s ⊆ U l := fun x => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 (hc ▸ mem_univ x : x ∈ ⋃ l, U l)
    obtain ⟨s, hs, hx, hsU⟩ := hb.exists_subset_of_mem_open hl (hU l)
    exact ⟨l, s, hs, hx, hsU⟩
  choose l s hs hxs hsU using hloc
  obtain ⟨t, ht, htc⟩ := countable_cover_nhds fun x => (hs x).isOpen.mem_nhds (hxs x)
  have htne : t.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.1 h] at htc
    simp only [mem_empty_iff_false, iUnion_of_empty, iUnion_empty] at htc
    exact empty_ne_univ htc
  obtain ⟨g, rfl⟩ := ht.exists_eq_range htne
  let D := disjointed fun n => s (g n)
  have hD : ∀ n, IsOpen (D n) := fun n =>
    (disjointedRec (f := fun n => s (g n)) (p := fun s => IsClopen s)
      (fun _ j h => IsClopen.diff h (hs (g j))) (hs (g n))).isOpen
  refine ⟨fun k => ⋃ n : {n // l (g n) = k}, D n, fun k => isOpen_iUnion fun n => hD n,
    fun k => iUnion_subset fun n => ?_, eq_univ_of_forall fun x => ?_, fun i j hij => ?_⟩
  · obtain ⟨n, rfl⟩ := n; exact (disjointed_subset _ n).trans (hsU _)
  · have hx : x ∈ ⋃ n, D n := by
      rw [iUnion_disjointed, ← biUnion_range (f := g) (g := s), htc]; exact mem_univ x
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨l (g n), mem_iUnion.2 ⟨⟨n, rfl⟩, hn⟩⟩
  · simp only [Function.onFun, disjoint_iUnion_left, disjoint_iUnion_right]
    rintro ⟨n, rfl⟩ ⟨k, rfl⟩
    exact disjoint_disjointed _ fun h => hij (congrArg (fun n => l (g n)) h)

/-! ### The statements of `DbDefs` -/

theorem stC3 : StC3.{u} := fun _ _ _ _ hA h0 hY => coveringDim_le_zero_of_iUnion hA h0 hY

theorem stC4 : StC4.{u} := fun _ _ _ _ hX h => coveringDim_le_of_decomp (by simp) hX h

theorem stShrink : StShrink.{u} := fun _ _ =>
  ⟨fun h _ U hU hc => exists_disjoint_shrink h U hU hc, coveringDim_le_zero_of_shrink⟩

theorem stClopenBasis : StClopenBasis.{u} := fun _ _ _ hb => coveringDim_le_zero_of_clopen_basis hb

theorem stC3Basis : StC3Basis.{u} := fun _ _ _ _ _ hA h0 hY _ U hU hc =>
  exists_disjoint_shrink_of_iUnion hA (fun n => coveringDim_le_zero_of_clopen_basis
    (hasSmallInductiveDimensionLT_one_iff.1 (h0 n))) hY U hU hc

theorem stC3Set : StC3Set.{u} := fun _ _ _ _ _ hA h0 hS => coveringDim_set_le_zero hA h0 hS

theorem stC4Set : StC4Set.{u} := fun _ _ _ _ _ hS h => coveringDim_set_le (by simp) hS h

/-! ### Extreme cases: the statements are not void and not too strong -/

/-- No space at all: a union of zero sets. -/
example : coveringDim (∅ : Set ℝ) ≤ ((0 : ℕ) : WithBot ℕ∞) :=
  coveringDim_set_le (κ := Fin 0) (by simp) (A := fun _ => ∅) (by simp) (fun k => k.elim0)

/-- `n = 0`: one set of dimension at most zero. -/
example (X : Type) [MetricSpace X] (h : coveringDim (univ : Set X) ≤ 0) :
    coveringDim X ≤ ((0 : ℕ) : WithBot ℕ∞) :=
  stC4 X 0 (fun _ => univ) (iUnion_const _) fun _ => h

/-- The set of rational numbers has dimension at most zero, by C3 with points as pieces. -/
example : coveringDim (range ((↑) : ℚ → ℝ)) ≤ 0 := by
  obtain ⟨e⟩ : Nonempty (ℕ ≃ ℚ) := ⟨(Denumerable.eqv ℚ).symm⟩
  refine coveringDim_set_le_zero (A := fun n => {((e n : ℚ) : ℝ)}) (fun n => isClosed_singleton)
    (fun n => ?_) ?_
  · have : Subsingleton ↥(range ((↑) : ℚ → ℝ) ∩ {((e n : ℚ) : ℝ)}) :=
      ⟨fun x y => Subtype.ext (x.2.2.trans y.2.2.symm)⟩
    exact coveringDim_le_zero_iff_eq_zero.2 fun _ => coveringDim_eq_zero_of_finite_discrete
  · rintro _ ⟨q, rfl⟩
    exact mem_iUnion.2 ⟨e.symm q, by simp⟩

end ThickPoints.Db
