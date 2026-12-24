import ThickPoints.DbDefs

/-!
# Disjoint shrinkings; the zero-dimensional sum theorem (C3)
-/

open Set Topology TopologicalSpace

namespace ThickPoints.Db

universe u

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Dimension at most zero gives a disjoint open shrinking of every finite open cover. -/
theorem exists_disjoint_shrink {ι : Type*} [Finite ι] (h : coveringDim X ≤ 0) (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hc : ⋃ i, U i = univ) :
    ∃ V : ι → Set X, (∀ i, IsOpen (V i)) ∧ (∀ i, V i ⊆ U i) ∧ ⋃ i, V i = univ ∧
      Pairwise (Function.onFun Disjoint V) := by
  obtain ⟨𝒱, -, b, c, d, e⟩ := coveringDim_le_zero_iff.1 h (range U) (finite_range U)
    (by rintro _ ⟨i, rfl⟩; exact hU i) (by rw [sUnion_range, hc])
  have d' : ∀ V : 𝒱, ∃ i, V.1 ⊆ U i := fun V => by
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := d V.1 V.2; exact ⟨i, hi⟩
  choose f hf using d'
  refine ⟨fun i => ⋃ V : {V : 𝒱 // f V = i}, V.1.1, fun i => isOpen_iUnion fun V => b _ V.1.2,
    fun i => iUnion_subset fun V => ?_, eq_univ_of_forall fun x => ?_, fun i j hij => ?_⟩
  · obtain ⟨V, rfl⟩ := V; exact hf V
  · obtain ⟨V, hV, hx⟩ : x ∈ ⋃₀ 𝒱 := c ▸ mem_univ x
    exact mem_iUnion.2 ⟨f ⟨V, hV⟩, mem_iUnion.2 ⟨⟨⟨V, hV⟩, rfl⟩, hx⟩⟩
  · simp only [Function.onFun, disjoint_iUnion_left, disjoint_iUnion_right]
    rintro ⟨V, rfl⟩ ⟨W, rfl⟩
    exact e W.2 V.2 fun h => hij (congrArg f (Subtype.ext h))

/-- The converse: disjoint shrinkings of the covers indexed by `Fin m` give dimension at most zero. -/
theorem coveringDim_le_zero_of_shrink
    (h : ∀ (m : ℕ) (U : Fin m → Set X), (∀ l, IsOpen (U l)) → ⋃ l, U l = univ →
      ∃ V : Fin m → Set X, (∀ l, IsOpen (V l)) ∧ (∀ l, V l ⊆ U l) ∧ ⋃ l, V l = univ ∧
        Pairwise (Function.onFun Disjoint V)) : coveringDim X ≤ 0 := by
  rw [coveringDim_le_zero_iff]
  intro 𝒰 h1 h2 h3
  obtain ⟨m, U, -, rfl⟩ := h1.fin_param
  obtain ⟨V, a, b, c, d⟩ := h m U (fun l => h2 _ ⟨l, rfl⟩) (by rw [← sUnion_range, h3])
  refine ⟨range V, finite_range V, ?_, by rw [sUnion_range, c], ?_, ?_⟩
  · rintro _ ⟨l, rfl⟩; exact a l
  · rintro _ ⟨l, rfl⟩; exact ⟨U l, ⟨l, rfl⟩, b l⟩
  · rintro _ ⟨l, rfl⟩ _ ⟨k, rfl⟩ hne
    exact d fun h => hne (congrArg V h)

/-- In a normal space a finite disjoint family of closed sets, each inside an open set, has open
neighbourhoods with pairwise disjoint closures inside these open sets. -/
theorem exists_thickening [NormalSpace Y] {ι : Type*} [Finite ι] {D U : ι → Set Y}
    (hD : ∀ i, IsClosed (D i)) (hU : ∀ i, IsOpen (U i)) (hDU : ∀ i, D i ⊆ U i)
    (hdis : Pairwise (Function.onFun Disjoint D)) :
    ∃ W : ι → Set Y, (∀ i, IsOpen (W i)) ∧ (∀ i, D i ⊆ W i) ∧ (∀ i, closure (W i) ⊆ U i) ∧
      Pairwise (Function.onFun Disjoint fun i => closure (W i)) := by
  have cl : ∀ (F : ι → Set Y), (∀ i, IsClosed (F i)) → ∀ i, IsClosed (⋃ j : {j // j ≠ i}, F j.1) :=
    fun F hF i => isClosed_iUnion_of_finite fun j => hF _
  have h1 : ∀ i, ∃ E, IsOpen E ∧ D i ⊆ E ∧ closure E ⊆ U i \ ⋃ j : {j // j ≠ i}, D j := fun i =>
    normal_exists_closure_subset (hD i) ((hU i).sdiff (cl D hD i))
      (subset_sdiff.2 ⟨hDU i, disjoint_iUnion_right.2 fun j => hdis j.2.symm⟩)
  choose E hE hDE hEU using h1
  have h2 : ∀ i, ∃ W, IsOpen W ∧ D i ⊆ W ∧ closure W ⊆ E i \ ⋃ j : {j // j ≠ i}, closure (E j) :=
    fun i => normal_exists_closure_subset (hD i) ((hE i).sdiff (cl _ (fun _ => isClosed_closure) i))
      (subset_sdiff.2 ⟨hDE i, disjoint_iUnion_right.2 fun j => Set.disjoint_right.2 fun x hx hx' =>
        (hEU j hx).2 (mem_iUnion.2 ⟨⟨i, j.2.symm⟩, hx'⟩)⟩)
  choose W hW hDW hWE using h2
  refine ⟨W, hW, hDW, fun i x hx => (hEU i (subset_closure (hWE i hx).1)).1, fun i j hij => ?_⟩
  exact Set.disjoint_left.2 fun x hx hy =>
    (hWE i hx).2 (mem_iUnion.2 ⟨⟨j, hij.symm⟩, subset_closure (hWE j hy).1⟩)

/-- One step of the induction: the open sets `W i` with disjoint closures are enlarged so that they
cover one more closed set `A` of dimension at most zero. -/
theorem exists_step [NormalSpace Y] {ι : Type*} [Finite ι] {U : ι → Set Y} (hU : ∀ i, IsOpen (U i))
    (hc : ⋃ i, U i = univ) {A : Set Y} (hA : IsClosed A) (h0 : coveringDim A ≤ 0) {W : ι → Set Y}
    (hWU : ∀ i, closure (W i) ⊆ U i)
    (hdis : Pairwise (Function.onFun Disjoint fun i => closure (W i))) :
    ∃ W' : ι → Set Y, (∀ i, IsOpen (W' i)) ∧ (∀ i, W i ⊆ W' i) ∧ A ⊆ ⋃ i, W' i ∧
      (∀ i, closure (W' i) ⊆ U i) ∧ Pairwise (Function.onFun Disjoint fun i => closure (W' i)) := by
  let O : ι → Set Y := fun i => U i \ ⋃ j : {j // j ≠ i}, closure (W j)
  have hO : ∀ i, IsOpen (O i) := fun i =>
    (hU i).sdiff (isClosed_iUnion_of_finite fun j => isClosed_closure)
  have hOc : ∀ y, ∃ i, y ∈ O i := fun y => by
    by_cases hy : ∃ j, y ∈ closure (W j)
    · obtain ⟨j, hj⟩ := hy
      refine ⟨j, hWU j hj, fun h => ?_⟩
      obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exact Set.disjoint_left.1 (hdis k.2) hk hj
    · obtain ⟨i, hi⟩ : ∃ i, y ∈ U i := mem_iUnion.1 (hc ▸ mem_univ y)
      exact ⟨i, hi, fun h => hy ((mem_iUnion.1 h).imp' _ fun _ => id)⟩
  obtain ⟨V, a, b, c, d⟩ := exists_disjoint_shrink h0 (fun i => (Subtype.val ⁻¹' O i : Set A))
    (fun i => (hO i).preimage continuous_subtype_val)
    (eq_univ_of_forall fun x => mem_iUnion.2 (hOc x.1))
  have hVcl : ∀ i, IsClosed (V i) := fun i => by
    have : (V i)ᶜ = ⋃ j : {j // j ≠ i}, V j := by
      ext x; constructor
      · intro hx
        obtain ⟨j, hj⟩ := mem_iUnion.1 (c ▸ mem_univ x : x ∈ ⋃ i, V i)
        exact mem_iUnion.2 ⟨⟨j, fun h => hx (h ▸ hj)⟩, hj⟩
      · intro hx hxi
        obtain ⟨j, hj⟩ := mem_iUnion.1 hx
        exact Set.disjoint_left.1 (d j.2) hj hxi
    exact ⟨by rw [this]; exact isOpen_iUnion fun j => a j⟩
  have hCO : ∀ i, Subtype.val '' V i ⊆ O i := fun i => image_subset_iff.2 (b i)
  have hWC : ∀ i j, i ≠ j → Disjoint (closure (W i)) (Subtype.val '' V j) := fun i j hij =>
    Set.disjoint_left.2 fun x hx hx' => (hCO j hx').2 (mem_iUnion.2 ⟨⟨i, hij⟩, hx⟩)
  obtain ⟨W', p, q, r, s⟩ := exists_thickening (D := fun i => closure (W i) ∪ Subtype.val '' V i)
    (U := U) (fun i => isClosed_closure.union (hA.isClosedEmbedding_subtypeVal.isClosedMap _ (hVcl i)))
    hU (fun i => union_subset (hWU i) ((hCO i).trans sdiff_subset)) (fun i j hij => by
      simp only [Function.onFun, disjoint_union_left, disjoint_union_right]
      exact ⟨⟨hdis hij, (hWC j i hij.symm).symm⟩, hWC i j hij,
        (disjoint_image_iff Subtype.val_injective).2 (d hij)⟩)
  refine ⟨W', p, fun i => (subset_closure.trans subset_union_left).trans (q i), fun x hx => ?_, r, s⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (c ▸ mem_univ (⟨x, hx⟩ : A) : (⟨x, hx⟩ : A) ∈ ⋃ i, V i)
  exact mem_iUnion.2 ⟨i, q i (Or.inr ⟨_, hi, rfl⟩)⟩

/-- **C3**, with any finite index type: countable closed sum of sets of dimension at most zero. -/
theorem exists_disjoint_shrink_of_iUnion [NormalSpace Y] {A : ℕ → Set Y} (hA : ∀ n, IsClosed (A n))
    (h0 : ∀ n, coveringDim (A n) ≤ 0) (hY : ⋃ n, A n = univ) {ι : Type*} [Finite ι] (U : ι → Set Y)
    (hU : ∀ i, IsOpen (U i)) (hc : ⋃ i, U i = univ) :
    ∃ V : ι → Set Y, (∀ i, IsOpen (V i)) ∧ (∀ i, V i ⊆ U i) ∧ ⋃ i, V i = univ ∧
      Pairwise (Function.onFun Disjoint V) := by
  let P := {W : ι → Set Y // (∀ i, IsOpen (W i)) ∧ (∀ i, closure (W i) ⊆ U i) ∧
    Pairwise (Function.onFun Disjoint fun i => closure (W i))}
  have hstep : ∀ (n : ℕ) (W : P), ∃ W' : P, (∀ i, W.1 i ⊆ W'.1 i) ∧ A n ⊆ ⋃ i, W'.1 i := by
    rintro n ⟨W, -, h2, h3⟩
    obtain ⟨W', a, b, c, d, e⟩ := exists_step hU hc (hA n) (h0 n) h2 h3
    exact ⟨⟨W', a, d, e⟩, b, c⟩
  choose F hF hFA using hstep
  let W : ℕ → P := fun n => Nat.rec ⟨fun _ => ∅, by simp, by simp, fun i j _ => by simp [Function.onFun]⟩ F n
  have hmono : ∀ i, Monotone fun n => (W n).1 i := fun i => monotone_nat_of_le_succ fun n => hF n (W n) i
  refine ⟨fun i => ⋃ n, (W n).1 i, fun i => isOpen_iUnion fun n => (W n).2.1 i,
    fun i => iUnion_subset fun n => subset_closure.trans ((W n).2.2.1 i),
    eq_univ_of_forall fun y => ?_, fun i j hij => ?_⟩
  · obtain ⟨n, hn⟩ := mem_iUnion.1 (hY ▸ mem_univ y : y ∈ ⋃ n, A n)
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hFA n (W n) hn)
    exact mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨n + 1, hi⟩⟩
  · refine Set.disjoint_left.2 fun y hy hy' => ?_
    obtain ⟨n, hn⟩ := mem_iUnion.1 hy
    obtain ⟨k, hk⟩ := mem_iUnion.1 hy'
    exact Set.disjoint_left.1 ((W (max n k)).2.2.2 hij)
      (subset_closure (hmono i (le_max_left n k) hn)) (subset_closure (hmono j (le_max_right n k) hk))

/-- **C3.** A normal space which is a countable union of closed subsets of covering dimension at most
zero has covering dimension at most zero. -/
theorem coveringDim_le_zero_of_iUnion [NormalSpace Y] {A : ℕ → Set Y} (hA : ∀ n, IsClosed (A n))
    (h0 : ∀ n, coveringDim (A n) ≤ 0) (hY : ⋃ n, A n = univ) : coveringDim Y ≤ 0 :=
  coveringDim_le_zero_of_shrink fun _ U hU hc => exists_disjoint_shrink_of_iUnion hA h0 hY U hU hc

end ThickPoints.Db
