import Mathlib

/-!
# The covering dimension of a topological space

`coveringDim X` is the covering dimension (Lebesgue, Čech): the least `n ∈ {-∞, 0, 1, 2, …, ∞}` such that
every finite open cover of `X` has a finite open refinement of order at most `n + 1`, that is, a
refinement for which every point of `X` lies in at most `n + 1` members.

* **Values.** The values are in `WithBot ℕ∞ = {⊥} ∪ {0, 1, 2, …} ∪ {⊤}`, as for the other dimensions of
  Mathlib (`Order.krullDim`, `topologicalKrullDim`). `⊤` means infinite dimension.
* **The empty space** has dimension `⊥` ("minus infinity"; many authors write `-1`). It is the *only*
  space of dimension `⊥` (`coveringDim_eq_bot_iff`), and `⊥` is below every natural number. So an upper
  bound `coveringDim S ≤ n` holds for `S = ∅`, a lower bound `n ≤ coveringDim S` contains `S ≠ ∅`, and
  "if nonempty, `S` has dimension zero" is the same as `coveringDim S ≤ 0`
  (`coveringDim_le_zero_iff_eq_zero`).
* **No separate case in the definition.** In `WithBot ℕ∞` one has `⊥ + 1 = ⊥`, and no point lies in "at
  most `⊥`" sets; the inequality is then empty exactly for the empty space.
* **Subsets.** For `S : Set X` the word is `coveringDim S`: the dimension of `S` with the subspace topology.
* **Which dimension is this?** For normal spaces, in particular for subsets of `ℝ^d`, this is the usual
  covering dimension `dim`; for separable metric spaces it equals the small and the large inductive
  dimension. (These equalities are not used by the definition.)
-/

open Set

namespace ThickPoints

/-- `CoveringDimLE X n`: every finite open cover `𝒰` of `X` has a finite open refinement `𝒱`
(again a cover) such that every point of `X` lies in at most `n + 1` members of `𝒱`. -/
def CoveringDimLE (X : Type*) [TopologicalSpace X] (n : WithBot ℕ∞) : Prop :=
  ∀ 𝒰 : Set (Set X), 𝒰.Finite → (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = univ →
    ∃ 𝒱 : Set (Set X), 𝒱.Finite ∧ (∀ V ∈ 𝒱, IsOpen V) ∧ ⋃₀ 𝒱 = univ ∧
      (∀ V ∈ 𝒱, ∃ U ∈ 𝒰, V ⊆ U) ∧
      ∀ x : X, ((({V ∈ 𝒱 | x ∈ V}.encard : ℕ∞) : WithBot ℕ∞)) ≤ n + 1

/-- The **covering dimension** of a topological space: the least `n ∈ {⊥, 0, 1, …, ⊤}` such that every
finite open cover has a finite open refinement of order at most `n + 1`. The set of these `n` contains
`⊤`, so the infimum is over a nonempty set; it is attained (`coveringDim_le_iff`). -/
noncomputable def coveringDim (X : Type*) [TopologicalSpace X] : WithBot ℕ∞ :=
  sInf {n | CoveringDimLE X n}

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem CoveringDimLE.mono {m n : WithBot ℕ∞} (h : CoveringDimLE X m) (hmn : m ≤ n) :
    CoveringDimLE X n := by
  intro 𝒰 h1 h2 h3
  obtain ⟨𝒱, a, b, c, d, e⟩ := h 𝒰 h1 h2 h3
  exact ⟨𝒱, a, b, c, d, fun x => (e x).trans (by gcongr)⟩

theorem coveringDimLE_top : CoveringDimLE X ⊤ := by
  intro 𝒰 h1 h2 h3
  refine ⟨𝒰, h1, h2, h3, fun V hV => ⟨V, hV, le_rfl⟩, fun x => ?_⟩
  have : (⊤ : WithBot ℕ∞) + 1 = ⊤ := rfl
  rw [this]; exact le_top

/-- The infimum in the definition is attained. -/
theorem coveringDimLE_coveringDim : CoveringDimLE X (coveringDim X) :=
  csInf_mem (s := {n | CoveringDimLE X n}) ⟨⊤, coveringDimLE_top⟩

/-- `dim X ≤ n` says what it should: every finite open cover has a finite open refinement of
order at most `n + 1`. -/
theorem coveringDim_le_iff {n : WithBot ℕ∞} : coveringDim X ≤ n ↔ CoveringDimLE X n :=
  ⟨fun h => coveringDimLE_coveringDim.mono h, fun h => sInf_le h⟩

/-- For a natural number `n`, in plain words: at most `n + 1` members at every point, with the number
of members counted in `ℕ∞`. -/
theorem coveringDim_le_natCast_iff {n : ℕ} : coveringDim X ≤ n ↔
    ∀ 𝒰 : Set (Set X), 𝒰.Finite → (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = univ →
      ∃ 𝒱 : Set (Set X), 𝒱.Finite ∧ (∀ V ∈ 𝒱, IsOpen V) ∧ ⋃₀ 𝒱 = univ ∧
        (∀ V ∈ 𝒱, ∃ U ∈ 𝒰, V ⊆ U) ∧ ∀ x : X, {V ∈ 𝒱 | x ∈ V}.encard ≤ n + 1 := by
  rw [coveringDim_le_iff]
  have : ∀ k : ℕ∞, ((k : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) + 1) ↔ k ≤ n + 1 := fun k => by
    have h : ((n : WithBot ℕ∞) + 1) = (((n : ℕ∞) + 1 : ℕ∞) : WithBot ℕ∞) := by push_cast; rfl
    rw [h, WithBot.coe_le_coe]
  simp only [CoveringDimLE, this]

/-- Only the empty space has dimension `⊥`. -/
theorem coveringDim_eq_bot_iff : coveringDim X = ⊥ ↔ IsEmpty X := by
  rw [← le_bot_iff, coveringDim_le_iff]
  constructor
  · intro h
    by_contra hne
    rw [not_isEmpty_iff] at hne
    obtain ⟨x⟩ := hne
    obtain ⟨𝒱, -, -, -, -, e⟩ := h {univ} (finite_singleton _) (by simp) (by simp)
    have := e x
    rw [WithBot.bot_add, le_bot_iff] at this
    exact WithBot.coe_ne_bot this
  · intro _ 𝒰 _ _ _
    exact ⟨∅, finite_empty, by simp, Subsingleton.elim _ _, by simp, fun x => isEmptyElim x⟩

theorem coveringDim_nonneg_iff : 0 ≤ coveringDim X ↔ Nonempty X := by
  rw [← not_isEmpty_iff, ← coveringDim_eq_bot_iff]
  constructor
  · intro h h'; rw [h'] at h; exact absurd h (by decide)
  · intro h
    obtain ⟨k, hk⟩ := WithBot.ne_bot_iff_exists.1 h
    rw [← hk]; exact WithBot.coe_le_coe.2 bot_le

/-- "If nonempty, it has covering dimension zero." -/
theorem coveringDim_le_zero_iff_eq_zero :
    coveringDim X ≤ 0 ↔ (Nonempty X → coveringDim X = 0) := by
  constructor
  · intro h hne; exact le_antisymm h (coveringDim_nonneg_iff.2 hne)
  · intro h
    rcases isEmpty_or_nonempty X with h0 | h0
    · rw [coveringDim_eq_bot_iff.2 h0]; exact bot_le
    · exact (h h0).le

/-- Dimension at most zero, in the usual form: every finite open cover has a finite refinement by
pairwise disjoint open sets. -/
theorem coveringDim_le_zero_iff : coveringDim X ≤ 0 ↔
    ∀ 𝒰 : Set (Set X), 𝒰.Finite → (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = univ →
      ∃ 𝒱 : Set (Set X), 𝒱.Finite ∧ (∀ V ∈ 𝒱, IsOpen V) ∧ ⋃₀ 𝒱 = univ ∧
        (∀ V ∈ 𝒱, ∃ U ∈ 𝒰, V ⊆ U) ∧ 𝒱.PairwiseDisjoint id := by
  have key : ∀ 𝒱 : Set (Set X), (∀ x : X, {V ∈ 𝒱 | x ∈ V}.encard ≤ ((0 : ℕ) : ℕ∞) + 1) ↔
      𝒱.PairwiseDisjoint id := by
    intro 𝒱
    simp only [Nat.cast_zero, zero_add, encard_le_one_iff]
    constructor
    · intro h V hV W hW hne
      rw [Function.onFun, Set.disjoint_left]
      exact fun x hx hy => hne (h x V W ⟨hV, hx⟩ ⟨hW, hy⟩)
    · intro h x V W hV hW
      by_contra hne
      exact Set.disjoint_left.1 (h hV.1 hW.1 hne) hV.2 hW.2
  have := coveringDim_le_natCast_iff (X := X) (n := 0)
  simp only [key] at this
  simpa using this

/-! ### Subspaces and homeomorphisms -/

/-- A space which embeds as a closed subset has at most the dimension of the space around it. -/
theorem coveringDim_le_of_isClosedEmbedding {f : X → Y} (hf : Topology.IsClosedEmbedding f) :
    coveringDim X ≤ coveringDim Y := by
  rw [coveringDim_le_iff]
  intro 𝒰 h1 h2 h3
  have hex : ∀ U : Set X, ∃ W : Set Y, IsOpen U → IsOpen W ∧ f ⁻¹' W = U := fun U => by
    by_cases hU : IsOpen U
    · obtain ⟨W, a, b⟩ := hf.isInducing.isOpen_iff.1 hU; exact ⟨W, fun _ => ⟨a, b⟩⟩
    · exact ⟨univ, fun h => absurd h hU⟩
  choose w hw using hex
  obtain ⟨𝒱, a, b, c, d, e⟩ := coveringDimLE_coveringDim (X := Y) (insert (range f)ᶜ (w '' 𝒰))
    ((h1.image _).insert _) (by
      rintro _ (rfl | ⟨U, hU, rfl⟩)
      · exact hf.isClosed_range.isOpen_compl
      · exact (hw U (h2 U hU)).1) (by
      refine eq_univ_of_forall fun y => ?_
      by_cases hy : y ∈ range f
      · obtain ⟨x, rfl⟩ := hy
        have : x ∈ ⋃₀ 𝒰 := h3 ▸ mem_univ x
        obtain ⟨U, hU, hx⟩ := this
        refine ⟨w U, Or.inr ⟨U, hU, rfl⟩, ?_⟩
        rw [← (hw U (h2 U hU)).2] at hx; exact hx
      · exact ⟨_, Or.inl rfl, hy⟩)
  refine ⟨(preimage f) '' {V ∈ 𝒱 | (f ⁻¹' V).Nonempty}, (a.subset (sep_subset _ _)).image _, ?_, ?_,
    ?_, fun x => ?_⟩
  · rintro _ ⟨V, hV, rfl⟩; exact (b V hV.1).preimage hf.continuous
  · refine eq_univ_of_forall fun x => ?_
    have : f x ∈ ⋃₀ 𝒱 := c ▸ mem_univ _
    obtain ⟨V, hV, hx⟩ := this
    exact ⟨_, ⟨V, ⟨hV, ⟨x, hx⟩⟩, rfl⟩, hx⟩
  · rintro _ ⟨V, ⟨hV, x, hx⟩, rfl⟩
    obtain ⟨W, hW, hVW⟩ := d V hV
    rcases hW with rfl | ⟨U, hU, rfl⟩
    · exact absurd (mem_range_self x) (hVW hx)
    · exact ⟨U, hU, (preimage_mono hVW).trans_eq (hw U (h2 U hU)).2⟩
  · refine le_trans (WithBot.coe_le_coe.2 ?_) (e (f x))
    refine le_trans (encard_le_encard ?_) (encard_image_le (preimage f) {V ∈ 𝒱 | f x ∈ V})
    rintro _ ⟨⟨V, hV, rfl⟩, hx⟩
    exact ⟨V, ⟨hV.1, hx⟩, rfl⟩

/-- The covering dimension is a topological invariant. -/
theorem coveringDim_congr (e : X ≃ₜ Y) : coveringDim X = coveringDim Y :=
  le_antisymm (coveringDim_le_of_isClosedEmbedding e.isClosedEmbedding)
    (coveringDim_le_of_isClosedEmbedding e.symm.isClosedEmbedding)

/-! ### First values -/

/-- A nonempty finite discrete space, for example a point, has dimension zero. -/
theorem coveringDim_eq_zero_of_finite_discrete [Finite X] [DiscreteTopology X] [Nonempty X] :
    coveringDim X = 0 := by
  refine coveringDim_le_zero_iff_eq_zero.1 (coveringDim_le_zero_iff.2 fun 𝒰 _ _ h3 => ?_) ‹_›
  refine ⟨range fun x : X => {x}, finite_range _, by simp, ?_, ?_, ?_⟩
  · exact eq_univ_of_forall fun x => ⟨{x}, ⟨x, rfl⟩, rfl⟩
  · rintro _ ⟨x, rfl⟩
    have : x ∈ ⋃₀ 𝒰 := h3 ▸ mem_univ x
    obtain ⟨U, hU, hx⟩ := this
    exact ⟨U, hU, by simpa using hx⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
    simp only [Function.onFun, id, disjoint_singleton]
    exact fun h => hne (by rw [h])

/-- A connected set with two points, in a space where points are closed, has dimension at least one. -/
theorem one_le_coveringDim_of_connected [T1Space X] [PreconnectedSpace X] [Nontrivial X] :
    1 ≤ coveringDim X := by
  by_contra hlt
  have h0 : coveringDim X ≤ 0 := by
    rcases eq_or_ne (coveringDim X) ⊥ with h | h
    · rw [h]; exact bot_le
    · obtain ⟨k, hk⟩ := WithBot.ne_bot_iff_exists.1 h
      rw [← hk] at hlt ⊢
      have h1 : ¬ (1 : ℕ∞) ≤ k := fun h => hlt (WithBot.coe_le_coe.2 h)
      have h2 : k = 0 := by rwa [not_le, Order.lt_one_iff] at h1
      rw [h2]; rfl
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨𝒱, -, b, c, d, e⟩ := coveringDim_le_zero_iff.1 h0 {{x}ᶜ, {y}ᶜ} (by simp)
    (by rintro _ (rfl | rfl) <;> exact isOpen_compl_singleton) (by
      refine eq_univ_of_forall fun z => ?_
      by_cases hz : z = x
      · exact ⟨{y}ᶜ, by simp, by rw [hz]; exact hxy⟩
      · exact ⟨{x}ᶜ, by simp, hz⟩)
  have hx : x ∈ ⋃₀ 𝒱 := c ▸ mem_univ x
  obtain ⟨V, hV, hxV⟩ := hx
  have hcl : IsClopen V := by
    refine ⟨⟨?_⟩, b V hV⟩
    have : Vᶜ = ⋃₀ (𝒱 \ {V}) := by
      ext z; constructor
      · intro hz
        have : z ∈ ⋃₀ 𝒱 := c ▸ mem_univ z
        obtain ⟨W, hW, hzW⟩ := this
        exact ⟨W, ⟨hW, fun h => hz (h ▸ hzW)⟩, hzW⟩
      · rintro ⟨W, ⟨hW, hne⟩, hzW⟩ hzV
        exact Set.disjoint_left.1 (e hW hV hne) hzW hzV
    rw [this]; exact isOpen_sUnion fun W hW => b W hW.1
  have huniv : V = univ := hcl.eq_univ ⟨x, hxV⟩
  obtain ⟨U, hU, hVU⟩ := d V hV
  rw [huniv] at hVU
  rcases hU with rfl | rfl
  · exact hVU (mem_univ x) rfl
  · exact hVU (mem_univ y) rfl

/-- A set of dimension at most zero in a space where points are closed is totally disconnected: it has
no connected subset with two points. -/
theorem isTotallyDisconnected_of_coveringDim_le_zero [T1Space X] {S : Set X}
    (hS : coveringDim S ≤ 0) : IsTotallyDisconnected S := by
  intro C hCS hC x hx y hy
  by_contra hne
  -- the closure of `C` in `S` is connected, closed in `S`, and has two points
  let C' : Set S := closure (Subtype.val ⁻¹' C)
  have hpre : IsPreconnected (Subtype.val ⁻¹' C : Set S) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 hCS]
    exact hC
  have : PreconnectedSpace C' := Subtype.preconnectedSpace hpre.closure
  have : Nontrivial C' := ⟨⟨⟨x, hCS hx⟩, subset_closure hx⟩, ⟨⟨y, hCS hy⟩, subset_closure hy⟩,
    fun h => hne (congrArg (fun z => ((z : C') : S).1) h)⟩
  have h1 := one_le_coveringDim_of_connected (X := C')
  have h2 := coveringDim_le_of_isClosedEmbedding (isClosed_closure (s := (Subtype.val ⁻¹' C :
    Set S))).isClosedEmbedding_subtypeVal
  exact absurd ((h1.trans h2).trans hS) (by decide)

/-- For compact sets the two notions agree: a compact totally disconnected Hausdorff space has
dimension at most zero. -/
theorem coveringDim_le_zero_of_compact [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] :
    coveringDim X ≤ 0 := by
  rw [coveringDim_le_zero_iff]
  intro 𝒰 h1 h2 h3
  have hloc : ∀ x : X, ∃ V : Set X, IsClopen V ∧ x ∈ V ∧ ∃ U ∈ 𝒰, V ⊆ U := fun x => by
    have : x ∈ ⋃₀ 𝒰 := h3 ▸ mem_univ x
    obtain ⟨U, hU, hx⟩ := this
    obtain ⟨V, hV, hxV, hVU⟩ := compact_exists_isClopen_in_isOpen (h2 U hU) hx
    exact ⟨V, hV, hxV, U, hU, hVU⟩
  choose v hv hxv hvU using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover v (fun x => (hv x).isOpen)
    (fun x _ => mem_iUnion.2 ⟨x, hxv x⟩)
  -- make the finite clopen cover disjoint
  let l : ℕ → Set X := fun i => if h : i < t.toList.length then v (t.toList.get ⟨i, h⟩) else ∅
  have hl : ∀ i, IsClopen (l i) := fun i => by
    by_cases h : i < t.toList.length
    · simp only [l, h, dite_eq_left]; exact hv _
    · simp only [l, h, dite_eq_right, not_false_iff]; exact isClopen_empty
  have hfin : {i : ℕ | i < t.toList.length}.Finite := finite_lt_nat _
  refine ⟨(disjointed l) '' {i : ℕ | i < t.toList.length}, hfin.image _, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨i, -, rfl⟩
    exact (disjointedRec (f := l) (p := fun s => IsClopen s)
      (fun _ j h => IsClopen.diff h (hl j)) (hl i)).isOpen
  · refine eq_univ_of_forall fun x => ?_
    have hx : x ∈ ⋃ i, disjointed l i := by
      rw [iUnion_disjointed]
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht (mem_univ x))
      obtain ⟨n, hn, hget⟩ := List.getElem_of_mem (Finset.mem_toList.2 hy)
      refine mem_iUnion.2 ⟨n, ?_⟩
      simp only [l, hn, dite_eq_left]
      simpa [hget] using hxy
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    refine ⟨_, ⟨i, ?_, rfl⟩, hi⟩
    by_contra h
    have h' : ¬ i < t.toList.length := h
    have := disjointed_subset l i hi
    simp only [l, h', dite_eq_right, not_false_iff] at this
    exact this
  · rintro _ ⟨i, hi, rfl⟩
    have hi' : i < t.toList.length := hi
    obtain ⟨U, hU, hs⟩ := hvU (t.toList.get ⟨i, hi'⟩)
    refine ⟨U, hU, (disjointed_subset l i).trans ?_⟩
    simp only [l, hi', dite_eq_left]; exact hs
  · rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩ hne
    exact disjoint_disjointed l (fun h => hne (by rw [h]))

end ThickPoints
