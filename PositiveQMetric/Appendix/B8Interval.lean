import HigherDimLQGMetric.Topology.NonSep

/-!
# Compact interval subsets: a nonseparation adapter

Theorem B.8 of the positive-Q metric paper (16 November 2026, p. 112) allows
compact sets homeomorphic to closed subsets of intervals, not just arcs.
This file adapts the proved bisection argument in
`HigherDimLQGMetric.Topology.NonSep` to precisely that extra generality.
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric.Appendix

open Set Metric
open HigherDimLFPP (Rd)
open HigherDimLQGMetric.Topology

variable {d : ℕ}

private def intervalSlice {X : Type*} {K : Set ℝ} (α : K → X) (a b : ℝ) : Set X :=
  α '' {t : K | a ≤ (t : ℝ) ∧ (t : ℝ) ≤ b}

private lemma isCompact_intervalSlice {X : Type*} [TopologicalSpace X] {K : Set ℝ}
    (hK : IsCompact K) (α : C(K, X)) (a b : ℝ) : IsCompact (intervalSlice α a b) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact ((isClosed_le continuous_const continuous_subtype_val).inter
    (isClosed_le continuous_subtype_val continuous_const)).isCompact.image α.continuous

private lemma intervalSlice_subset_range {X : Type*} {K : Set ℝ} (α : K → X)
    (a b : ℝ) : intervalSlice α a b ⊆ range α := image_subset_range _ _

private lemma intervalSlice_union {X : Type*} {K : Set ℝ} (α : K → X)
    {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b) :
    intervalSlice α a m ∪ intervalSlice α m b = intervalSlice α a b := by
  ext z
  constructor
  · rintro (⟨t, ⟨h1, h2⟩, rfl⟩ | ⟨t, ⟨h1, h2⟩, rfl⟩)
    · exact ⟨t, ⟨h1, h2.trans hmb⟩, rfl⟩
    · exact ⟨t, ⟨ham.trans h1, h2⟩, rfl⟩
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
    rcases le_total (t : ℝ) m with h | h
    · exact Or.inl ⟨t, ⟨h1, h⟩, rfl⟩
    · exact Or.inr ⟨t, ⟨h, h2⟩, rfl⟩

private lemma intervalSlice_inter_subsingleton {X : Type*} {K : Set ℝ} {α : K → X}
    (hα : Function.Injective α) (a m b : ℝ) :
    (intervalSlice α a m ∩ intervalSlice α m b).Subsingleton := by
  rintro _ ⟨⟨t₁, ⟨-, h1⟩, rfl⟩, ⟨t₂, ⟨h2, -⟩, h12⟩⟩
    _ ⟨⟨t₃, ⟨-, h3⟩, rfl⟩, ⟨t₄, ⟨h4, -⟩, h34⟩⟩
  have e12 := hα h12
  have e34 := hα h34
  subst e12
  subst e34
  have : t₂ = t₄ := Subtype.ext (by linarith)
  rw [this]

/-- Local ingredient for Theorem B.8 (paper p. 112): in dimension at least three,
removing an injective continuous image of a compact real subset does not prevent
two points of a ball from being joined inside that ball's complement. This is
the compact-subset version of `joinedIn_ball_diff_range`. -/
theorem joinedIn_ball_diff_intervalSubset (hd : 3 ≤ d) {K : Set ℝ} (hK : IsCompact K)
    (α : C(K, Rd d)) (hα : Function.Injective α) (c : Rd d) (ρ : ℝ)
    {x y : Rd d} (hx : x ∈ ball c ρ \ range α) (hy : y ∈ ball c ρ \ range α) :
    JoinedIn (ball c ρ \ range α) x y := by
  by_cases hne : K.Nonempty
  swap
  · have hrange : range α = ∅ := by
      ext z
      constructor
      · rintro ⟨t, rfl⟩
        exact (hne ⟨t, t.2⟩).elim
      · simp
    rw [hrange, sdiff_empty] at hx hy ⊢
    exact JoinedIn.of_segment_subset ((convex_ball c ρ).segment_subset hx hy)
  obtain ⟨a, ha⟩ := hK.bddBelow
  obtain ⟨b, hb⟩ := hK.bddAbove
  have hab : a ≤ b := by
    obtain ⟨t, ht⟩ := hne
    exact (ha ht).trans (hb ht)
  have hrange : intervalSlice α a b = range α := by
    apply Subset.antisymm (intervalSlice_subset_range α a b)
    rintro z ⟨t, rfl⟩
    exact ⟨t, ⟨ha t.2, hb t.2⟩, rfl⟩
  have hxA : ∀ a b, x ∈ ball c ρ \ intervalSlice α a b :=
    fun a b => ⟨hx.1, fun h => hx.2 (intervalSlice_subset_range α a b h)⟩
  have hyA : ∀ a b, y ∈ ball c ρ \ intervalSlice α a b :=
    fun a b => ⟨hy.1, fun h => hy.2 (intervalSlice_subset_range α a b h)⟩
  by_contra hxy
  refine bisection_false (fun a b => ¬ JoinedIn (ball c ρ \ intervalSlice α a b) x y)
    hab (by rwa [hrange]) ?_ ?_
  · intro a' b' _ hab' _ hP
    by_contra h
    rw [not_or, not_not, not_not] at h
    apply hP
    set m := (a' + b') / 2 with hm
    have hW : LoopsContractibleIn
        ((ball c ρ \ intervalSlice α a' m) ∪ (ball c ρ \ intervalSlice α m b')) := by
      rw [← sdiff_inter]
      exact loopsContractibleIn_ball_diff_of_subsingleton hd c ρ
        (intervalSlice_inter_subsingleton hα a' m b')
    have key := joinedIn_inter_of_joinedIn
      (isOpen_ball.sdiff (isCompact_intervalSlice hK α a' m).isClosed)
      (isOpen_ball.sdiff (isCompact_intervalSlice hK α m b').isClosed)
      hW ⟨hyA a' m, hyA m b'⟩ h.1 h.2
    rwa [sdiff_inter_sdiff,
      intervalSlice_union α (by rw [hm]; linarith) (by rw [hm]; linarith)] at key
  · intro t _
    by_cases ht : t ∈ K
    · set p := α ⟨t, ht⟩ with hp
      have hpx : x ∈ ball c ρ \ {p} :=
        ⟨hx.1, fun h => hx.2 ⟨_, (mem_singleton_iff.1 h).symm⟩⟩
      have hpy : y ∈ ball c ρ \ {p} :=
        ⟨hy.1, fun h => hy.2 ⟨_, (mem_singleton_iff.1 h).symm⟩⟩
      obtain ⟨γ, hγ⟩ := joinedIn_ball_diff_singleton (by omega) c p ρ hpx hpy
      have hclosed : IsClosed (range γ) := (isCompact_range γ.continuous).isClosed
      have hpγ : p ∉ range γ := by
        rintro ⟨s, hs⟩
        exact (hγ s).2 hs
      obtain ⟨ε, hε, hεγ⟩ := Metric.isOpen_iff.1 hclosed.isOpen_compl p hpγ
      obtain ⟨η, hη, hηα⟩ := Metric.continuous_iff.1 α.continuous ⟨t, ht⟩ ε hε
      refine ⟨η, hη, fun a' b' ha' hb' hab' hP => hP ⟨γ, fun s => ⟨(hγ s).1, ?_⟩⟩⟩
      rintro ⟨u, ⟨hu1, hu2⟩, hu⟩
      have hdist : dist (α u) p < ε := by
        apply hηα
        rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
        simp only
        constructor <;> linarith
      exact hεγ (mem_ball.2 (hu ▸ hdist)) ⟨s, rfl⟩
    · obtain ⟨η, hη, hηK⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl t ht
      refine ⟨η, hη, fun a' b' ha' hb' hab' hP => hP ?_⟩
      have hempty : intervalSlice α a' b' = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro z ⟨u, ⟨hu1, hu2⟩, rfl⟩
        apply hηK (show (u : ℝ) ∈ ball t η from ?_) u.2
        rw [mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith
      rw [hempty, sdiff_empty]
      exact JoinedIn.of_segment_subset ((convex_ball c ρ).segment_subset hx.1 hy.1)

/-- Empty-interior assertion used in Theorem B.8 (paper p. 112), in dimension
at least two. No injective continuous image of a compact real subset contains
a ball of positive radius. -/
theorem not_ball_subset_intervalSubset (hd : 2 ≤ d) {K : Set ℝ} (hK : IsCompact K)
    (α : C(K, Rd d)) (hα : Function.Injective α) (c : Rd d) {r : ℝ} (hr : 0 < r) :
    ¬ ball c r ⊆ range α := by
  intro hsub
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : NeZero d := ⟨by omega⟩
  let e := (α.continuous.isClosedEmbedding hα).isEmbedding.toHomeomorph
  let g : ball c r → ℝ := fun z => (e.symm ⟨z, hsub z.2⟩ : ℝ)
  have hg : Continuous g := continuous_subtype_val.comp
    (e.symm.continuous.comp (continuous_subtype_val.subtype_mk fun z => hsub z.2))
  have hgi : Function.Injective g := by
    intro z z' h
    have he := e.symm.injective (Subtype.ext h)
    exact Subtype.ext (congrArg (fun z : range α => (z : Rd d)) he)
  have hnt : (ball c r).Nontrivial :=
    (infinite_of_mem_nhds c (ball_mem_nhds c hr)).nontrivial
  obtain ⟨x, hx, y, hy, hxy⟩ := hnt
  let x' : ball c r := ⟨x, hx⟩
  let y' : ball c r := ⟨y, hy⟩
  have hne : g x' ≠ g y' := fun h => hxy (congrArg Subtype.val (hgi h))
  let m := (g x' + g y') / 2
  have hm : m ∈ Set.uIcc (g x') (g y') := by
    rcases le_total (g x') (g y') with h | h
    · rw [uIcc_of_le h]
      constructor <;> dsimp [m] <;> linarith
    · rw [uIcc_of_ge h]
      constructor <;> dsimp [m] <;> linarith
  let : PreconnectedSpace (ball c r) :=
    Subtype.preconnectedSpace (convex_ball c r).isPreconnected
  obtain ⟨p, hp⟩ := (isPreconnected_range hg).ordConnected.uIcc_subset
    (mem_range_self x') (mem_range_self y') hm
  have hxp : x ≠ (p : Rd d) := by
    intro h
    have he : x' = p := Subtype.ext h
    have := hp
    rw [← he] at this
    dsimp [m] at this
    exact hne (by linarith)
  have hyp : y ≠ (p : Rd d) := by
    intro h
    have he : y' = p := Subtype.ext h
    have := hp
    rw [← he] at this
    dsimp [m] at this
    exact hne (by linarith)
  obtain ⟨γ, hγ⟩ := joinedIn_ball_diff_singleton hd c p r
    ⟨hx, hxp⟩ ⟨hy, hyp⟩
  let f : unitInterval → ℝ := fun t => g ⟨γ t, (hγ t).1⟩
  have hf : Continuous f := hg.comp (γ.continuous.subtype_mk fun t => (hγ t).1)
  have hf0 : f 0 = g x' := congrArg g (Subtype.ext γ.source)
  have hf1 : f 1 = g y' := congrArg g (Subtype.ext γ.target)
  have hm' : m ∈ Set.uIcc (f 0) (f 1) := by rwa [hf0, hf1]
  obtain ⟨t, ht⟩ := (isPreconnected_range hf).ordConnected.uIcc_subset
    (mem_range_self 0) (mem_range_self 1) hm'
  have he : (⟨γ t, (hγ t).1⟩ : ball c r) = p := hgi (ht.trans hp.symm)
  exact (hγ t).2 (congrArg Subtype.val he)

end PositiveQMetric.Appendix
