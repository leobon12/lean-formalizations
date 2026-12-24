import ThickPoints.DdClock

/-!
# A path between distinct points contains an arc (step D3)

`Good f F`: `F ⊆ [0,1]` is closed, contains `0` and `1`, and `f` takes the same value at the two ends of
every gap of `F`. A minimal good set `F` exists by Zorn's lemma; for `s < t` in `F` with `f s = f t` the
interval `(s,t)` is a gap of `F`. With `π t` the last point of `F` before `t`, the path `f ∘ π` is continuous
and its fibres are intervals, so `DdClock.lean` applies.
-/

open Set Topology
open scoped unitInterval

namespace ThickPoints.Dd

variable {X : Type*} [MetricSpace X]

/-- closed sets with both ends of `[0,1]`, with equal values of `f` at the two ends of each gap -/
structure Good (f : C(I, X)) (F : Set I) : Prop where
  closed : IsClosed F
  zero : 0 ∈ F
  one : 1 ∈ F
  gap : ∀ s ∈ F, ∀ t ∈ F, s < t → (∀ u ∈ F, u ∉ Ioo s t) → f s = f t

theorem good_univ (f : C(I, X)) : Good f univ :=
  ⟨isClosed_univ, mem_univ _, mem_univ _, fun _ _ _ _ hst H =>
    let ⟨u, hu⟩ := exists_between hst; absurd hu (H u (mem_univ u))⟩

theorem last (F : Set I) (hF : IsClosed F) (h0 : 0 ∈ F) (t : I) : ∃ s, IsGreatest (F ∩ Iic t) s :=
  (hF.inter isClosed_Iic).isCompact.exists_isGreatest ⟨0, h0, unitInterval.nonneg'⟩

theorem first (F : Set I) (hF : IsClosed F) (h1 : 1 ∈ F) (t : I) : ∃ s, IsLeast (F ∩ Ici t) s :=
  (hF.inter isClosed_Ici).isCompact.exists_isLeast ⟨1, h1, unitInterval.le_one'⟩

theorem good_sInter {f : C(I, X)} {c : Set (Set I)} (hc : ∀ F ∈ c, Good f F) (hch : IsChain (· ⊆ ·) c)
    (hne : c.Nonempty) : Good f (⋂₀ c) := by
  refine ⟨isClosed_sInter fun F hF => (hc F hF).closed, fun F hF => (hc F hF).zero,
    fun F hF => (hc F hF).one, fun s hs t ht hst H => ?_⟩
  by_contra hfn
  obtain ⟨m, hm1, hm2⟩ := exists_between hst
  have ho : {p : I × I | f p.1 ≠ f p.2} ∈ 𝓝 (s, t) :=
    (isOpen_ne_fun (by fun_prop) (by fun_prop)).mem_nhds hfn
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 ho
  obtain ⟨a, ha, haU⟩ := exists_Ico_subset_of_mem_nhds hU ⟨m, hm1⟩
  obtain ⟨b, hb, hbV⟩ := exists_Ioc_subset_of_mem_nhds hV ⟨m, hm2⟩
  obtain ⟨x, hx1, hx2⟩ := exists_between (lt_min ha hm1)
  obtain ⟨y, hy1, hy2⟩ := exists_between (max_lt hb hm2)
  have hxm : x < m := hx2.trans_le (min_le_right _ _)
  have hmy : m < y := (le_max_right _ _).trans_lt hy1
  have : Nonempty c := hne.to_subtype
  obtain ⟨⟨F, hF⟩, hFe⟩ := (isCompact_Icc (a := x) (b := y)).elim_directed_family_closed
    (fun F : c => F.1) (fun F => (hc F.1 F.2).closed) (by
      rw [← sInter_eq_iInter, disjoint_left]
      exact fun u hu hu' => H u hu' ⟨hx1.trans_le hu.1, hu.2.trans_lt hy2⟩)
    (fun A B => by
      rcases hch.total A.2 B.2 with h | h
      · exact ⟨A, subset_rfl, h⟩
      · exact ⟨B, h, subset_rfl⟩)
  have hG := hc F hF
  obtain ⟨s', hs', hs''⟩ := last F hG.closed hG.zero x
  obtain ⟨t', ht', ht''⟩ := first F hG.closed hG.one y
  have h1 : s ≤ s' := hs'' ⟨hs F hF, hx1.le⟩
  have h2 : t' ≤ t := ht'' ⟨ht F hF, hy2.le⟩
  have h3 : f s' = f t' := by
    refine hG.gap s' hs'.1 t' ht'.1 (hs'.2.trans_lt (hxm.trans (hmy.trans_le ht'.2))) fun u hu hu' => ?_
    rcases le_total u x with h | h
    · exact (hs'' ⟨hu, h⟩).not_gt hu'.1
    rcases le_total y u with h' | h'
    · exact (ht'' ⟨hu, h'⟩).not_gt hu'.2
    · exact disjoint_left.1 hFe ⟨h, h'⟩ hu
  exact hUV (mk_mem_prod (haU ⟨h1, (hs'.2.trans_lt hx2).trans_le (min_le_left _ _)⟩)
    (hbV ⟨((le_max_left _ _).trans_lt hy1).trans_le ht'.2, h2⟩)) h3

theorem exists_minimal_good (f : C(I, X)) : ∃ F, Minimal (Good f) F := by
  obtain ⟨F, -, hF⟩ := zorn_superset_nonempty {F | Good f F}
    (fun c hc hch hne => ⟨⋂₀ c, good_sInter hc hch hne, fun _ h => sInter_subset_of_mem h⟩)
    univ (good_univ f)
  exact ⟨F, hF⟩

/-- in a minimal good set, two points with the same value of `f` are the ends of a gap -/
theorem gap_of_minimal {f : C(I, X)} {F : Set I} (hF : Minimal (Good f) F) {s t : I} (hs : s ∈ F)
    (ht : t ∈ F) (e : f s = f t) : ∀ u ∈ F, u ∉ Ioo s t := by
  intro w hw hwst
  have hG := hF.prop
  have h' : Good f (F \ Ioo s t) := by
    refine ⟨hG.closed.sdiff isOpen_Ioo, ⟨hG.zero, fun h => h.1.not_ge unitInterval.nonneg'⟩,
      ⟨hG.one, fun h => h.2.not_ge unitInterval.le_one'⟩, fun u hu v hv huv H => ?_⟩
    by_cases hx : ∃ x ∈ F, x ∈ Ioo u v
    · obtain ⟨x, hxF, hx⟩ := hx
      have hxst : x ∈ Ioo s t := by
        by_contra h
        exact H x ⟨hxF, h⟩ hx
      have hus : u ≤ s := not_lt.1 fun h => hu.2 ⟨h, hx.1.trans hxst.2⟩
      have hsu : s ≤ u := not_lt.1 fun h =>
        H s ⟨hs, fun h => h.1.false⟩ ⟨h, hxst.1.trans hx.2⟩
      have htv : t ≤ v := not_lt.1 fun h => hv.2 ⟨hxst.1.trans hx.2, h⟩
      have hvt : v ≤ t := not_lt.1 fun h =>
        H t ⟨ht, fun h => h.2.false⟩ ⟨hx.1.trans hxst.2, h⟩
      rw [le_antisymm hus hsu, le_antisymm hvt htv, e]
    · push Not at hx
      exact hG.gap u hu.1 v hv.1 huv hx
  exact (hF.le_of_le h' sdiff_subset hw).2 hwst

/-- **D3, strong form.** A path with two different ends contains an arc between its ends, which visits its
points in the order of the path: `g = f ∘ τ` with `τ` strictly increasing (not continuous in general). -/
theorem exists_arc (f : C(I, X)) (hne : f 0 ≠ f 1) :
    ∃ (g : C(I, X)) (τ : I → I), Function.Injective g ∧ g 0 = f 0 ∧ g 1 = f 1 ∧ StrictMono τ ∧
      τ 0 = 0 ∧ τ 1 = 1 ∧ ∀ x, g x = f (τ x) := by
  obtain ⟨F, hF⟩ := exists_minimal_good f
  have hG := hF.prop
  choose π hπ hπ' using last F hG.closed hG.zero
  have hmono : Monotone π := fun s t hst => hπ' t ⟨(hπ s).1, (hπ s).2.trans hst⟩
  have hfix : ∀ t ∈ F, π t = t := fun t ht => le_antisymm (hπ t).2 (hπ' t ⟨ht, le_refl t⟩)
  -- the values of `f ∘ π` at two points are equal, or values of `f` between these points
  have key : ∀ a b, a ≤ b → f (π a) = f (π b) ∨
      ∃ a' ∈ Icc a b, ∃ b' ∈ Icc a b, f (π a) = f a' ∧ f (π b) = f b' := by
    intro a b hab
    obtain ⟨p, hp, hp'⟩ := first F hG.closed hG.one a
    rcases le_or_gt p b with hpb | hpb
    · refine Or.inr ⟨p, ⟨hp.2, hpb⟩, π b, ⟨le_trans hp.2 (hπ' b ⟨hp.1, hpb⟩), (hπ b).2⟩, ?_, rfl⟩
      rcases (le_trans (hπ a).2 hp.2 : π a ≤ p).eq_or_lt with h | h
      · rw [h]
      · refine hG.gap _ (hπ a).1 _ hp.1 h fun u hu hu' => ?_
        rcases le_total u a with h1 | h1
        · exact (hπ' a ⟨hu, h1⟩).not_gt hu'.1
        · exact (hp' ⟨hu, h1⟩).not_gt hu'.2
    · refine Or.inl (congrArg f (le_antisymm (hmono hab) (hπ' a ⟨(hπ b).1, ?_⟩)))
      refine not_lt.1 fun h : a < π b => ?_
      exact ((hp' ⟨(hπ b).1, h.le⟩).trans (hπ b).2).not_gt hpb
  have hcont : Continuous fun t => f (π t) := by
    refine UniformContinuous.continuous (Metric.uniformContinuous_iff.2 fun ε hε => ?_)
    obtain ⟨δ, hδ, H⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous f.continuous) ε hε
    refine ⟨δ, hδ, ?_⟩
    have : ∀ a b : I, a ≤ b → dist a b < δ → dist (f (π a)) (f (π b)) < ε := by
      intro a b hab hd
      rcases key a b hab with h | ⟨a', ha', b', hb', h1, h2⟩
      · rwa [h, dist_self]
      · rw [h1, h2]
        exact H ((Real.dist_le_of_mem_Icc (x := a'.1) (y := b'.1) ha' hb').trans_lt
          (by rwa [dist_comm, Subtype.dist_eq, Real.dist_eq,
            abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 hab))] at hd))
    intro a b hd
    rcases le_total a b with h | h
    · exact this a b h hd
    · rw [dist_comm]
      exact this b a h (by rwa [dist_comm])
  have h0 : π 0 = 0 := hfix 0 hG.zero
  have h1 : π 1 = 1 := hfix 1 hG.one
  obtain ⟨g, Φ, hg, hΦm, hΦs, hΦ0, hΦ1, hgΦ⟩ := exists_arc_of_fibres ⟨fun t => f (π t), hcont⟩ (by
    intro s t hst e u hu
    change f (π u) = f (π s)
    change f (π s) = f (π t) at e
    have hn := gap_of_minimal hF (hπ s).1 (hπ t).1 e (π u) (hπ u).1
    rcases (hmono hu.1).eq_or_lt with h | h
    · rw [h]
    rcases (hmono hu.2).eq_or_lt with h' | h'
    · rw [h', e]
    · exact absurd ⟨h, h'⟩ hn) (by simpa [h0, h1] using hne)
  have hgΦ' : ∀ t, g (Φ t) = f (π t) := hgΦ
  have hg0 : g 0 = f 0 := by have := hgΦ' 0; rwa [hΦ0, h0] at this
  have hg1 : g 1 = f 1 := by have := hgΦ' 1; rwa [hΦ1, h1] at this
  -- a time for each point of the arc, with the times `0` and `1` for the ends
  obtain ⟨c, hc, hc0, hc1⟩ : ∃ c : I → I, (∀ x, Φ (c x) = x) ∧ c 0 = 0 ∧ c 1 = 1 := by
    choose c hc using hΦs
    refine ⟨fun x => if x = 0 then 0 else if x = 1 then 1 else c x, fun x => ?_, by simp, by simp⟩
    by_cases hx : x = 0
    · simp [hx, hΦ0]
    by_cases hx' : x = 1
    · simp [hx', hΦ1]
    · simp [hx, hx', hc]
  have hτ : ∀ x, g x = f (π (c x)) := fun x => by rw [← hgΦ', hc]
  refine ⟨g, fun x => π (c x), hg, hg0, hg1, fun x y hxy => ?_, by simp [hc0, h0], by simp [hc1, h1], hτ⟩
  refine lt_of_le_of_ne (hmono (not_lt.1 fun h => ?_)) fun h => hxy.ne (hg (by rw [hτ, hτ]; exact congrArg f h))
  have := hΦm h.le
  rw [hc, hc] at this
  exact this.not_gt hxy

/-- **D3**, the statement of `DdDefs.lean`. -/
theorem main_D3 : StD3 := by
  intro X _ f hne
  obtain ⟨g, τ, hg, h0, h1, -, -, -, h⟩ := exists_arc f hne
  exact ⟨g, hg, h0, h1, by rintro _ ⟨x, rfl⟩; exact ⟨τ x, (h x).symm⟩⟩

/-- **D3 on an interval `[a, b]`**: the arc lies in `f([a, b])` and visits its points in the order of `f`. -/
theorem exists_arc_Icc {f : ℝ → X} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hne : f a ≠ f b) :
    ∃ (g : C(I, X)) (τ : I → ℝ), Function.Injective g ∧ g 0 = f a ∧ g 1 = f b ∧ StrictMono τ ∧
      τ 0 = a ∧ τ 1 = b ∧ (∀ x, τ x ∈ Icc a b) ∧ (∀ x, g x = f (τ x)) ∧ range g ⊆ f '' Icc a b := by
  have hab' : a < b := lt_of_le_of_ne hab fun h => hne (by rw [h])
  have hm : ∀ t : I, a + (b - a) * (t : ℝ) ∈ Icc a b := fun t =>
    ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩
  let F : C(I, X) := ⟨fun t => f (a + (b - a) * (t : ℝ)), hf.comp_continuous (by fun_prop) hm⟩
  have hF : ∀ t : I, F t = f (a + (b - a) * (t : ℝ)) := fun _ => rfl
  have hF0 : F 0 = f a := by simp [hF]
  have hF1 : F 1 = f b := by simp [hF]
  obtain ⟨g, τ, hg, h0, h1, hτ, hτ0, hτ1, h⟩ := exists_arc F (by rwa [hF0, hF1])
  refine ⟨g, fun x => a + (b - a) * (τ x : ℝ), hg, h0.trans hF0, h1.trans hF1, fun x y hxy => ?_,
    by simp [hτ0], by simp [hτ1], fun x => hm _, h, ?_⟩
  · have : (τ x : ℝ) < τ y := hτ hxy
    have := mul_lt_mul_of_pos_left this (sub_pos.2 hab')
    simpa using this
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, hm (τ x), (h x).symm⟩

/-- **D3 for joined points**: two different points which are joined by a path in `S` are joined by an arc
in `S`. -/
theorem exists_arc_of_joinedIn {S : Set X} {x y : X} (h : JoinedIn S x y) (hne : x ≠ y) :
    ∃ g : C(I, X), Function.Injective g ∧ g 0 = x ∧ g 1 = y ∧ range g ⊆ S := by
  obtain ⟨γ, hγ⟩ := h
  obtain ⟨g, τ, hg, h0, h1, -, -, -, hτ⟩ := exists_arc γ.toContinuousMap (by simpa using hne)
  refine ⟨g, hg, by simpa using h0, by simpa using h1, ?_⟩
  rintro _ ⟨t, rfl⟩
  rw [hτ]
  exact hγ _

end ThickPoints.Dd
