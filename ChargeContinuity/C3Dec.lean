import ChargeContinuity.C3Cut
import ChargeContinuity.C3Chain

/-!
# `StC3`, part 4: the pieces of a graph in `{p ≤ f}`

`exists_dec`: finitely many pieces of the graph in `{p ≤ f}`, disjoint in time, which contain all points with `q ≤ f`; every piece with such a point is linked, through pieces which meet, to a point of the level `f = p`.
The pieces are those of `exists_pieces` for marked times: one common point for every pair of paths which meet.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory PositiveQMetric StrongConfluence
open StrongConfluence.Tkt (Reg)
open NonposCharge.Proofs (isCurve_continuousOn)
open ChargeContinuity.Skel (IsPath)
open ChargeContinuity.Skel.Sec3 (pathMeas Gr IsGr)
open scoped ENNReal

namespace ChargeContinuity.C3
variable {d : ℕ} {D : ExtMetric (Space d)} {w : Space d → ℝ} {V : Set (Space d)} {G : Gr d} {p q : ℝ}

theorem mass_apply (G : Gr d) (A : Set (Space d)) : G.mass D w A = ∑ i, pathMeas D w (G.P i) (G.u i) (G.v i) A := by
  rw [Gr.mass, Measure.coe_finsetSum, Finset.sum_apply]

/-- a set of paths of the graph which is closed under meeting is everything -/
theorem forall_of_closed (hG : IsGr D V G) (J : Set (Fin G.n)) (hne : J.Nonempty)
    (hJ : ∀ i ∈ J, ∀ j, (G.P i '' Icc (G.u i) (G.v i) ∩ G.P j '' Icc (G.u j) (G.v j)).Nonempty → j ∈ J) (j : Fin G.n) : j ∈ J := by
  by_contra hj
  have hcl : ∀ i, IsClosed (G.P i '' Icc (G.u i) (G.v i)) := fun i => (isCompact_Icc.image_of_continuousOn (hG.cont i)).isClosed
  have hn : ∀ i, (G.P i '' Icc (G.u i) (G.v i)).Nonempty := fun i => (nonempty_Icc.2 (hG.path i).curve.1).image _
  have h := isPreconnected_closed_iff.1 hG.conn.isPreconnected (⋃ i ∈ J, G.P i '' Icc (G.u i) (G.v i)) (⋃ i ∈ Jᶜ, G.P i '' Icc (G.u i) (G.v i))
    ((toFinite _).isClosed_biUnion fun i _ => hcl i) ((toFinite _).isClosed_biUnion fun i _ => hcl i) (fun z hz => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hz
      by_cases h : i ∈ J
      · exact Or.inl (mem_iUnion₂.2 ⟨i, h, hi⟩)
      · exact Or.inr (mem_iUnion₂.2 ⟨i, h, hi⟩))
  obtain ⟨i, hi⟩ := hne
  obtain ⟨x, hx⟩ := hn i
  obtain ⟨y, hy⟩ := hn j
  obtain ⟨z, -, hz, hz'⟩ := h ⟨x, mem_iUnion.2 ⟨i, hx⟩, mem_iUnion₂.2 ⟨i, hi, hx⟩⟩ ⟨y, mem_iUnion.2 ⟨j, hy⟩, mem_iUnion₂.2 ⟨j, hj, hy⟩⟩
  obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.1 hz
  obtain ⟨l, hl, hzl⟩ := mem_iUnion₂.1 hz'
  exact hl (hJ k hk l ⟨z, hzk, hzl⟩)

theorem exists_dec (hD : Reg D) (w : Space d → ℝ) (hG : IsGr D V G) {f : Space d → ℝ} (hf : Continuous f) (hpq : p < q) (h0 : ∃ x ∈ G.im, f x < p) :
    ∃ (ι : Type) (_ : Fintype ι) (R : ι → ℝ → Space d) (a b : ι → ℝ), (∀ i, IsPath D (R i) (a i) (b i)) ∧ (∀ i, R i '' Icc (a i) (b i) ⊆ G.im ∩ {z | p ≤ f z}) ∧
      (∀ z ∈ G.im, q ≤ f z → ∃ i, z ∈ R i '' Icc (a i) (b i)) ∧
      (∀ i, (∃ z ∈ R i '' Icc (a i) (b i), q ≤ f z) → ∃ j, (meetG R a b).Reachable i j ∧ ∃ z ∈ R j '' Icc (a j) (b j), f z = p) ∧
      ∀ A, MeasurableSet A → ∑ i, pathMeas D w (R i) (a i) (b i) A ≤ G.mass D w A := by
  classical
  -- marks
  have hm := fun (i j : Fin G.n) (h : (G.P i '' Icc (G.u i) (G.v i) ∩ G.P j '' Icc (G.u j) (G.v j)).Nonempty) =>
    show ∃ s s' : ℝ, s ∈ Icc (G.u i) (G.v i) ∧ s' ∈ Icc (G.u j) (G.v j) ∧ G.P i s = G.P j s' by
      obtain ⟨z, ⟨s, hs, h1⟩, s', hs', h2⟩ := h
      exact ⟨s, s', hs, hs', h1.trans h2.symm⟩
  choose! m m' hm using hm
  let F : Fin G.n → Finset ℝ := fun i => (Finset.univ.image (m i) ∪ Finset.univ.image fun j => m' j i).filter fun s => s ∈ Icc (G.u i) (G.v i) ∧ p ≤ f (G.P i s)
  choose I hI1 hI2 hI3 hI4 hI5 hI6 using fun i => exists_pieces hD (hG.path i) hf hpq (F i) fun s hs => (Finset.mem_filter.1 hs).2
  let ι := Σ i : Fin G.n, {e : ℝ × ℝ // e ∈ I i}
  let R : ι → ℝ → Space d := fun k => G.P k.1
  let a : ι → ℝ := fun k => k.2.1.1
  let b : ι → ℝ := fun k => k.2.1.2
  have hsub : ∀ k : ι, Icc (a k) (b k) ⊆ Icc (G.u k.1) (G.v k.1) := fun k => Icc_subset_Icc (hI1 k.1 _ k.2.2).1 (hI1 k.1 _ k.2.2).2.2
  have hab : ∀ k : ι, a k ≤ b k := fun k => (hI1 k.1 _ k.2.2).2.1
  refine ⟨ι, inferInstance, R, a, b, fun k => ?_, fun k => ?_, fun z hz hq => ?_, fun k₀ hk₀ => ?_, fun A hA => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hI1 k.1 _ k.2.2
    exact A7.isPath_sub (hG.path k.1) h1 h2 h3
  · rintro _ ⟨r, hr, rfl⟩
    exact ⟨mem_iUnion.2 ⟨k.1, mem_image_of_mem _ (hsub k hr)⟩, hI2 k.1 _ k.2.2 r hr⟩
  · obtain ⟨i, r, hr, rfl⟩ := mem_iUnion.1 hz
    obtain ⟨e, he, hre⟩ := hI6 i r hr hq
    exact ⟨⟨i, e, he⟩, r, hre, rfl⟩
  · by_contra hcon
    -- all pieces linked to `k₀` are whole paths
    have hwhole : ∀ k : ι, (meetG R a b).Reachable k₀ k → a k = G.u k.1 ∧ b k = G.v k.1 := fun k hk => by
      obtain ⟨h1, h2⟩ := hI3 k.1 _ k.2.2
      refine ⟨h1.resolve_right fun h => hcon ⟨k, hk, _, mem_image_of_mem _ (left_mem_Icc.2 (hab k)), h⟩, h2.resolve_right fun h => hcon ⟨k, hk, _, mem_image_of_mem _ (right_mem_Icc.2 (hab k)), h⟩⟩
    let J : Set (Fin G.n) := {i | ∃ k : ι, k.1 = i ∧ (meetG R a b).Reachable k₀ k}
    have hJ := forall_of_closed hG J ⟨k₀.1, k₀, rfl, SimpleGraph.Reachable.refl _⟩ (by
      rintro _ ⟨k, rfl, hk⟩ j hj
      obtain ⟨h1, h2, h3⟩ := hm k.1 j hj
      obtain ⟨h4, h5⟩ := hwhole k hk
      have h6 : m k.1 j ∈ Icc (a k) (b k) := by rw [h4, h5]; exact h1
      have h7 : p ≤ f (G.P j (m' k.1 j)) := by rw [← h3]; exact hI2 k.1 _ k.2.2 _ h6
      obtain ⟨e, he, hre⟩ := hI5 j (m' k.1 j) (Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_image.2 ⟨k.1, Finset.mem_univ _, rfl⟩), h2, h7⟩)
      exact ⟨⟨j, e, he⟩, rfl, hk.trans (reachable_of_meet ⟨_, mem_image_of_mem _ h6, by rw [show R k (m k.1 j) = G.P j (m' k.1 j) from h3]; exact mem_image_of_mem (G.P j) hre⟩)⟩)
    obtain ⟨x, hx, hxp⟩ := h0
    obtain ⟨i, r, hr, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨k, rfl, hk⟩ := hJ i
    obtain ⟨h4, h5⟩ := hwhole k hk
    exact absurd (hI2 k.1 _ k.2.2 r (show r ∈ Icc (a k) (b k) by rw [h4, h5]; exact hr)) (not_le.2 hxp)
  · rw [mass_apply, Fintype.sum_sigma]
    refine Finset.sum_le_sum fun i _ => ?_
    refine le_trans (le_of_eq ?_) (sum_pathMeas_le hD (hG.path i) (I i) (hI1 i) (hI4 i) hA)
    exact Finset.sum_coe_sort (I i) fun e : ℝ × ℝ => pathMeas D w (G.P i) e.1 e.2 A

/-- a finite family of paths as a graph -/
theorem exists_gr {κ : Type} [Fintype κ] {R : κ → ℝ → Space d} {a b : κ → ℝ} (hD : Reg D) (hR : ∀ k, IsPath D (R k) (a k) (b k)) (hV : ∀ k, R k '' Icc (a k) (b k) ⊆ V)
    (hc : IsConnected (⋃ k, R k '' Icc (a k) (b k))) : ∃ G' : Gr d, IsGr D V G' ∧ G'.im = (⋃ k, R k '' Icc (a k) (b k)) ∧ ∀ w A, G'.mass D w A = ∑ k, pathMeas D w (R k) (a k) (b k) A := by
  let e := (Fintype.equivFin κ).symm
  let G' : Gr d := ⟨Fintype.card κ, fun i => R (e i), fun i => a (e i), fun i => b (e i)⟩
  have him : G'.im = ⋃ k, R k '' Icc (a k) (b k) := e.surjective.iUnion_comp fun k => R k '' Icc (a k) (b k)
  refine ⟨G', ⟨fun i => hR (e i), fun i => isCurve_continuousOn hD (hR (e i)).curve, ?_, him ▸ hc⟩, him, fun w A => ?_⟩
  · rw [him]; exact iUnion_subset hV
  · rw [mass_apply]; exact e.sum_comp fun k => pathMeas D w (R k) (a k) (b k) A

end ChargeContinuity.C3
