import ChargeContinuity.C3Dec

/-!
# `StC3`, part 5: the surgery, for the sets `{f < p}`, `{p ≤ f ≤ q}`, `{q ≤ f}` of a continuous function `f`

`core`: the part of the graph in `{f < p}` is removed. The number `N` of the paths which are added is known before the buffer, the constant `Q` and the slack `δ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory PositiveQMetric StrongConfluence
open StrongConfluence.Tkt (Reg)
open NonposCharge.Proofs (isCurve_continuousOn)
open ChargeContinuity.Skel (IsPath wlen)
open ChargeContinuity.Skel.Sec3 (pathMeas Gr IsGr)
open scoped ENNReal

namespace ChargeContinuity.C3
variable {d : ℕ} {D : ExtMetric (Space d)} {w : Space d → ℝ} {V : Set (Space d)} {G : Gr d} {p q : ℝ}

/-- an arm of the band `{p ≤ f ≤ q}`, in either direction -/
structure FArm (D : ExtMetric (Space d)) (f : Space d → ℝ) (p q : ℝ) (P : ℝ → Space d) (u v : ℝ) : Prop extends IsPath D P u v where
  mapsTo : ∀ r ∈ Icc u v, p ≤ f (P r) ∧ f (P r) ≤ q
  ends : (f (P u) = p ∧ f (P v) = q) ∨ (f (P u) = q ∧ f (P v) = p)

/-- **the joining hypothesis with slack `δ`**: any two arms of the band which are in the set `S` are joined, at points on them, by a path in `B` of weighted length at most `Q(ℓ+ℓ') + δ` -/
def Joins (D : ExtMetric (Space d)) (w : Space d → ℝ) (f : Space d → ℝ) (p q : ℝ) (S B : Set (Space d)) (Q δ : ℝ≥0∞) : Prop :=
  ∀ (P : ℝ → Space d) (u v : ℝ) (P' : ℝ → Space d) (u' v' : ℝ), FArm D f p q P u v → FArm D f p q P' u' v' → MapsTo P (Icc u v) S → MapsTo P' (Icc u' v') S →
    ∃ s ∈ Icc u v, ∃ s' ∈ Icc u' v', ∃ (E : ℝ → Space d) (e e' : ℝ), IsPath D E e e' ∧ MapsTo E (Icc e e') B ∧ E e = P s ∧ E e' = P' s' ∧
      wlen D w E e e' ≤ Q * (wlen D w P u v + wlen D w P' u' v') + δ

section Class
variable {ι : Type} {R : ι → ℝ → Space d} {a b : ι → ℝ}

/-- the union of the pieces of one component -/
def cls (R : ι → ℝ → Space d) (a b : ι → ℝ) (c : (meetG R a b).ConnectedComponent) : Set (Space d) := {z | ∃ k, (meetG R a b).connectedComponentMk k = c ∧ z ∈ R k '' Icc (a k) (b k)}

theorem isPreconnected_cls (hD : Reg D) (hR : ∀ i, IsPath D (R i) (a i) (b i)) (c : (meetG R a b).ConnectedComponent) : IsPreconnected (cls R a b c) := by
  have h1 : cls R a b c = ⋃ k ∈ {k | (meetG R a b).connectedComponentMk k = c}, R k '' Icc (a k) (b k) := by
    ext z; simp only [cls, mem_ofPred_eq, mem_iUnion, exists_prop]
  rw [h1]
  refine IsPreconnected.biUnion_of_reflTransGen (fun k _ => isPreconnected_Icc.image _ (isCurve_continuousOn hD (hR k).curve)) fun i hi j hj => ?_
  obtain ⟨W⟩ : (meetG R a b).Reachable i j := SimpleGraph.ConnectedComponent.exact ((show _ = c from hi).trans (show _ = c from hj).symm)
  clear hj
  induction W with
  | nil => exact Relation.ReflTransGen.refl
  | cons h W ih => exact Relation.ReflTransGen.head ⟨h.2, hi⟩ (ih ((SimpleGraph.ConnectedComponent.sound h.reachable.symm).trans hi))

end Class

theorem core (hD : Reg D) (w : Space d → ℝ) (hG : IsGr D V G) {f : Space d → ℝ} (hf : Continuous f) (hpq : p < q) (h0 : ∃ x ∈ G.im, f x < p) (h1 : ∃ x ∈ G.im, q ≤ f x) :
    ∃ N : ℕ, ∀ (B : Set (Space d)) (Q δ : ℝ≥0∞), Joins D w f p q G.im B Q δ → ∃ G' : Gr d, IsGr D (G.im ∪ B) G' ∧ G.im ∩ {z | q ≤ f z} ⊆ G'.im ∧ G'.im ⊆ (G.im ∩ {z | p ≤ f z}) ∪ B ∧
      G'.mass D w univ + G.mass D w {z | f z < p} ≤ G.mass D w univ + 2 * Q * G.mass D w {z | p ≤ f z ∧ f z ≤ q} + N * δ := by
  classical
  obtain ⟨ι, _, R, a, b, hR, hRG, hcov, hlink, hsum⟩ := exists_dec hD w hG hf hpq h0
  set H := meetG R a b with hH
  have : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let T : Finset H.ConnectedComponent := Finset.univ.filter fun c => ∃ i, H.connectedComponentMk i = c ∧ ∃ z ∈ R i '' Icc (a i) (b i), q ≤ f z
  have mBand : MeasurableSet {z | p ≤ f z ∧ f z ≤ q} := (measurableSet_le measurable_const hf.measurable).inter (measurableSet_le hf.measurable measurable_const)
  have mGe : MeasurableSet {z | p ≤ f z} := measurableSet_le measurable_const hf.measurable
  -- an arm in every component of `T`
  have harm : ∀ c ∈ T, ∃ (P : ℝ → Space d) (u v : ℝ), FArm D f p q P u v ∧ (∀ r ∈ Icc u v, P r ∈ cls R a b c) ∧
      wlen D w P u v ≤ ∑ k ∈ Finset.univ.filter fun k => H.connectedComponentMk k = c, pathMeas D w (R k) (a k) (b k) {z | p ≤ f z ∧ f z ≤ q} := fun c hc => by
    obtain ⟨i, rfl, z, hz, hzq⟩ := (Finset.mem_filter.1 hc).2
    obtain ⟨j, hij, y, hy, hyp⟩ := hlink i ⟨z, hz, hzq⟩
    obtain ⟨S, e, e', hS, hSz, hSy, hSim, hSm⟩ := exists_chain_path hD w hR hij hz hy
    obtain ⟨s, t, hs, hst, ht, h2, h3, h4, -⟩ := A7.exists_arm' hf (isCurve_continuousOn hD hS.curve) hS.curve.1 hpq (by rw [hSz]; exact hzq) (by rw [hSy]; exact hyp.le)
    have hsub := A7.isPath_sub hS hs hst.le ht
    have hmap : ∀ r ∈ Icc s t, p ≤ f (S r) ∧ f (S r) ≤ q := fun r hr => by
      rcases hr.1.eq_or_lt with rfl | hr1
      · exact ⟨hpq.le.trans h2.ge, h2.le⟩
      rcases hr.2.eq_or_lt with rfl | hr2
      · exact ⟨h3.ge, h3.le.trans hpq.le⟩
      · exact ⟨(h4 r ⟨hr1, hr2⟩).1.le, (h4 r ⟨hr1, hr2⟩).2.le⟩
    refine ⟨S, s, t, ⟨hsub, hmap, Or.inr ⟨h2, h3⟩⟩, fun r hr => ?_, ?_⟩
    · obtain ⟨k, hk, hzk⟩ := hSim _ (mem_image_of_mem S ⟨hs.trans hr.1, hr.2.trans ht⟩)
      exact ⟨k, SimpleGraph.ConnectedComponent.sound hk.symm, hzk⟩
    · rw [← pathMeas_univ hD hsub, pathMeas_of_mapsTo hD hsub mBand hmap]
      refine (pathMeas_sub_le hD hS hs hst.le ht mBand).trans ((hSm _ mBand).trans (le_of_eq (Finset.sum_congr (Finset.filter_congr fun k _ => ?_) fun _ _ => rfl)))
      exact ⟨fun h => SimpleGraph.ConnectedComponent.sound h.symm, fun h => (SimpleGraph.ConnectedComponent.exact h).symm⟩
  choose! A u v hA hAc hAl using harm
  have hclsG : ∀ c, cls R a b c ⊆ G.im := fun c z ⟨k, _, hz⟩ => (hRG k hz).1
  have hTne : T.Nonempty := by
    obtain ⟨x, hx, hxq⟩ := h1
    obtain ⟨i, hi⟩ := hcov x hx hxq
    exact ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, i, rfl, x, hi, hxq⟩⟩
  -- the shortest arm
  obtain ⟨c₀, hc₀, hmin⟩ := T.exists_min_image (fun c => wlen D w (A c) (u c) (v c)) hTne
  refine ⟨T.card, fun B Q δ hJ => ?_⟩
  have hjoin := fun c (hc : c ∈ T) => hJ (A c) (u c) (v c) (A c₀) (u c₀) (v c₀) (hA c hc) (hA c₀ hc₀) (fun r hr => hclsG c (hAc c hc r hr)) fun r hr => hclsG c₀ (hAc c₀ hc₀ r hr)
  choose! s hs s' hs' E e e' hE hEB hE1 hE2 hEl using hjoin
  -- the new graph
  let κ : Type := {k : ι // H.connectedComponentMk k ∈ T} ⊕ {c // c ∈ T}
  let R' : κ → ℝ → Space d := Sum.elim (fun k => R k.1) fun c => E c.1
  let a' : κ → ℝ := Sum.elim (fun k => a k.1) fun c => e c.1
  let b' : κ → ℝ := Sum.elim (fun k => b k.1) fun c => e' c.1
  have hR' : ∀ k, IsPath D (R' k) (a' k) (b' k) := by
    rintro (k | c)
    · exact hR k.1
    · exact hE c.1 c.2
  have hsubL : ∀ k, H.connectedComponentMk k ∈ T → R k '' Icc (a k) (b k) ⊆ ⋃ k, R' k '' Icc (a' k) (b' k) := fun k hk => subset_iUnion (fun k => R' k '' Icc (a' k) (b' k)) (Sum.inl ⟨k, hk⟩)
  have hsubR : ∀ c ∈ T, E c '' Icc (e c) (e' c) ⊆ ⋃ k, R' k '' Icc (a' k) (b' k) := fun c hc => subset_iUnion (fun k => R' k '' Icc (a' k) (b' k)) (Sum.inr ⟨c, hc⟩)
  have hsubC : ∀ c ∈ T, cls R a b c ⊆ ⋃ k, R' k '' Icc (a' k) (b' k) := fun c hc z ⟨k, hk, hz⟩ => hsubL k (hk ▸ hc) hz
  have hlow : (⋃ k, R' k '' Icc (a' k) (b' k)) ⊆ (G.im ∩ {z | p ≤ f z}) ∪ B := by
    refine iUnion_subset ?_
    rintro (k | c)
    · exact (hRG k.1).trans subset_union_left
    · exact (image_subset_iff.2 (hEB c.1 c.2)).trans subset_union_right
  have hconn : IsConnected (⋃ k, R' k '' Icc (a' k) (b' k)) := by
    have hle : ∀ c ∈ T, u c ≤ v c := fun c hc => (hA c hc).curve.1
    have hx₀ := hAc c₀ hc₀ (u c₀) (left_mem_Icc.2 (hle c₀ hc₀))
    -- the hub, a joining path, and a component
    have hbig : ∀ c ∈ T, IsPreconnected (cls R a b c₀ ∪ E c '' Icc (e c) (e' c) ∪ cls R a b c) := fun c hc => by
      have hEle := (hE c hc).curve.1
      refine IsPreconnected.union' ⟨_, Or.inr (mem_image_of_mem _ (left_mem_Icc.2 hEle)), ?_⟩ (IsPreconnected.union' ⟨_, ?_, mem_image_of_mem _ (right_mem_Icc.2 hEle)⟩
        (isPreconnected_cls hD hR c₀) (isPreconnected_Icc.image _ (isCurve_continuousOn hD (hE c hc).curve))) (isPreconnected_cls hD hR c)
      · rw [hE1 c hc]; exact hAc c hc _ (hs c hc)
      · rw [hE2 c hc]; exact hAc c₀ hc₀ _ (hs' c hc)
    have hbig' : ∀ c ∈ T, cls R a b c₀ ∪ E c '' Icc (e c) (e' c) ∪ cls R a b c ⊆ ⋃ k, R' k '' Icc (a' k) (b' k) := fun c hc =>
      union_subset (union_subset (hsubC c₀ hc₀) (hsubR c hc)) (hsubC c hc)
    refine ⟨⟨_, hsubC c₀ hc₀ hx₀⟩, isPreconnected_of_forall (A c₀ (u c₀)) fun y hy => ?_⟩
    obtain ⟨k | c, hy⟩ := mem_iUnion.1 hy
    · exact ⟨_, hbig' _ k.2, Or.inl (Or.inl hx₀), Or.inr ⟨k.1, rfl, hy⟩, hbig _ k.2⟩
    · exact ⟨_, hbig' _ c.2, Or.inl (Or.inl hx₀), Or.inl (Or.inr hy), hbig _ c.2⟩
  obtain ⟨G', hG', him, hmass⟩ := exists_gr (V := G.im ∪ B) hD hR' (fun k => (subset_iUnion (fun k => R' k '' Icc (a' k) (b' k)) k).trans (hlow.trans (union_subset_union_left _ inter_subset_left))) hconn
  refine ⟨G', hG', fun z hz => ?_, him ▸ hlow, ?_⟩
  · obtain ⟨i, hi⟩ := hcov z hz.1 hz.2
    rw [him]; exact hsubL i (Finset.mem_filter.2 ⟨Finset.mem_univ _, i, rfl, z, hi, hz.2⟩) hi
  -- the masses
  set band := {z | p ≤ f z ∧ f z ≤ q} with hband
  have e1 : ∑ k : {k : ι // H.connectedComponentMk k ∈ T}, pathMeas D w (R k.1) (a k.1) (b k.1) univ ≤ G.mass D w {z | p ≤ f z} := by
    refine le_trans ?_ (hsum _ mGe)
    calc ∑ k : {k : ι // H.connectedComponentMk k ∈ T}, pathMeas D w (R k.1) (a k.1) (b k.1) univ
        = ∑ k : {k : ι // H.connectedComponentMk k ∈ T}, pathMeas D w (R k.1) (a k.1) (b k.1) {z | p ≤ f z} :=
          Finset.sum_congr rfl fun k _ => pathMeas_of_mapsTo hD (hR k.1) mGe fun r hr => (hRG k.1 (mem_image_of_mem _ hr)).2
      _ = ∑ k ∈ Finset.univ.filter fun k => H.connectedComponentMk k ∈ T, pathMeas D w (R k) (a k) (b k) {z | p ≤ f z} :=
          (Finset.sum_subtype _ (fun k => by simp) fun k => pathMeas D w (R k) (a k) (b k) {z | p ≤ f z}).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have e2 : ∑ c ∈ T, wlen D w (A c) (u c) (v c) ≤ G.mass D w band :=
    calc ∑ c ∈ T, wlen D w (A c) (u c) (v c)
        ≤ ∑ c ∈ T, ∑ k ∈ Finset.univ.filter fun k => H.connectedComponentMk k = c, pathMeas D w (R k) (a k) (b k) band := Finset.sum_le_sum hAl
      _ ≤ ∑ c, ∑ k ∈ Finset.univ.filter fun k => H.connectedComponentMk k = c, pathMeas D w (R k) (a k) (b k) band := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = ∑ k, pathMeas D w (R k) (a k) (b k) band := Finset.sum_fiberwise _ _ _
      _ ≤ _ := hsum _ mBand
  have e3 : ∑ c : {c // c ∈ T}, pathMeas D w (E c.1) (e c.1) (e' c.1) univ ≤ 2 * Q * G.mass D w band + T.card * δ := by
    rw [Finset.sum_coe_sort T fun c => pathMeas D w (E c) (e c) (e' c) univ]
    calc ∑ c ∈ T, pathMeas D w (E c) (e c) (e' c) univ ≤ ∑ c ∈ T, (2 * Q * wlen D w (A c) (u c) (v c) + δ) := Finset.sum_le_sum fun c hc => by
          rw [pathMeas_univ hD (hE c hc)]
          refine (hEl c hc).trans (add_le_add ?_ le_rfl)
          rw [mul_comm 2 Q, mul_assoc, two_mul]
          exact mul_le_mul' le_rfl (add_le_add le_rfl (hmin c hc))
      _ = 2 * Q * ∑ c ∈ T, wlen D w (A c) (u c) (v c) + T.card * δ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := add_le_add (mul_le_mul' le_rfl e2) le_rfl
  have e4 : G.mass D w {z | p ≤ f z} + G.mass D w {z | f z < p} = G.mass D w univ := by
    have h : {z | f z < p} = {z | p ≤ f z}ᶜ := by ext z; exact (not_le (a := p) (b := f z)).symm
    rw [h]; exact measure_add_measure_compl mGe
  rw [hmass, Fintype.sum_sum_type]
  calc _ ≤ G.mass D w {z | p ≤ f z} + (2 * Q * G.mass D w band + T.card * δ) + G.mass D w {z | f z < p} := add_le_add (add_le_add e1 e3) le_rfl
    _ = _ := by rw [← e4]; ring

end ChargeContinuity.C3
