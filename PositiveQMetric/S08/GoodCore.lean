import PositiveQMetric.S08.PolygonRealization
import PositiveQMetric.S08.FallbackLattice
import PositiveQMetric.S04.RandomCore

/-!
# SV-08.7: the single finite good-depth core

Proposition 8.2, proof, paper text lines 1711–1716 (PDF p. 32): "The eligible attachment vertices at
level `M` belong to the same good lattice component in a fixed buffer. Include a connected graph
spanning all eligible vertices; there are at most `C 2^{dM}` of them, and loop-erased local routing
uses at most `C 2^{dM}` edges after a fixed enlargement. Its total mass divided by `B_N` is at most
`e^{CM} e^{ξ sup_V H_M}`."

Deterministic construction on the §3 source event at a depth `m` (cutoff `n > m`): for any finite
set of eligible level-`m` sites in the infinite good component, whose physical points lie in a
path-connected open region `V`, route an anchor to every eligible site by S04's macroscopic good
route, take the *set* of used lattice edges (each edge once, so no factor equal to the number of
eligible sites or arms), and realize each used edge by a polygonal fine near-minimizer inside its own
edge box. The result is one exact §6 polygonal trace: connected, inside `U`, through every eligible
point, with mass at most `2d (2K+1)^d · 2·2^{-m} b_{n-m}(q) · e^{ξ sup_T H_m}` where
`K = ⌈R 2^m + 2(1+m)² + 2⌉`. The core is built before, and independently of, any arm.
-/

noncomputable section
open Set MeasureTheory HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- Consecutive pairs of a list. -/
def consecPairs {α : Type*} : List α → List (α × α)
  | a :: b :: t => (a, b) :: consecPairs (b :: t)
  | _ => []

theorem consecPairs_cons_cons {α : Type*} (a b : α) (t : List α) :
    consecPairs (a :: b :: t) = (a, b) :: consecPairs (b :: t) := rfl

theorem mem_consecPairs {α : Type*} : ∀ {γ : List α} {p : α × α}, p ∈ consecPairs γ →
    p.1 ∈ γ ∧ p.2 ∈ γ
  | [], _, h => by simp [consecPairs] at h
  | [_], _, h => by simp [consecPairs] at h
  | a :: b :: t, p, h => by
    rw [consecPairs_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · obtain ⟨h1, h2⟩ := mem_consecPairs h
      exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

theorem consecPairs_rel {α : Type*} {R : α → α → Prop} : ∀ {γ : List α}, γ.IsChain R →
    ∀ p ∈ consecPairs γ, R p.1 p.2
  | [], _, _, h => by simp [consecPairs] at h
  | [_], _, _, h => by simp [consecPairs] at h
  | a :: b :: t, hch, p, h => by
    rw [List.isChain_cons_cons] at hch
    rw [consecPairs_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact hch.1
    · exact consecPairs_rel hch.2 p h

/-- Realized consecutive edges of a route form a connected set from its first to its last point. -/
theorem route_union_connected {α E : Type*} [TopologicalSpace E] (T : α × α → Set E)
    (pt : α → E) : ∀ (γ : List α) (a b : α), γ.head? = some a → γ.getLast? = some b →
      (∀ p ∈ consecPairs γ, IsConnected (T p) ∧ pt p.1 ∈ T p ∧ pt p.2 ∈ T p) →
      IsConnected ((⋃ p ∈ consecPairs γ, T p) ∪ {pt a}) ∧
        pt b ∈ (⋃ p ∈ consecPairs γ, T p) ∪ {pt a}
  | [], a, b, h, _, _ => by simp at h
  | [c], a, b, h1, h2, _ => by
    simp only [List.head?_cons, Option.some.injEq] at h1
    simp only [List.getLast?_singleton, Option.some.injEq] at h2
    subst h1; subst h2
    simp [consecPairs, isConnected_singleton]
  | c :: e :: t, a, b, h1, h2, hT => by
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    rw [List.getLast?_cons_cons] at h2
    have hT' : ∀ p ∈ consecPairs (e :: t), IsConnected (T p) ∧ pt p.1 ∈ T p ∧ pt p.2 ∈ T p :=
      fun p hp => hT p (by rw [consecPairs_cons_cons]; exact List.mem_cons_of_mem _ hp)
    obtain ⟨hc, hb⟩ := route_union_connected T pt (e :: t) e b rfl h2 hT'
    obtain ⟨hTc, hTa, hTe⟩ := hT (c, e) (by rw [consecPairs_cons_cons]; exact List.mem_cons_self)
    have heq : (⋃ p ∈ consecPairs (c :: e :: t), T p) ∪ {pt c} =
        T (c, e) ∪ ((⋃ p ∈ consecPairs (e :: t), T p) ∪ {pt e}) := by
      ext x
      simp only [consecPairs_cons_cons, List.mem_cons, mem_union, mem_iUnion, exists_prop,
        mem_singleton_iff]
      constructor
      · rintro ((⟨p, rfl | hp, hx⟩) | rfl)
        · exact Or.inl hx
        · exact Or.inr (Or.inl ⟨p, hp, hx⟩)
        · exact Or.inl hTa
      · rintro (hx | (⟨p, hp, hx⟩ | rfl))
        · exact Or.inl ⟨(c, e), Or.inl rfl, hx⟩
        · exact Or.inl ⟨p, Or.inr hp, hx⟩
        · exact Or.inl ⟨(c, e), Or.inl rfl, hTe⟩
    rw [heq]
    exact ⟨IsConnected.union ⟨pt e, hTe, Or.inr rfl⟩ hTc hc, Or.inr hb⟩

/-- At most `2d` lattice neighbours per site. -/
theorem card_adjacent_pairs_le (S : Finset (Zd d × Zd d)) (Box : Finset (Zd d))
    (hS : ∀ p ∈ S, p.1 ∈ Box ∧ LAdj p.1 p.2) : S.card ≤ 2 * d * Box.card := by
  classical
  let g : Zd d × (Fin d × Bool) → Zd d × Zd d := fun q =>
    (q.1, if q.2.2 then q.1 + Pi.single q.2.1 1 else q.1 - Pi.single q.2.1 1)
  have hsub : S ⊆ (Box ×ˢ (Finset.univ : Finset (Fin d × Bool))).image g := by
    intro p hp
    obtain ⟨h1, hadj⟩ := hS p hp
    obtain ⟨i, hi | hi⟩ := hadj.exists_eq_add_single
    · refine Finset.mem_image.mpr ⟨(p.1, (i, true)), by simp [h1], ?_⟩
      simp only [g, if_true]
      rw [← hi]
    · refine Finset.mem_image.mpr ⟨(p.1, (i, false)), by simp [h1], ?_⟩
      simp only [g, Bool.false_eq_true, if_false]
      rw [hi, add_sub_cancel_right]
      exact Prod.ext hi.symm rfl
  calc S.card ≤ ((Box ×ˢ (Finset.univ : Finset (Fin d × Bool))).image g).card :=
        Finset.card_le_card hsub
    _ ≤ (Box ×ˢ (Finset.univ : Finset (Fin d × Bool))).card := Finset.card_image_le
    _ = 2 * d * Box.card := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_bool]
        ring

/-- The count parameter of the good core. -/
def goodCoreBox (R : ℝ) (m : ℕ) : ℕ :=
  ⌈R / rscale m + ((2 * (1 + m) ^ 2 : ℕ) : ℝ) + 2⌉₊

/-- The countable vertex set of the SV-08.12 coding: points with rational coordinates and the
dyadic lattice points of every level. -/
def s08RatPts (d : ℕ) : Set (Space d) :=
  range HigherDimLFPP.ratPt ∪ ⋃ m : ℕ, range (latPt (d := d) (rscale m))

theorem countable_s08RatPts (d : ℕ) : (s08RatPts d).Countable :=
  (countable_range _).union (countable_iUnion fun _ => countable_range _)

theorem latPt_mem_s08RatPts (m : ℕ) (z : Zd d) : latPt (rscale m) z ∈ s08RatPts d :=
  Or.inr (mem_iUnion.mpr ⟨m, z, rfl⟩)

/-- **SV-08.7** (deterministic good-depth core). -/
theorem s08_good_core_rat (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ρ : Mollifier d)
    (H X : ℝ≥0 → Ω → C(Space d, ℝ)) (F : CutoffPair → Ω → C(Space d, ℝ))
    (hX : ∀ t, Measurable (X t)) {ξ q : ℝ} (hξ : 0 < ξ) (hq0 : 0 < q) (hq1 : q < 1)
    {Wplus : Set (Space d)} {zplus : Space d} {Rplus : ℝ}
    (hWplus : Wplus ⊆ cbox zplus Rplus) {M n : ℕ} {ω : Ω}
    (hω : ω ∈ sourceGoodMeshEvent P ρ H X F ξ q Wplus M n)
    {m : ℕ} (hMm : M ≤ m + 1) (hmn : m < n)
    {V U T : Set (Space d)} {R : ℝ} (hVo : IsOpen V) (hVc : IsPathConnected V)
    (hV : V ⊆ cbox 0 R)
    (hbuffer : ∀ w ∈ V,
      obox w ((((2 * (1 + m) ^ 2 : ℕ) : ℝ) + 4) * rscale m) ⊆ U)
    (hUW : U ⊆ Wplus) (hT : IsCompact T) (hρT : edgeMollifierBuffer ρ n U ⊆ T)
    (Elig : Finset (Zd d))
    (hElig : ∀ u ∈ Elig, u ∈ infCluster {v | ω ∈ cutoffGoodLabels P X F ξ q Wplus n m v} ∧
      latPt (rscale m) u ∈ V) (hne : Elig.Nonempty) :
    ∃ G : PolygonalTrace (Space d), IsConnected G.trace ∧ G.trace ⊆ U ∧
      (∀ u ∈ Elig, latPt (rscale m) u ∈ G.trace) ∧
      G.mass (fun z => ENNReal.ofReal (Real.exp (ξ * X n ω z))) ≤
        ENNReal.ofReal ((2 * d * (2 * goodCoreBox R m + 1) ^ d : ℕ) *
          (2 * rscale m * pointQuantile P (fun k => X k) ξ q (n - m)) *
          Real.exp (ξ * sSup ((H m ω) '' T))) ∧ G.VertsIn (s08RatPts d) := by
  classical
  set s := rscale m with hs_def
  have hs : 0 < s := rscale_pos m
  set b := pointQuantile P (fun k => X k) ξ q (n - m) with hb_def
  have hb : 0 < b := point_quantile_pos hd P (fun k => X k) (fun k => hX k) ξ q hq0 hq1 (n - m)
  let Good : Set (Zd d) := {v | ω ∈ cutoffGoodLabels P X F ξ q Wplus n m v}
  have hf : Goodᶜ.Finite := cutoffGoodLabels_bad_finite P X F ξ q hWplus n m ω
  set D : ℕ := 2 * (1 + m) ^ 2 with hD_def
  have hsmall : SmallClusters Good D := (hω.2 m (Finset.mem_Ico.mpr ⟨by omega, hmn⟩)).1
  let φ : C(Space d, ℝ) := X n ω
  let f : C(Space d, ℝ) := F (natCutoffs m n hmn.le) ω
  have hsplit : ∀ x, φ x = mollify ρ (dyadicScale n) (HigherDimLQGMetric.ofCont (H m ω)) x +
      f x := regularSplitEvent_split hω.1 m n hmn.le
  -- good edges and their realizations
  let goodEdge : Zd d × Zd d → Prop := fun p =>
    p.1 ∈ Good ∧ LAdj p.1 p.2 ∧ obox (latPt s p.1) (2 * s) ⊆ U
  have hreal : ∀ p, goodEdge p → ∃ A : PolygonalTrace (Space d),
      A.trace ⊆ obox (latPt s p.1) (2 * s) ∧ IsConnected A.trace ∧ latPt s p.1 ∈ A.trace ∧
      latPt s p.2 ∈ A.trace ∧
      A.mass (fun z => ENNReal.ofReal (Real.exp (ξ * φ z))) ≤
        ENNReal.ofReal (Real.exp (ξ * sSup ((H m ω) '' T)) * (2 * s * b)) ∧
      A.VertsIn (s08RatPts d) := by
    rintro p ⟨hgood, hadj, hbox⟩
    have hlab := hgood
    change ω ∈ cutoffGoodLabels P X F ξ q Wplus n m p.1 at hlab
    rw [cutoffGoodLabels_eq P X F ξ q Wplus hmn.le] at hlab
    have hin : latPt s p.1 ∈ U := hbox (HigherDimLFPP.DGZ.mem_obox_self _ (by positivity))
    have hfine : lfppDistOn ξ f (obox (latPt s p.1) (2 * s)) (latPt s p.1) (latPt s p.2) ≤
        s * b := (hlab.resolve_left (not_not.mpr (hUW hin))) p.2 hadj
    have hne : latPt s p.1 ≠ latPt s p.2 := fun h => hadj.ne (by
      have := fbPt_injective (0 : Space d) hs (by simpa [fbPt] using h); exact this)
    obtain ⟨A, hAV, hAc, hA1, hA2, hAmass, hAvert⟩ := exists_polygonal_realization_rat
      (HigherDimLFPP.DGZ.isOpen_obox _ _) hne (edge_pcwJoined hs hadj)
      (show lfppDistOn ξ f _ _ _ < 2 * s * b by nlinarith)
    have hQ : insert (latPt s p.1) (insert (latPt s p.2) (range HigherDimLFPP.ratPt)) ⊆
        s08RatPts d := by
      intro z hz
      rcases hz with rfl | rfl | hz
      · exact latPt_mem_s08RatPts m p.1
      · exact latPt_mem_s08RatPts m p.2
      · exact Or.inl hz
    refine ⟨A, hAV, hAc, hA1, hA2, ?_, hAvert.mono hQ⟩
    have hcoarse : ∀ z ∈ A.trace, ENNReal.ofReal (Real.exp (ξ * φ z)) ≤
        ENNReal.ofReal (Real.exp (ξ * sSup ((H m ω) '' T))) *
          ENNReal.ofReal (Real.exp (ξ * f z)) := by
      intro z hz
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      rw [hsplit z, mul_add]
      have hbuf : edgeMollifierBuffer ρ n (obox (latPt s p.1) (2 * s)) ⊆ T := by
        intro y hy
        simp only [edgeMollifierBuffer, mem_iUnion] at hy ⊢
        obtain ⟨w, hw, hy⟩ := hy
        exact hρT (by simp only [edgeMollifierBuffer, mem_iUnion]; exact ⟨w, hbox hw, hy⟩)
      have := coarse_convolution_le ρ n (H m ω) hT hbuf (hAV hz)
      nlinarith
    calc A.mass (fun z => ENNReal.ofReal (Real.exp (ξ * φ z)))
        ≤ ENNReal.ofReal (Real.exp (ξ * sSup ((H m ω) '' T))) *
          A.mass (fun z => ENNReal.ofReal (Real.exp (ξ * f z))) :=
          A.mass_le_mul ENNReal.ofReal_ne_top hcoarse
      _ ≤ ENNReal.ofReal (Real.exp (ξ * sSup ((H m ω) '' T))) * ENNReal.ofReal (2 * s * b) :=
          mul_le_mul' le_rfl hAmass
      _ = _ := (ENNReal.ofReal_mul (Real.exp_nonneg _)).symm
  let Tr : Zd d × Zd d → PolygonalTrace (Space d) := fun p =>
    if h : goodEdge p then Classical.choose (hreal p h) else PolygonalTrace.s08Empty
  have hTr : ∀ p (h : goodEdge p), Tr p = Classical.choose (hreal p h) := fun p h => dif_pos h
  -- anchor and routes
  obtain ⟨u₀, hu₀⟩ := hne
  have hroute : ∀ u ∈ Elig, ∃ γ : List (Zd d), γ.Nodup ∧ γ.IsChain LAdj ∧ γ.head? = some u₀ ∧
      γ.getLast? = some u ∧ γ.length ≤ (2 * ⌈R / s + (D : ℝ) + 2⌉₊ + 1) ^ d ∧
      ∀ z ∈ γ, z ∈ Good ∧ (∃ w ∈ V, latPt s z ∈ obox w (((D : ℝ) + 2) * s)) ∧
        obox (latPt s z) (2 * s) ⊆ U := by
    intro u hu
    exact macroscopic_good_core_route hd hf hsmall hs hVo hV
      (by simpa [hD_def] using hbuffer) (hElig u₀ hu₀).1 (hElig u hu).1
      (hVc.joinedIn _ (hElig u₀ hu₀).2 _ (hElig u hu).2)
  choose γ hγ using hroute
  -- the extra edge at the anchor (so that the edge set is never empty)
  let i₀ : Fin d := ⟨0, by omega⟩
  let e₀ : Zd d × Zd d := (u₀, u₀ + Pi.single i₀ 1)
  have hu₀box : obox (latPt s u₀) (2 * s) ⊆ U := by
    refine Subset.trans ?_ (hbuffer _ (hElig u₀ hu₀).2)
    intro z hz i
    exact (hz i).trans_le (by have := hs.le; push_cast; nlinarith [sq_nonneg (1 + (m : ℝ))])
  have he₀ : goodEdge e₀ :=
    ⟨infCluster_subset _ (hElig u₀ hu₀).1, lAdj_add_single u₀ i₀, hu₀box⟩
  -- the used edge set, each lattice edge once
  let S : Finset (Zd d × Zd d) :=
    insert e₀ (Elig.attach.biUnion fun u => (consecPairs (γ u.1 u.2)).toFinset)
  have hSgood : ∀ p ∈ S, goodEdge p := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact he₀
    · obtain ⟨u, -, hpu⟩ := Finset.mem_biUnion.mp hp
      have hp' := List.mem_toFinset.mp hpu
      obtain ⟨-, hch, -, -, -, hmem⟩ := hγ u.1 u.2
      exact ⟨(hmem p.1 (mem_consecPairs hp').1).1, consecPairs_rel hch p hp',
        (hmem p.1 (mem_consecPairs hp').1).2.2⟩
  let G := PolygonalTrace.unionFinset S Tr
  have hGtr : G.trace = ⋃ p ∈ S, (Tr p).trace := PolygonalTrace.trace_unionFinset S Tr
  have hTprops : ∀ p ∈ S, (Tr p).trace ⊆ U ∧ IsConnected (Tr p).trace ∧
      latPt s p.1 ∈ (Tr p).trace ∧ latPt s p.2 ∈ (Tr p).trace ∧
      (Tr p).mass (fun z => ENNReal.ofReal (Real.exp (ξ * φ z))) ≤
        ENNReal.ofReal (Real.exp (ξ * sSup ((H m ω) '' T)) * (2 * s * b)) := by
    intro p hp
    have hg := hSgood p hp
    rw [hTr p hg]
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := Classical.choose_spec (hreal p hg)
    exact ⟨h1.trans hg.2.2, h2, h3, h4, h5⟩
  have hTvert : ∀ p, (Tr p).VertsIn (s08RatPts d) := by
    intro p
    by_cases hg : goodEdge p
    · rw [hTr p hg]; exact (Classical.choose_spec (hreal p hg)).2.2.2.2.2
    · simp only [Tr, dif_neg hg]; exact PolygonalTrace.vertsIn_empty _
  -- every eligible point lies on the core, and the core is connected
  have hroutes_sub : ∀ u (hu : u ∈ Elig),
      (⋃ p ∈ consecPairs (γ u hu), (Tr p).trace) ⊆ G.trace := by
    intro u hu x hx
    obtain ⟨p, hp, hx⟩ := mem_iUnion₂.mp hx
    rw [hGtr]
    exact mem_iUnion₂.mpr ⟨p, Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨⟨u, hu⟩, Finset.mem_attach _ _, List.mem_toFinset.mpr hp⟩), hx⟩
  have hu₀G : latPt s u₀ ∈ G.trace := by
    rw [hGtr]
    exact mem_iUnion₂.mpr ⟨e₀, Finset.mem_insert_self _ _, (hTprops e₀
      (Finset.mem_insert_self _ _)).2.2.1⟩
  have hroute_conn : ∀ u (hu : u ∈ Elig),
      IsConnected ((⋃ p ∈ consecPairs (γ u hu), (Tr p).trace) ∪ {latPt s u₀}) ∧
        latPt s u ∈ (⋃ p ∈ consecPairs (γ u hu), (Tr p).trace) ∪ {latPt s u₀} := by
    intro u hu
    obtain ⟨-, -, hhead, hlast, -, -⟩ := hγ u hu
    apply route_union_connected (fun p => (Tr p).trace) (latPt s) (γ u hu) u₀ u hhead hlast
    intro p hp
    have hpS : p ∈ S := Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨⟨u, hu⟩, Finset.mem_attach _ _, List.mem_toFinset.mpr hp⟩)
    obtain ⟨-, h2, h3, h4, -⟩ := hTprops p hpS
    exact ⟨h2, h3, h4⟩
  refine ⟨G, ⟨⟨latPt s u₀, hu₀G⟩, ?_⟩, ?_, fun u hu => ?_, ?_,
    PolygonalTrace.vertsIn_unionFinset S Tr fun p _ => hTvert p⟩
  · apply isPreconnected_of_forall (latPt s u₀)
    intro y hy
    have hy' := hy
    rw [hGtr] at hy'
    obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.mp hy'
    obtain ⟨-, hTc, hT1, -, -⟩ := hTprops p hp
    -- the edge's first endpoint is joined to the anchor inside the core
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact ⟨(Tr e₀).trace, fun x hx => by
        rw [hGtr]; exact mem_iUnion₂.mpr ⟨e₀, hp, hx⟩, hT1, hyp, hTc.isPreconnected⟩
    · obtain ⟨u, -, hpu⟩ := Finset.mem_biUnion.mp hp'
      have hpu' := List.mem_toFinset.mp hpu
      -- the route of `u` passes through `p`; use the prefix up to `p` via the whole route set
      obtain ⟨hrc, -⟩ := hroute_conn u.1 u.2
      have hsubp : (Tr p).trace ⊆ (⋃ q ∈ consecPairs (γ u.1 u.2), (Tr q).trace) ∪
          {latPt s u₀} := fun x hx => Or.inl (mem_iUnion₂.mpr ⟨p, hpu', hx⟩)
      refine ⟨(⋃ q ∈ consecPairs (γ u.1 u.2), (Tr q).trace) ∪ {latPt s u₀}, ?_, Or.inr rfl,
        hsubp hyp, hrc.isPreconnected⟩
      apply union_subset (hroutes_sub u.1 u.2)
      intro x hx; rw [mem_singleton_iff.mp hx]; exact hu₀G
  · rw [hGtr]
    exact iUnion₂_subset fun p hp => (hTprops p hp).1
  · obtain ⟨-, hmem⟩ := hroute_conn u hu
    rcases hmem with hmem | hmem
    · exact hroutes_sub u hu hmem
    · rw [mem_singleton_iff.mp hmem]; exact hu₀G
  · -- mass: each used edge once
    have hcard : S.card ≤ 2 * d * (2 * goodCoreBox R m + 1) ^ d := by
      have hbox : ∀ p ∈ S, p.1 ∈ boxF (0 : Zd d) (goodCoreBox R m) ∧ LAdj p.1 p.2 := by
        intro p hp
        refine ⟨?_, (hSgood p hp).2.1⟩
        apply mem_boxF.mpr
        intro i
        simp only [Pi.zero_apply, sub_zero]
        -- `p.1` lies within `(D+2)s` of a point of `V ⊆ cbox 0 R`
        have hnear : ∃ w ∈ V, latPt s p.1 ∈ obox w (((D : ℝ) + 2) * s) := by
          rcases Finset.mem_insert.mp hp with rfl | hp'
          · refine ⟨latPt s u₀, (hElig u₀ hu₀).2, fun j => ?_⟩
            have hpos : (0 : ℝ) < ((D : ℝ) + 2) * s := by positivity
            change |(latPt s u₀) j - (latPt s u₀) j| < _
            simpa using hpos
          · obtain ⟨u, -, hpu⟩ := Finset.mem_biUnion.mp hp'
            obtain ⟨-, -, -, -, -, hmem⟩ := hγ u.1 u.2
            exact (hmem p.1 (mem_consecPairs (List.mem_toFinset.mp hpu)).1).2.1
        obtain ⟨w, hw, hpw⟩ := hnear
        have hwR : |w i| ≤ R := by simpa using hV hw i
        have h1 := hpw i
        have htri := abs_sub_le (latPt s p.1 i) (w i) 0
        simp only [sub_zero, HigherDimLFPP.DGZ.latPt_apply] at htri h1
        rw [abs_mul, abs_of_pos hs] at htri
        have hab : s * |((p.1 i : ℤ) : ℝ)| ≤ R + ((D : ℝ) + 2) * s := by linarith
        have hr : |((p.1 i : ℤ) : ℝ)| ≤ R / s + (D : ℝ) + 2 := by
          have hs0 := hs.ne'
          rw [show R / s + (D : ℝ) + 2 = (R + ((D : ℝ) + 2) * s) / s by
            rw [add_div, mul_div_cancel_right₀ _ hs0]; ring]
          exact (le_div_iff₀ hs).mpr (by linarith)
        have hceil := hr.trans (Nat.le_ceil (R / s + (D : ℝ) + 2))
        have : |p.1 i| ≤ (goodCoreBox R m : ℤ) := by
          unfold goodCoreBox
          rw [← hs_def, ← hD_def]
          exact_mod_cast hceil
        exact this
      calc S.card ≤ 2 * d * (boxF (0 : Zd d) (goodCoreBox R m)).card :=
            card_adjacent_pairs_le S _ hbox
        _ = 2 * d * (2 * goodCoreBox R m + 1) ^ d := by rw [card_boxF]
    calc G.mass (fun z => ENNReal.ofReal (Real.exp (ξ * X n ω z)))
        ≤ ∑ p ∈ S, (Tr p).mass (fun z => ENNReal.ofReal (Real.exp (ξ * φ z))) :=
          PolygonalTrace.mass_unionFinset_le S Tr _
      _ ≤ ∑ _p ∈ S, ENNReal.ofReal (Real.exp (ξ * sSup ((H m ω) '' T)) * (2 * s * b)) :=
          Finset.sum_le_sum fun p hp => (hTprops p hp).2.2.2.2
      _ = (S.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (ξ * sSup ((H m ω) '' T)) * (2 * s * b)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * d * (2 * goodCoreBox R m + 1) ^ d : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal (Real.exp (ξ * sSup ((H m ω) '' T)) * (2 * s * b)) :=
          mul_le_mul' (by exact_mod_cast hcard) le_rfl
      _ = _ := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1
          ring

/-- `s08_good_core_rat` without the vertex coding. -/
theorem s08_good_core (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ρ : Mollifier d)
    (H X : ℝ≥0 → Ω → C(Space d, ℝ)) (F : CutoffPair → Ω → C(Space d, ℝ))
    (hX : ∀ t, Measurable (X t)) {ξ q : ℝ} (hξ : 0 < ξ) (hq0 : 0 < q) (hq1 : q < 1)
    {Wplus : Set (Space d)} {zplus : Space d} {Rplus : ℝ}
    (hWplus : Wplus ⊆ cbox zplus Rplus) {M n : ℕ} {ω : Ω}
    (hω : ω ∈ sourceGoodMeshEvent P ρ H X F ξ q Wplus M n)
    {m : ℕ} (hMm : M ≤ m + 1) (hmn : m < n)
    {V U T : Set (Space d)} {R : ℝ} (hVo : IsOpen V) (hVc : IsPathConnected V)
    (hV : V ⊆ cbox 0 R)
    (hbuffer : ∀ w ∈ V,
      obox w ((((2 * (1 + m) ^ 2 : ℕ) : ℝ) + 4) * rscale m) ⊆ U)
    (hUW : U ⊆ Wplus) (hT : IsCompact T) (hρT : edgeMollifierBuffer ρ n U ⊆ T)
    (Elig : Finset (Zd d))
    (hElig : ∀ u ∈ Elig, u ∈ infCluster {v | ω ∈ cutoffGoodLabels P X F ξ q Wplus n m v} ∧
      latPt (rscale m) u ∈ V) (hne : Elig.Nonempty) :
    ∃ G : PolygonalTrace (Space d), IsConnected G.trace ∧ G.trace ⊆ U ∧
      (∀ u ∈ Elig, latPt (rscale m) u ∈ G.trace) ∧
      G.mass (fun z => ENNReal.ofReal (Real.exp (ξ * X n ω z))) ≤
        ENNReal.ofReal ((2 * d * (2 * goodCoreBox R m + 1) ^ d : ℕ) *
          (2 * rscale m * pointQuantile P (fun k => X k) ξ q (n - m)) *
          Real.exp (ξ * sSup ((H m ω) '' T))) := by
  obtain ⟨G, h1, h2, h3, h4, -⟩ := s08_good_core_rat hd P ρ H X F hX hξ hq0 hq1 hWplus hω hMm hmn
    hVo hVc hV hbuffer hUW hT hρT Elig hElig hne
  exact ⟨G, h1, h2, h3, h4⟩

end PositiveQMetric

#print axioms PositiveQMetric.s08_good_core
#print axioms PositiveQMetric.s08_good_core_rat
