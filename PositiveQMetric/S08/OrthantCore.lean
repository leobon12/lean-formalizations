import PositiveQMetric.S08.OrthantChain

/-!
# SV-08.11: the good-depth core (SV-08.7) in a clipped orthant

`orthant_good_core` is `s08_good_core_rat` for inward eligible vertices: the routes from the anchor
are found for the reflected labels (`macroscopic_good_core_route` on `fold⁻¹(Good)`, whose closed
clusters are small by `smallClusters_fold`) and folded back (`fold_route`). Every used fine edge is
then a good inward edge, realized once by a polygonal near-minimizer inside its domain. The caller
supplies, as `hfoldU`, the geometric fact that the domain of a folded site near the routing region
lies in the target region `U` (for the clipped band: the fold changes the maximum norm by at most
`16` mesh steps and inward domains lie in the orthant).
-/

noncomputable section
open Set MeasureTheory HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- The lattice box containing the orthant core at depth `m`. -/
def orthCoreBox (R : ℝ) (m : ℕ) : ℕ :=
  ⌈R / rscale m + ((2 * (2 * (1 + m) ^ 2) : ℕ) : ℝ) + 2⌉₊ + 16

/-- **SV-08.7 in a clipped orthant.** -/
theorem orthant_good_core (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ρ : Mollifier d)
    (H X : ℝ≥0 → Ω → C(Space d, ℝ)) (F : CutoffPair → Ω → C(Space d, ℝ))
    (hX : ∀ t, Measurable (X t)) {ξ q : ℝ} (hξ : 0 < ξ) (hq0 : 0 < q) (hq1 : q < 1)
    {Wplus : Set (Space d)} {zplus : Space d} {Rplus : ℝ}
    (hWplus : Wplus ⊆ cbox zplus Rplus) {M n : ℕ} {ω : Ω}
    (hω : ω ∈ sourceGoodMeshEvent P ρ H X F ξ q Wplus M n)
    {m : ℕ} (hMm : M ≤ m + 1) (hmn : m < n)
    {clipped : Finset (Fin d)} {s₀ : Fin d → ℤ} (hsg : IsSignVec clipped s₀)
    {V U T : Set (Space d)} {R : ℝ} (hVo : IsOpen V) (hVc : IsPathConnected V)
    (hV : V ⊆ cbox 0 R)
    (hfoldU : ∀ y : Zd d, (∃ w ∈ V, latPt (rscale m) y ∈
        obox w ((((2 * (2 * (1 + m) ^ 2) : ℕ) : ℝ) + 2) * rscale m)) →
      obox (latPt (rscale m) (inwardFold clipped s₀ (orthB s₀) y)) (2 * rscale m) ⊆ U)
    (hUW : U ⊆ Wplus) (hT : IsCompact T) (hρT : edgeMollifierBuffer ρ n U ⊆ T)
    (Elig : Finset (Zd d))
    (hElig : ∀ u ∈ Elig, u ∈ infCluster ({v | ω ∈ cutoffGoodLabels P X F ξ q Wplus n m v} ∩
      inwardRegion clipped s₀ (orthB s₀)) ∧ latPt (rscale m) u ∈ V) (hne : Elig.Nonempty) :
    ∃ G : PolygonalTrace (Space d), IsConnected G.trace ∧ G.trace ⊆ U ∧
      (∀ u ∈ Elig, latPt (rscale m) u ∈ G.trace) ∧
      G.mass (fun z => ENNReal.ofReal (Real.exp (ξ * X n ω z))) ≤
        ENNReal.ofReal ((2 * d * (2 * orthCoreBox R m + 1) ^ d : ℕ) *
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
  let In := inwardRegion clipped s₀ (orthB s₀)
  let fold := inwardFold clipped s₀ (orthB s₀)
  have hElig' : ∀ u ∈ Elig, u ∈ infCluster (fold ⁻¹' Good) := fun u hu =>
    infCluster_inward_subset hsg Good (hElig u hu).1
  have hf' : (fold ⁻¹' Good)ᶜ.Finite := fold_bad_finite hsg hf
  have hs' : SmallClusters (fold ⁻¹' Good) (2 * D) := smallClusters_fold hsg hsmall
  have hroute : ∀ u ∈ Elig, ∃ γ : List (Zd d), γ.IsChain LAdj ∧ γ.head? = some u₀ ∧
      γ.getLast? = some u ∧
      ∀ z ∈ γ, z ∈ Good ∧ (∀ i, |z i| ≤ (orthCoreBox R m : ℤ)) ∧
        obox (latPt s z) (2 * s) ⊆ U := by
    intro u hu
    obtain ⟨γ₀, -, hch, hhead, hlast, -, hmem⟩ := macroscopic_good_core_route hd hf' hs' hs hVo hV
      (U := univ) (fun _ _ => subset_univ _) (hElig' u₀ hu₀) (hElig' u hu)
      (hVc.joinedIn _ (hElig u₀ hu₀).2 _ (hElig u hu).2)
    cases γ₀ with
    | nil => simp at hhead
    | cons y₀ tl =>
      have hy₀ : y₀ = u₀ := by simpa using hhead
      obtain ⟨γ', hch', hh', hl', -, hg'⟩ := fold_route hsg Good y₀ tl hch
        (fun z hz => (hmem z hz).1)
      have hlastu : (y₀ :: tl).getLast (List.cons_ne_nil y₀ tl) = u := by
        rw [List.getLast?_eq_getLast (List.cons_ne_nil _ _)] at hlast
        exact Option.some.inj hlast
      refine ⟨γ', hch', by rw [hh', hy₀, inwardFold_of_mem hsg (hElig u₀ hu₀).1.1.2],
        by rw [hl', hlastu, inwardFold_of_mem hsg (hElig u hu).1.1.2], fun z hz => ?_⟩
      obtain ⟨hzG, hzI, y, hy, rfl⟩ := hg' z hz
      obtain ⟨-, ⟨w, hw, hyw⟩, -⟩ := hmem y hy
      refine ⟨hzG, fun i => ?_, hfoldU y ⟨w, hw, fun j => (hyw j).trans_le le_rfl⟩⟩
      -- the folded site is within 16 mesh steps (coordinatewise) of the route site
      have key : ∀ (b0 s1 t : ℤ), |s1| = 1 → abs (b0 + s1 * |t - b0|) ≤ |t| + 2 * |b0| := by
        intro b0 s1 t hs1
        calc abs (b0 + s1 * |t - b0|) ≤ |b0| + abs (s1 * |t - b0|) := abs_add_le _ _
          _ = |b0| + |t - b0| := by rw [abs_mul, hs1, one_mul, abs_abs]
          _ ≤ |b0| + (|t| + |b0|) := by gcongr; exact abs_sub _ _
          _ = |t| + 2 * |b0| := by ring
      have hfi : |fold y i| ≤ |y i| + 16 := by
        by_cases hi : i ∈ clipped
        · simp only [fold, inwardFold, hi, if_true, orthB]
          have hs1 : |s₀ i| = 1 := by rcases hsg i hi with h | h <;> rw [h] <;> norm_num
          have hb8 : |s₀ i * 8| = 8 := by rw [abs_mul, hs1]; norm_num
          have := key (s₀ i * 8) (s₀ i) (y i) hs1
          rw [hb8] at this
          linarith
        · simp only [fold, inwardFold, hi, if_false]; linarith
      have hwR : |w i| ≤ R := by simpa using hV hw i
      have h1 := hyw i
      have htri := abs_sub_le (latPt s y i) (w i) 0
      simp only [sub_zero, HigherDimLFPP.DGZ.latPt_apply] at htri h1
      rw [abs_mul, abs_of_pos hs] at htri
      have hab : s * |((y i : ℤ) : ℝ)| ≤ R + ((((2 * D : ℕ) : ℝ)) + 2) * s := by linarith
      have hr : |((y i : ℤ) : ℝ)| ≤ R / s + ((2 * D : ℕ) : ℝ) + 2 := by
        have hs0 := hs.ne'
        rw [show R / s + ((2 * D : ℕ) : ℝ) + 2 = (R + (((2 * D : ℕ) : ℝ) + 2) * s) / s by
          rw [add_div, mul_div_cancel_right₀ _ hs0]; ring]
        exact (le_div_iff₀ hs).mpr (by linarith)
      have hceil := hr.trans (Nat.le_ceil (R / s + ((2 * D : ℕ) : ℝ) + 2))
      have hyi : |y i| ≤ (⌈R / s + ((2 * D : ℕ) : ℝ) + 2⌉₊ : ℤ) := by exact_mod_cast hceil
      have : (orthCoreBox R m : ℤ) = (⌈R / s + ((2 * D : ℕ) : ℝ) + 2⌉₊ : ℤ) + 16 := by
        unfold orthCoreBox; rw [← hs_def, ← hD_def]; push_cast; ring
      rw [this]
      linarith
  choose γ hγ using hroute
  -- the extra edge at the anchor (so that the edge set is never empty)
  let i₀ : Fin d := ⟨0, by omega⟩
  let e₀ : Zd d × Zd d := (u₀, u₀ + Pi.single i₀ 1)
  have hu₀box : obox (latPt s u₀) (2 * s) ⊆ U := by
    have h := hfoldU u₀ ⟨latPt s u₀, (hElig u₀ hu₀).2, HigherDimLFPP.DGZ.mem_obox_self _
      (by have := hs; positivity)⟩
    rwa [inwardFold_of_mem hsg (hElig u₀ hu₀).1.1.2] at h
  have he₀ : goodEdge e₀ :=
    ⟨(infCluster_subset _ (hElig u₀ hu₀).1).1, lAdj_add_single u₀ i₀, hu₀box⟩
  -- the used edge set, each lattice edge once
  let S : Finset (Zd d × Zd d) :=
    insert e₀ (Elig.attach.biUnion fun u => (consecPairs (γ u.1 u.2)).toFinset)
  have hSgood : ∀ p ∈ S, goodEdge p := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact he₀
    · obtain ⟨u, -, hpu⟩ := Finset.mem_biUnion.mp hp
      have hp' := List.mem_toFinset.mp hpu
      obtain ⟨hch, -, -, hmem⟩ := hγ u.1 u.2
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
    obtain ⟨-, hhead, hlast, -⟩ := hγ u hu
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
    have hcard : S.card ≤ 2 * d * (2 * orthCoreBox R m + 1) ^ d := by
      have hbox : ∀ p ∈ S, p.1 ∈ boxF (0 : Zd d) (orthCoreBox R m) ∧ LAdj p.1 p.2 := by
        intro p hp
        refine ⟨?_, (hSgood p hp).2.1⟩
        apply mem_boxF.mpr
        intro i
        simp only [Pi.zero_apply, sub_zero]
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · -- the anchor lies in `V ⊆ cbox 0 R`
          have hwR : |latPt s u₀ i| ≤ R := by simpa using hV (hElig u₀ hu₀).2 i
          rw [HigherDimLFPP.DGZ.latPt_apply, abs_mul, abs_of_pos hs] at hwR
          have hr : |((u₀ i : ℤ) : ℝ)| ≤ R / s + ((2 * D : ℕ) : ℝ) + 2 := by
            have : |((u₀ i : ℤ) : ℝ)| ≤ R / s := (le_div_iff₀ hs).mpr (by linarith)
            have : (0 : ℝ) ≤ ((2 * D : ℕ) : ℝ) := Nat.cast_nonneg _
            linarith
          have hceil := hr.trans (Nat.le_ceil (R / s + ((2 * D : ℕ) : ℝ) + 2))
          have hyi : |u₀ i| ≤ (⌈R / s + ((2 * D : ℕ) : ℝ) + 2⌉₊ : ℤ) := by exact_mod_cast hceil
          have : (orthCoreBox R m : ℤ) = (⌈R / s + ((2 * D : ℕ) : ℝ) + 2⌉₊ : ℤ) + 16 := by
            unfold orthCoreBox; rw [← hs_def, ← hD_def]; push_cast; ring
          show |e₀.1 i| ≤ _
          rw [this]; simp only [e₀]; linarith
        · obtain ⟨u, -, hpu⟩ := Finset.mem_biUnion.mp hp'
          obtain ⟨-, -, -, hmem⟩ := hγ u.1 u.2
          exact (hmem p.1 (mem_consecPairs (List.mem_toFinset.mp hpu)).1).2.1 i
      calc S.card ≤ 2 * d * (boxF (0 : Zd d) (orthCoreBox R m)).card :=
            card_adjacent_pairs_le S _ hbox
        _ = 2 * d * (2 * orthCoreBox R m + 1) ^ d := by rw [card_boxF]
    calc G.mass (fun z => ENNReal.ofReal (Real.exp (ξ * X n ω z)))
        ≤ ∑ p ∈ S, (Tr p).mass (fun z => ENNReal.ofReal (Real.exp (ξ * φ z))) :=
          PolygonalTrace.mass_unionFinset_le S Tr _
      _ ≤ ∑ _p ∈ S, ENNReal.ofReal (Real.exp (ξ * sSup ((H m ω) '' T)) * (2 * s * b)) :=
          Finset.sum_le_sum fun p hp => (hTprops p hp).2.2.2.2
      _ = (S.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (ξ * sSup ((H m ω) '' T)) * (2 * s * b)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * d * (2 * orthCoreBox R m + 1) ^ d : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal (Real.exp (ξ * sSup ((H m ω) '' T)) * (2 * s * b)) :=
          mul_le_mul' (by exact_mod_cast hcard) le_rfl
      _ = _ := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1
          ring

end PositiveQMetric

#print axioms PositiveQMetric.orthant_good_core
