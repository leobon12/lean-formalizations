import PositiveQMetric.S08.Prop82CubeExteriorGeom

/-!
# P2b-Corner: the smooth fallback (SV-08.9) in the clipped exterior of a cube

The landed clipped fallback lattice (`orthFbLattice`, a full annular grid of the orthant) passes through the
cube, so the cube-exterior fallback core is built from lattice routes instead, exactly as the good-depth core
(`orthant_good_core`) is, with every site open:

* `s08_core_of_routes` (deterministic): routes from an anchor to every eligible site, each consecutive pair a
  realized "good" edge, give one connected core through every eligible site, of mass at most
  `2d (2·Box+1)^d` times the per-edge bound (each lattice edge counted once).
* `mem_infCluster_univ`, `smallClusters_univ`: with every site open, every site is in the infinite cluster
  and closed clusters are absent, so `macroscopic_good_core_route` routes between any two sites joined in the
  open region `Vc` (path-connected by `S08CubeExtPathConnected d`).
* **`s08_cubeExt_fallback_branch`**: at the fallback depth `J` (mesh `h = 2^{-J}`) the eligible sites are the
  inward folds of the cells of the test region (within `17h` of their points); routes for the all-open
  configuration, folded into the orthant, are realized by straight lattice segments, which lie in
  `band ∩ orthant ∩ exterior` (`fold_obox_subset_cubeExterior`). The core is connected, lies in the region,
  has the fallback mass bound with the count constant `s08CubeFallbackCf d r₁ η`, is `η/2`-dense, and every
  crossing arm is attached at its start by a straight segment inside `obox(P(0), 18h) ∩ orthant` (which lies in
  the exterior since `P(0)` is `η`-deep), at relative cost `(17 √d)/(r₁-r₀) · 2^{-bL}`.
-/

noncomputable section
open Set MeasureTheory HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- Every site lies in the infinite cluster of the all-open configuration. -/
theorem mem_infCluster_univ (hd : 0 < d) (x : Zd d) :
    x ∈ infCluster (univ : Set (Zd d)) := by
  refine ⟨mem_univ _, fun R => ?_⟩
  set i₀ : Fin d := ⟨0, hd⟩
  have hstep : ∀ n : ℕ,
      Relation.ReflTransGen (StepIn univ LAdj) x (x + Pi.single i₀ ((n : ℕ) : ℤ)) := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, Pi.single_zero, add_zero]
      exact Relation.ReflTransGen.refl
    | succ k ih =>
      refine ih.tail ⟨mem_univ _, mem_univ _, ?_⟩
      have e : x + Pi.single i₀ (((k + 1 : ℕ)) : ℤ) =
          x + Pi.single i₀ ((k : ℕ) : ℤ) + Pi.single i₀ 1 := by
        rw [Nat.cast_succ, Pi.single_add, add_assoc]
      rw [e]
      exact lAdj_add_single _ i₀
  refine ⟨x + Pi.single i₀ (((R.natAbs + (x i₀).natAbs + 1 : ℕ)) : ℤ), fun hW => ?_, hstep _⟩
  have h1 := hW i₀
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply, sub_zero] at h1
  have h2 := (abs_le.mp h1).2
  push_cast at h2
  linarith [le_abs_self R, neg_abs_le (x i₀)]

/-- With every site open there is no closed cluster. -/
theorem smallClusters_univ (D : ℕ) : SmallClusters (univ : Set (Zd d)) D := by
  intro C hC
  obtain ⟨c, hc⟩ := hC.1
  exact absurd (mem_univ c) (hC.2.1 hc)

theorem segmentTrace_trace_of_ne {p v : Space d} (h : p ≠ v) :
    (segmentTrace p v).trace = segment ℝ p v := by
  classical
  unfold segmentTrace
  split_ifs with h'
  · exact absurd h' h
  · rw [PolygonalTrace.trace_single]

/-- **A core from routes (deterministic; the tail of `orthant_good_core`).** -/
theorem s08_core_of_routes {s : ℝ} {U : Set (Space d)} {Box : ℕ}
    (good : Zd d × Zd d → Prop) (Tr : Zd d × Zd d → PolygonalTrace (Space d))
    (w : Space d → ℝ≥0∞) (Mw : ℝ≥0∞)
    (hTr : ∀ p, good p → (Tr p).trace ⊆ U ∧ IsConnected (Tr p).trace ∧
      latPt s p.1 ∈ (Tr p).trace ∧ latPt s p.2 ∈ (Tr p).trace ∧ (Tr p).mass w ≤ Mw)
    (hgoodAdj : ∀ p, good p → LAdj p.1 p.2)
    (Elig : Finset (Zd d)) {u₀ : Zd d} (_hu₀ : u₀ ∈ Elig) (e₀ : Zd d × Zd d) (he₀ : good e₀)
    (he₀1 : e₀.1 = u₀) (hu₀box : ∀ i, |u₀ i| ≤ (Box : ℤ))
    (γ : Zd d → List (Zd d))
    (hγ : ∀ u ∈ Elig, (γ u).head? = some u₀ ∧ (γ u).getLast? = some u ∧
      (∀ p ∈ consecPairs (γ u), good p) ∧ ∀ z ∈ γ u, ∀ i, |z i| ≤ (Box : ℤ)) :
    ∃ G : PolygonalTrace (Space d), IsConnected G.trace ∧ G.trace ⊆ U ∧
      (∀ u ∈ Elig, latPt s u ∈ G.trace) ∧
      G.mass w ≤ ((2 * d * (2 * Box + 1) ^ d : ℕ) : ℝ≥0∞) * Mw := by
  classical
  let S : Finset (Zd d × Zd d) := insert e₀ (Elig.biUnion fun u => (consecPairs (γ u)).toFinset)
  have hSgood : ∀ p ∈ S, good p := by
    intro p hp
    rcases Finset.mem_insert.mp hp with hpe | hp
    · rw [hpe]; exact he₀
    · obtain ⟨u, hu, hpu⟩ := Finset.mem_biUnion.mp hp
      exact (hγ u hu).2.2.1 p (List.mem_toFinset.mp hpu)
  let G := PolygonalTrace.unionFinset S Tr
  have hGtr : G.trace = ⋃ p ∈ S, (Tr p).trace := PolygonalTrace.trace_unionFinset S Tr
  have hroutes_sub : ∀ u ∈ Elig, (⋃ p ∈ consecPairs (γ u), (Tr p).trace) ⊆ G.trace := by
    intro u hu x hx
    obtain ⟨p, hp, hx⟩ := mem_iUnion₂.mp hx
    rw [hGtr]
    exact mem_iUnion₂.mpr ⟨p, Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨u, hu, List.mem_toFinset.mpr hp⟩), hx⟩
  have hu₀G : latPt s u₀ ∈ G.trace := by
    rw [hGtr]
    refine mem_iUnion₂.mpr ⟨e₀, Finset.mem_insert_self _ _, ?_⟩
    rw [← he₀1]; exact (hTr e₀ he₀).2.2.1
  have hroute_conn : ∀ u ∈ Elig,
      IsConnected ((⋃ p ∈ consecPairs (γ u), (Tr p).trace) ∪ {latPt s u₀}) ∧
        latPt s u ∈ (⋃ p ∈ consecPairs (γ u), (Tr p).trace) ∪ {latPt s u₀} := by
    intro u hu
    obtain ⟨hhead, hlast, hgood, -⟩ := hγ u hu
    apply route_union_connected (fun p => (Tr p).trace) (latPt s) (γ u) u₀ u hhead hlast
    intro p hp
    obtain ⟨-, h2, h3, h4, -⟩ := hTr p (hgood p hp)
    exact ⟨h2, h3, h4⟩
  refine ⟨G, ⟨⟨latPt s u₀, hu₀G⟩, ?_⟩, ?_, fun u hu => ?_, ?_⟩
  · apply isPreconnected_of_forall (latPt s u₀)
    intro y hy
    have hy' := hy
    rw [hGtr] at hy'
    obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.mp hy'
    obtain ⟨-, hTc, hT1, -, -⟩ := hTr p (hSgood p hp)
    rcases Finset.mem_insert.mp hp with hpe | hp'
    · have hp1 : p.1 = u₀ := by rw [hpe]; exact he₀1
      refine ⟨(Tr p).trace, fun x hx => ?_, hp1 ▸ hT1, hyp, hTc.isPreconnected⟩
      rw [hGtr]; exact mem_iUnion₂.mpr ⟨p, hp, hx⟩
    · obtain ⟨u, hu, hpu⟩ := Finset.mem_biUnion.mp hp'
      have hpu' := List.mem_toFinset.mp hpu
      obtain ⟨hrc, -⟩ := hroute_conn u hu
      have hsubp : (Tr p).trace ⊆ (⋃ q ∈ consecPairs (γ u), (Tr q).trace) ∪ {latPt s u₀} :=
        fun x hx => Or.inl (mem_iUnion₂.mpr ⟨p, hpu', hx⟩)
      refine ⟨(⋃ q ∈ consecPairs (γ u), (Tr q).trace) ∪ {latPt s u₀}, ?_, Or.inr rfl,
        hsubp hyp, hrc.isPreconnected⟩
      apply union_subset (hroutes_sub u hu)
      intro x hx; rw [mem_singleton_iff.mp hx]; exact hu₀G
  · rw [hGtr]
    exact iUnion₂_subset fun p hp => (hTr p (hSgood p hp)).1
  · obtain ⟨-, hmem⟩ := hroute_conn u hu
    rcases hmem with hmem | hmem
    · exact hroutes_sub u hu hmem
    · rw [mem_singleton_iff.mp hmem]; exact hu₀G
  · have hcard : S.card ≤ 2 * d * (2 * Box + 1) ^ d := by
      have hbox : ∀ p ∈ S, p.1 ∈ boxF (0 : Zd d) Box ∧ LAdj p.1 p.2 := by
        intro p hp
        refine ⟨?_, hgoodAdj p (hSgood p hp)⟩
        apply mem_boxF.mpr
        intro i
        simp only [Pi.zero_apply, sub_zero]
        rcases Finset.mem_insert.mp hp with hpe | hp'
        · rw [hpe, he₀1]; exact hu₀box i
        · obtain ⟨u, hu, hpu⟩ := Finset.mem_biUnion.mp hp'
          exact (hγ u hu).2.2.2 p.1 (mem_consecPairs (List.mem_toFinset.mp hpu)).1 i
      calc S.card ≤ 2 * d * (boxF (0 : Zd d) Box).card := card_adjacent_pairs_le S _ hbox
        _ = 2 * d * (2 * Box + 1) ^ d := by rw [card_boxF]
    calc G.mass w ≤ ∑ p ∈ S, (Tr p).mass w := PolygonalTrace.mass_unionFinset_le S Tr _
      _ ≤ ∑ _p ∈ S, Mw := Finset.sum_le_sum fun p hp => (hTr p (hSgood p hp)).2.2.2.2
      _ = (S.card : ℝ≥0∞) * Mw := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * d * (2 * Box + 1) ^ d : ℕ) : ℝ≥0∞) * Mw :=
          mul_le_mul' (by exact_mod_cast hcard) le_rfl

/-- The count constant of the cube-exterior fallback core. -/
def s08CubeFallbackCf (d : ℕ) (r₁ η : ℝ) : ℝ := 2 * d * (2 * (r₁ + η) + 39) ^ d

theorem s08CubeFallbackCf_nonneg (d : ℕ) {r₁ η : ℝ} (h : 0 ≤ r₁ + η) :
    0 ≤ s08CubeFallbackCf d r₁ η := by
  unfold s08CubeFallbackCf; positivity

/-- **SV-08.9 in the clipped exterior of a cube.** The fallback core at the fallback depth: connected,
inside `band ∩ orthant ∩ exterior`, with the fallback mass bound, `η/2`-dense in the test region, and every
crossing arm of the test region attached at relative cost `(17√d)/(r₁-r₀) · 2^{-bL}`. -/
theorem s08_cubeExt_fallback_branch (hd : 3 ≤ d) {clipped : Finset (Fin d)} {sg : Fin d → ℤ}
    (hsg : IsSignVec clipped sg) (hPC : S08CubeExtPathConnected d) {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀)
    (hr : r₀ < r₁) (hη : 0 < η) (hηr : η ≤ r₀) {ξ b : ℝ} (hξ : 0 < ξ) (_hb : 0 ≤ b) (J₀ : ℕ)
    (hJ₀η : rscale J₀ ≤ η / 128) (B : ℕ → ℝ) (hB : ∀ n, 0 < B n)
    {z' : Space d} {ρ' : ℝ} (hcfg : S08CubeFaceConfig (r₁ + η) z' ρ')
    (hne : (s08TestBand (d := d) r₀ r₁ ∩ s08Orthant clipped sg ∩
      s08CubeExterior z' (ρ' + η)).Nonempty)
    (N L : ℕ) (φ : C(Space d, ℝ)) :
    ∃ G : PolygonalTrace (Space d), IsConnected G.trace ∧
      G.trace ⊆ s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg ∩ s08CubeExterior z' ρ' ∧
      G.mass (fun z => ENNReal.ofReal (Real.exp (ξ * φ z))) ≤ ENNReal.ofReal (B N) *
        ENNReal.ofReal (s08FallbackBudget (s08CubeFallbackCf d r₁ η) B d N L J₀ b ξ
          (sSup (φ '' cbox 0 (r₁ + η))) (sInf (φ '' cbox 0 (r₁ + η)))) ∧
      (∀ x ∈ s08TestBand (d := d) r₀ r₁ ∩ s08Orthant clipped sg ∩ s08CubeExterior z' (ρ' + η),
        ∃ y ∈ G.trace, y ∈ cbox x (η / 2)) ∧
      ∀ D : ExtMetric (Space d),
      (∀ (W : Set (Space d)) (x y : Space d) (hx : x ∈ W) (hy : y ∈ W),
        D.internal W (⟨x, hx⟩, ⟨y, hy⟩) ≤ weightedDistanceIn ξ φ W x y) →
      (∀ x y, ENNReal.ofReal (HigherDimLQGMetric.DGZ.lfppMetric ξ φ x y) ≤ D (x, y)) →
      ∀ Parm : ℝ → Space d, D.IsCurve Parm 0 1 →
        MapsTo Parm (Icc 0 1) (s08TestBand r₀ r₁ ∩ s08Orthant clipped sg ∩
          s08CubeExterior z' (ρ' + η)) →
        (∀ i, |Parm 0 i| ≤ r₀) → (∃ i, r₁ ≤ |Parm 1 i|) →
        D.internalSetDist (s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg ∩
            s08CubeExterior z' ρ')
            {y | ∃ s ∈ Icc (0 : ℝ) 1, (y : Space d) = Parm s} {y | (y : Space d) ∈ G.trace} ≤
          ENNReal.ofReal (Real.sqrt d * 17 / (r₁ - r₀) * Real.exp (-(b * L) * Real.log 2)) *
            D.len Parm 0 1 := by
  classical
  set Ω₀ : Set (Space d) := cbox 0 (r₁ + η) with hΩ₀
  have hΩc : IsCompact Ω₀ := isCompact_cbox _ _
  set S := sSup (φ '' Ω₀) with hS
  set I := sInf (φ '' Ω₀) with hI
  have hbdd := (hΩc.image φ.continuous).bddAbove
  have hbddb := (hΩc.image φ.continuous).bddBelow
  have hle_S : ∀ x ∈ Ω₀, φ x ≤ S := fun x hx => le_csSup hbdd (mem_image_of_mem _ hx)
  have hI_le : ∀ x ∈ Ω₀, I ≤ φ x := fun x hx => csInf_le hbddb (mem_image_of_mem _ hx)
  set J := armFallbackDepth N L J₀ b ξ S I with hJ
  set h := rscale J with hhdef
  have hh : 0 < h := rscale_pos J
  have hJJ₀ : J₀ ≤ J := by rw [hJ]; unfold armFallbackDepth; omega
  have hhJ₀ : h ≤ rscale J₀ := rscale_le_of_le hJJ₀
  have hh1 : h ≤ 1 := by rw [hhdef]; unfold rscale; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hhη : h ≤ η / 128 := hhJ₀.trans hJ₀η
  -- the regions
  set U : Set (Space d) := s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg ∩
    s08CubeExterior z' ρ' with hU
  set TR : Set (Space d) := s08TestBand (d := d) r₀ r₁ ∩ s08Orthant clipped sg ∩
    s08CubeExterior z' (ρ' + η) with hTR
  set Vc : Set (Space d) := s08Band (r₀ - η / 2) (r₁ + η / 2) ∩ s08OrthantOpen clipped sg (η / 16) ∩
    (cbox z' (ρ' + η / 2))ᶜ with hVc
  have hUΩ : U ⊆ Ω₀ := fun x hx => s08Band_subset_cbox _ _ hx.1.1
  -- eligible sites
  let fold := inwardFold clipped sg (orthB sg)
  let uOf : Space d → Zd d := fun p => fold (armCellIndex J p)
  have huOf_in : ∀ p, uOf p ∈ inwardRegion clipped sg (orthB sg) := fun p => inwardFold_mem hsg _
  have huOf_near : ∀ p ∈ TR, latPt h (uOf p) ∈ cbox p (17 * h) := by
    intro p hp
    have hc := mem_cbox_cellCorner J p
    have hc' : latPt h (armCellIndex J p) ∈ cbox p (1 * h) := fun i => by
      rw [abs_sub_comm, one_mul]; exact hc i
    have := latPt_fold_near hsg hh hp.1.2 hc'
    intro i; have := this i; linarith
  have huOf_V : ∀ p ∈ TR, latPt h (uOf p) ∈ Vc := by
    intro p hp
    have hn := huOf_near p hp
    refine ⟨⟨cbox_subset_s08Band (by linarith) hp.1.1 hn, s08Orthant_subset_open clipped sg
      (by positivity) (latPt_mem_orthant hsg hh (huOf_in p))⟩, ?_⟩
    exact cbox_subset_compl_cbox_of_mem (a := η / 2) hp.2 (by linarith) hn
  obtain ⟨p₀, hp₀⟩ := hne
  set R : ℝ := r₁ + η / 2 with hR
  have hVo : IsOpen Vc := ((isOpen_s08Band _ _).inter (isOpen_s08OrthantOpen _ _ _)).inter
    (HigherDimLFPP.DGZ.isClosed_cbox _ _).isOpen_compl
  have hVpc : IsPathConnected Vc := hPC (r₀ - η / 2) (r₁ + η / 2) (η / 16) clipped sg z'
    (ρ' + η / 2) (by linarith) (by linarith) (by positivity) hsg
    (hcfg.mono (by linarith) (by linarith)) ⟨_, huOf_V p₀ hp₀⟩
  have hVR : Vc ⊆ cbox 0 R := fun x hx => s08Band_subset_cbox _ _ hx.1.1
  let Cm : Finset (Zd d) := (s08Cells r₁ J).filter (fun z => ∃ p ∈ TR, armCellIndex J p = z)
  let Elig : Finset (Zd d) := Cm.image fold
  have hEligP : ∀ u ∈ Elig, ∃ p ∈ TR, u = uOf p := by
    intro u hu
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨-, p, hp, rfl⟩ := Finset.mem_filter.mp hz
    exact ⟨p, hp, rfl⟩
  have huOf_mem : ∀ p ∈ TR, uOf p ∈ Elig := fun p hp =>
    Finset.mem_image.mpr ⟨armCellIndex J p, Finset.mem_filter.mpr
      ⟨armCellIndex_mem_s08Cells J hp.1.1.1, p, hp, rfl⟩, rfl⟩
  set u₀ := uOf p₀ with hu₀
  set Box : ℕ := ⌈R / h + 2⌉₊ + 16 with hBox
  -- good edges, realized by straight lattice segments
  let good : Zd d × Zd d → Prop := fun q => LAdj q.1 q.2 ∧ obox (latPt h q.1) (2 * h) ⊆ U
  let Tr : Zd d × Zd d → PolygonalTrace (Space d) := fun q =>
    segmentTrace (latPt h q.1) (latPt h q.2)
  have hTr : ∀ q, good q → (Tr q).trace ⊆ U ∧ IsConnected (Tr q).trace ∧
      latPt h q.1 ∈ (Tr q).trace ∧ latPt h q.2 ∈ (Tr q).trace ∧
      (Tr q).mass (fun z => ENNReal.ofReal (Real.exp (ξ * φ z))) ≤
        ENNReal.ofReal (Real.exp (ξ * S) * h) := by
    rintro q ⟨hadj, hbox⟩
    have hne' : latPt h q.1 ≠ latPt h q.2 := fun he => hadj.ne (by
      have := fbPt_injective (0 : Space d) hh (by simpa [fbPt] using he); exact this)
    have htr : (Tr q).trace = segment ℝ (latPt h q.1) (latPt h q.2) :=
      segmentTrace_trace_of_ne hne'
    have hnear : ∀ i, |latPt h q.2 i - latPt h q.1 i| ≤ h := by
      intro i
      have h0 : |((q.1 i : ℤ) : ℝ) - ((q.2 i : ℤ) : ℝ)| ≤ 1 := by
        have h00 := hadj.withinInf i
        have : ((|q.1 i - q.2 i| : ℤ) : ℝ) ≤ 1 := by exact_mod_cast h00
        push_cast at this; exact this
      rw [HigherDimLFPP.DGZ.latPt_apply, HigherDimLFPP.DGZ.latPt_apply,
        show h * ((q.2 i : ℤ) : ℝ) - h * ((q.1 i : ℤ) : ℝ) =
          h * (((q.2 i : ℤ) : ℝ) - ((q.1 i : ℤ) : ℝ)) by ring, abs_mul, abs_of_pos hh,
        abs_sub_comm]
      exact mul_le_of_le_one_right hh.le h0
    have hseg : segment ℝ (latPt h q.1) (latPt h q.2) ⊆ obox (latPt h q.1) (2 * h) :=
      (HigherDimLFPP.DGZ.convex_obox _ _).segment_subset
        (HigherDimLFPP.DGZ.mem_obox_self _ (by positivity))
        (fun i => by have := hnear i; linarith)
    refine ⟨htr ▸ hseg.trans hbox, ?_, ?_, ?_, ?_⟩
    · rw [htr]; exact (convex_segment _ _).isConnected ⟨_, left_mem_segment ℝ _ _⟩
    · rw [htr]; exact left_mem_segment ℝ _ _
    · rw [htr]; exact right_mem_segment ℝ _ _
    · refine (segmentTrace_mass_le_exp φ _ _ (M := ξ * S) (fun z hz =>
        mul_le_mul_of_nonneg_left (hle_S z (hUΩ (hbox (hseg hz)))) hξ.le)).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have hnorm : ‖latPt h q.2 - latPt h q.1‖ ≤ h := by
        have := dist_fbPt_le_of_lAdj (0 : Space d) hh.le hadj
        simp only [fbPt, zero_add] at this
        rw [dist_comm, dist_eq_norm] at this
        exact this
      exact mul_le_mul_of_nonneg_left hnorm (Real.exp_pos _).le
  -- the anchor edge
  let i₀ : Fin d := ⟨0, by omega⟩
  let e₀ : Zd d × Zd d := (u₀, u₀ + Pi.single i₀ 1)
  have hu₀near := huOf_near p₀ hp₀
  have he₀ : good e₀ := by
    refine ⟨lAdj_add_single u₀ i₀, fun y hy => ?_⟩
    have hyc : y ∈ cbox p₀ (19 * h) := fun i => by
      have h1 := (hy i).le
      have h2 := hu₀near i
      have h3 := abs_sub_le (y i) (latPt h u₀ i) (p₀ i)
      linarith
    refine ⟨⟨cbox_subset_s08Band (r := 19 * h) (by linarith) hp₀.1.1 hyc,
      obox_subset_orthant hsg hh (huOf_in p₀) hy⟩, ?_⟩
    exact cbox_subset_s08CubeExterior hp₀.2 (fun i => (hyc i).trans (by linarith))
  have hboxV : ∀ v : Zd d, latPt h v ∈ Vc → ∀ i, |v i| ≤ (Box : ℤ) := by
    intro v hv i
    have hwR : |latPt h v i| ≤ R := by simpa using hVR hv i
    rw [HigherDimLFPP.DGZ.latPt_apply, abs_mul, abs_of_pos hh] at hwR
    have : |((v i : ℤ) : ℝ)| ≤ R / h + 2 := by
      rw [div_add' _ _ _ hh.ne', le_div_iff₀ hh]; nlinarith
    have hc := this.trans (Nat.le_ceil (R / h + 2))
    have hvi : |v i| ≤ (⌈R / h + 2⌉₊ : ℤ) := by exact_mod_cast hc
    rw [hBox]; push_cast; linarith
  -- routes for the all-open configuration, folded into the orthant
  have hroute : ∀ u ∈ Elig, ∃ γ : List (Zd d), γ.head? = some u₀ ∧ γ.getLast? = some u ∧
      (∀ q ∈ consecPairs γ, good q) ∧ ∀ z ∈ γ, ∀ i, |z i| ≤ (Box : ℤ) := by
    intro u hu
    obtain ⟨p, hp, rfl⟩ := hEligP u hu
    obtain ⟨γ₀, -, hch, hhead, hlast, -, hmem⟩ := macroscopic_good_core_route hd
      (Good := univ) (by simp) (D := 0) (smallClusters_univ 0) hh hVo hVR (U := univ)
      (fun _ _ => subset_univ _) (mem_infCluster_univ (by omega) u₀)
      (mem_infCluster_univ (by omega) (uOf p))
      (hVpc.joinedIn _ (huOf_V p₀ hp₀) _ (huOf_V p hp))
    cases γ₀ with
    | nil => simp at hhead
    | cons y₀ tl =>
      have hy₀ : y₀ = u₀ := by simpa using hhead
      obtain ⟨γ', hch', hh', hl', -, hg'⟩ := fold_route hsg (univ : Set (Zd d)) y₀ tl hch
        (fun _ _ => mem_univ _)
      have hlastu : (y₀ :: tl).getLast (List.cons_ne_nil y₀ tl) = uOf p := by
        rw [List.getLast?_eq_getLast (List.cons_ne_nil _ _)] at hlast
        exact Option.some.inj hlast
      refine ⟨γ', by rw [hh', hy₀, inwardFold_of_mem hsg (huOf_in p₀)],
        by rw [hl', hlastu, inwardFold_of_mem hsg (huOf_in p)], fun q hq => ?_, fun z hz => ?_⟩
      · obtain ⟨-, -, y, hy, hq1⟩ := hg' q.1 (mem_consecPairs hq).1
        obtain ⟨-, ⟨w, hw, hyw⟩, -⟩ := hmem y hy
        have hyw' : latPt h y ∈ obox w (2 * h) := by
          intro i; have := hyw i; simpa using this
        refine ⟨consecPairs_rel hch' q hq, ?_⟩
        rw [hq1]
        refine subset_inter ?_ (fold_obox_subset_cubeExterior hsg hh (K := 2) (by norm_num)
          (by positivity) hw.1.2 hw.2 hyw' (by linarith))
        refine (orth_fold_obox_subset hsg hh hw.1.1 hyw').trans
          (inter_subset_inter_left _ (s08Band_mono ?_ ?_)) <;> linarith
      · obtain ⟨-, -, y, hy, rfl⟩ := hg' z hz
        obtain ⟨-, ⟨w, hw, hyw⟩, -⟩ := hmem y hy
        intro i
        have hf := (abs_fold_sub_abs_le hsg y i).1
        have hwR : |w i| ≤ R := by simpa using hVR hw i
        have h1 := hyw i
        rw [HigherDimLFPP.DGZ.latPt_apply] at h1
        have h2 := abs_sub_abs_le_abs_sub (h * ((y i : ℤ) : ℝ)) (w i)
        rw [abs_mul, abs_of_pos hh] at h2
        have h3 : h * |((y i : ℤ) : ℝ)| ≤ R + 2 * h := by
          have : |h * ((y i : ℤ) : ℝ) - w i| < 2 * h := by simpa using h1
          linarith
        have : |((y i : ℤ) : ℝ)| ≤ R / h + 2 := by
          rw [div_add' _ _ _ hh.ne', le_div_iff₀ hh]; linarith
        have hc := this.trans (Nat.le_ceil (R / h + 2))
        have hyi : |y i| ≤ (⌈R / h + 2⌉₊ : ℤ) := by exact_mod_cast hc
        rw [hBox]; push_cast; linarith
  choose! γ hγ using hroute
  obtain ⟨G, hGc, hGU, hGelig, hGmass⟩ := s08_core_of_routes (s := h) (U := U) (Box := Box)
    good Tr (fun z => ENNReal.ofReal (Real.exp (ξ * φ z))) _ hTr (fun q hq => hq.1) Elig
    (huOf_mem p₀ hp₀) e₀ he₀ rfl (hboxV u₀ (huOf_V p₀ hp₀)) γ hγ
  refine ⟨G, hGc, hGU, ?_, fun x hx => ⟨_, hGelig _ (huOf_mem x hx), fun i => ?_⟩, ?_⟩
  · -- the mass is at most `B_N F_{N,L}`
    refine hGmass.trans ?_
    have hBoxle : 2 * (Box : ℝ) + 1 ≤ (2 * (r₁ + η) + 39) / h := by
      have hc : (⌈R / h + 2⌉₊ : ℝ) < R / h + 2 + 1 :=
        Nat.ceil_lt_add_one (by have : 0 ≤ R / h := div_nonneg (by linarith) hh.le; linarith)
      have hB' : (Box : ℝ) = (⌈R / h + 2⌉₊ : ℝ) + 16 := by rw [hBox]; push_cast; ring
      rw [hB', le_div_iff₀ hh]
      have e : (R / h) * h = R := div_mul_cancel₀ R hh.ne'
      nlinarith
    have hpow : (2 * (Box : ℝ) + 1) ^ d * h ≤
        (2 * (r₁ + η) + 39) ^ d * (2 : ℝ) ^ ((d - 1) * J) := by
      calc (2 * (Box : ℝ) + 1) ^ d * h ≤ ((2 * (r₁ + η) + 39) / h) ^ d * h := by gcongr
        _ = (2 * (r₁ + η) + 39) ^ d * (h⁻¹) ^ (d - 1) := by
          rw [div_pow, div_eq_mul_inv, mul_assoc, ← inv_pow]
          congr 1
          have hd1 : d = (d - 1) + 1 := by omega
          conv_lhs => rw [hd1]
          rw [pow_succ, mul_assoc, inv_mul_cancel₀ hh.ne', mul_one]
        _ = (2 * (r₁ + η) + 39) ^ d * (2 : ℝ) ^ ((d - 1) * J) := by
          congr 1
          rw [hhdef]; unfold rscale
          rw [show ((2 : ℝ)⁻¹ ^ J)⁻¹ = 2 ^ J by rw [inv_pow, inv_inv], ← pow_mul, mul_comm]
    have hB0 := hB N
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul hB0.le]
    apply ENNReal.ofReal_le_ofReal
    unfold s08FallbackBudget s08CubeFallbackCf
    rw [← hJ]
    push_cast
    have hBinv : B N * (B N)⁻¹ = 1 := mul_inv_cancel₀ hB0.ne'
    calc 2 * (d : ℝ) * (2 * (Box : ℝ) + 1) ^ d * (Real.exp (ξ * S) * h)
        = 2 * d * ((2 * (Box : ℝ) + 1) ^ d * h) * Real.exp (ξ * S) := by ring
      _ ≤ 2 * d * ((2 * (r₁ + η) + 39) ^ d * (2 : ℝ) ^ ((d - 1) * J)) * Real.exp (ξ * S) := by
          gcongr
      _ = B N * (2 * d * (2 * (r₁ + η) + 39) ^ d * (B N)⁻¹ * (2 : ℝ) ^ ((d - 1) * J) *
          Real.exp (ξ * S)) := by
          rw [show B N * (2 * d * (2 * (r₁ + η) + 39) ^ d * (B N)⁻¹ * (2 : ℝ) ^ ((d - 1) * J) *
            Real.exp (ξ * S)) = (B N * (B N)⁻¹) * (2 * d * (2 * (r₁ + η) + 39) ^ d *
            (2 : ℝ) ^ ((d - 1) * J) * Real.exp (ξ * S)) by ring, hBinv]
          ring
  · -- density
    have := huOf_near x hx i
    linarith
  · -- every arm attaches at relative cost `C 2^{-bL}`
    intro D hDup hDlow Parm hcurve hband hstart hend
    have hp : Parm 0 ∈ TR := hband ⟨le_rfl, zero_le_one⟩
    set v := latPt h (uOf (Parm 0)) with hv
    have hvG : v ∈ G.trace := hGelig _ (huOf_mem _ hp)
    have hvC : v ∈ cbox (Parm 0) (17 * h) := huOf_near _ hp
    have hpO : Parm 0 ∈ obox (Parm 0) (18 * h) :=
      HigherDimLFPP.DGZ.mem_obox_self _ (by positivity)
    have hvO : v ∈ obox (Parm 0) (18 * h) := fun i => by have := hvC i; linarith
    set V' : Set (Space d) := obox (Parm 0) (18 * h) ∩ s08Orthant clipped sg with hV'
    have hV'c : Convex ℝ V' :=
      (HigherDimLFPP.DGZ.convex_obox _ _).inter (convex_s08Orthant clipped sg)
    have hpV' : Parm 0 ∈ V' := ⟨hpO, hp.1.2⟩
    have hvV' : v ∈ V' := ⟨hvO, (hGU hvG).1.2⟩
    have hV'V : V' ⊆ U := fun y hy =>
      ⟨⟨cbox_subset_s08Band (r := 18 * h) (by linarith) hp.1.1 (fun i => (hy.1 i).le), hy.2⟩,
        cbox_subset_s08CubeExterior hp.2 (fun i => (hy.1 i).le.trans (by linarith))⟩
    have hV'Ω : V' ⊆ Ω₀ := fun y hy => hUΩ (hV'V hy)
    -- the cost of the straight attachment
    have hcost : D.internalSetDist U
        {y | ∃ s ∈ Icc (0 : ℝ) 1, (y : Space d) = Parm s}
        {y | (y : Space d) ∈ G.trace} ≤
        ENNReal.ofReal (Real.sqrt d * 17 * h * Real.exp (ξ * S)) := by
      have h1 := D.internalSetDist_le U
        (K₁ := {y | ∃ s ∈ Icc (0 : ℝ) 1, (y : Space d) = Parm s})
        (K₂ := {y | (y : Space d) ∈ G.trace})
        (x := ⟨Parm 0, hV'V hpV'⟩) (y := ⟨v, hGU hvG⟩) ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩ hvG
      have h2 := D.internal_anti hV'V ⟨Parm 0, hpV'⟩ ⟨v, hvV'⟩
      have h3 := hDup V' (Parm 0) v hpV' hvV'
      have h4 : weightedDistanceIn ξ φ V' (Parm 0) v ≤
          ENNReal.ofReal (Real.exp (ξ * S) * ‖v - Parm 0‖) := by
        rw [weightedDistanceIn_eq_ofReal ξ φ.continuous (PcwJoined.of_convex hV'c hpV' hvV')]
        exact ENNReal.ofReal_le_ofReal (HigherDimLQGMetric.DGZ.lfppDistOn_le_exp_mul_norm_of_convex
          φ.continuous hV'c hpV' hvV'
          (fun z hz => mul_le_mul_of_nonneg_left (hle_S z (hV'Ω hz)) hξ.le))
      have h5 : ‖v - Parm 0‖ ≤ Real.sqrt d * (17 * h) :=
        HigherDimLQGMetric.DGZ.norm_sub_le_of_forall_abs_le hvC
      refine h1.trans (h2.trans (h3.trans (h4.trans (ENNReal.ofReal_le_ofReal ?_))))
      calc Real.exp (ξ * S) * ‖v - Parm 0‖ ≤ Real.exp (ξ * S) * (Real.sqrt d * (17 * h)) :=
            mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le
        _ = _ := by ring
    -- the arm length lower bound
    obtain ⟨i, hi⟩ := hend
    have hP1 : Parm 1 ∉ obox (0 : Space d) r₁ := fun hin => by
      have := hin i; simp only [PiLp.zero_apply, sub_zero] at this; linarith
    have hP0 : Parm 0 ∈ cbox (0 : Space d) r₀ := fun j => by
      simp only [PiLp.zero_apply, sub_zero]; exact hstart j
    have hlen1 := acrossDist_le_len_of_subarc D φ.continuous hDlow hr zero_le_one hP0 hP1
    have hlen2 := exp_mul_le_acrossDist (ξ := ξ) (c := (0 : Space d)) (by omega : 0 < d)
      φ.continuous hr₀.le hr
      (m := ξ * I) (fun z hz => mul_le_mul_of_nonneg_left (hI_le z (show z ∈ cbox 0 (r₁ + η) from
        fun j => by
          have := hz.1 j; simp only [PiLp.zero_apply, sub_zero] at this ⊢; linarith)) hξ.le)
    have hold : ENNReal.ofReal (Real.exp (ξ * I) * (r₁ - r₀)) ≤ D.len Parm 0 1 :=
      (ENNReal.ofReal_le_ofReal hlen2).trans hlen1
    -- combine with the mesh choice
    have hrel := fallback_attachment_le (N := N) (L := L) (J₀ := J₀) (b := b) (ξ := ξ) (S := S)
      (I := I) (C := Real.sqrt d * 17) (w := r₁ - r₀) (upper := Real.sqrt d * 17 * h *
        Real.exp (ξ * S)) (old := Real.exp (ξ * I) * (r₁ - r₀)) (by positivity)
      (by linarith) (by rw [hhdef, hJ]) (by rw [mul_comm])
    refine hcost.trans ((ENNReal.ofReal_le_ofReal hrel).trans ?_)
    rw [ENNReal.ofReal_mul (by
      have : 0 < r₁ - r₀ := by linarith
      positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) hold
    have hdiv : 0 ≤ Real.sqrt d * 17 / (r₁ - r₀) := by
      have : 0 < r₁ - r₀ := by linarith
      positivity
    apply mul_le_mul_of_nonneg_left _ hdiv
    apply Real.exp_le_exp.mpr
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have : 0 ≤ ((N : ℝ) + J₀) * Real.log 2 := by positivity
    nlinarith

end PositiveQMetric

#print axioms PositiveQMetric.mem_infCluster_univ
#print axioms PositiveQMetric.s08_core_of_routes
#print axioms PositiveQMetric.s08_cubeExt_fallback_branch
