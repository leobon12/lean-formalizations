import PositiveQMetric.S09.BridgedOrthNet
import PositiveQMetric.S08.FallbackBranch
import PositiveQMetric.S08.CoreUnion

/-!
# Pushing a §8 net off a face (bridged, item 3)

§8's clipped-orthant net (`proposition_8_2_orthant_borel_actual`) lies in the **closed** orthant, while
the network domains of §6 (`T.ambient`, `T.target i`) are **open**. At a face of an open box the two
requirements "net region `⊆` domain" and "domain near the centre `⊆` orthant" cannot both hold for the
closed orthant. This file removes the face from the net at an arbitrarily small extra cost:

* `push_net`: translating a connected polygonal net by `t • e` and joining finitely many of its points to
  their translates by segments changes its mass by at most any given `δ > 0`, for all small `t > 0`
  (continuous density; uniform continuity on a compact neighbourhood).
* `NetAttachesFree`: §8's net clause without a prescribed core (the graph surgery does not use the core).
* `netAttachesFree_of_push`: a closed-orthant net (`NetAttachesIn`) attaches arms lying in the open
  orthant by a net in the pushed region, with core budget `Kmass + δ₀` for any `δ₀ > 0`.
* `surgeryOut_of_netAttachesFree`: the global surgery from such a net (`Kc = ∅`).
-/

noncomputable section

open Set MeasureTheory Topology
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- §8's net clause for arms inside `O`, without a prescribed core. -/
def NetAttachesFree (O : Set (Space d)) (w : Space d → ℝ≥0∞) (v : Space d) (r₀ r₁ : ℝ)
    (A : Set (Space d)) (coef Kmass : ℝ≥0∞) : Prop :=
  ∀ (k : ℕ) (P : Fin k → PolygonalTrace (Space d)), (∀ j, IsBandCrossing v r₀ r₁ (P j)) →
    (∀ j, (P j).trace ⊆ O) →
    ∃ N : PolygonalTrace (Space d), IsConnected N.trace ∧ N.trace ⊆ A ∧
      (∀ j, (N.trace ∩ (P j).trace).Nonempty) ∧
      N.mass w ≤ coef * ∑ j, (P j).mass w + Kmass

theorem mem_segment_add_smul {y e z : Space d} {t : ℝ} (ht : 0 ≤ t)
    (hz : z ∈ segment ℝ y (t • e + y)) : ∃ s ∈ Icc (0 : ℝ) t, z = s • e + y := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  refine ⟨b * t, ⟨mul_nonneg hb ht, ?_⟩, ?_⟩
  · have : b ≤ 1 := by linarith
    nlinarith
  · rw [smul_add, smul_smul, show a • y + ((b * t) • e + b • y) = (b * t) • e + (a + b) • y by
      rw [add_smul]; abel, hab, one_smul]

/-- **Pushing a net by a small translation.** For a continuous density, a connected polygonal trace
`N` and finitely many points `y j ∈ N`, the translate `N + t e` together with the segments
`[y j, y j + t e]` is connected, contains `N + t e` and every `y j`, and has mass at most
`mass N + δ`, for every small `t > 0`. -/
theorem push_net {N : PolygonalTrace (Space d)} (hN : IsConnected N.trace)
    {f : Space d → ℝ} (hf : Continuous f) (e : Space d) {k : ℕ} (y : Fin k → Space d)
    (hy : ∀ j, y j ∈ N.trace) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t, 0 < t → t ≤ t₀ → ∃ N' : PolygonalTrace (Space d),
      IsConnected N'.trace ∧
      N'.trace ⊆ (fun x => t • e + x) '' N.trace ∪ ⋃ j, segment ℝ (y j) (t • e + y j) ∧
      (fun x => t • e + x) '' N.trace ⊆ N'.trace ∧ (∀ j, y j ∈ N'.trace) ∧
      N'.mass (fun x => ENNReal.ofReal (f x)) ≤
        N.mass (fun x => ENNReal.ofReal (f x)) + ENNReal.ofReal δ := by
  classical
  set S := Metric.cthickening 1 N.trace with hSdef
  have hS : IsCompact S := N.isCompact_trace.cthickening
  obtain ⟨M, hM⟩ := hS.bddAbove_image hf.continuousOn
  have hMS : ∀ x ∈ S, f x ≤ M := fun x hx => hM ⟨x, hx, rfl⟩
  have huc := hS.uniformContinuousOn_of_continuous hf.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  set H := (Measure.hausdorffMeasure 1 N.trace).toReal with hHdef
  have hH0 : 0 ≤ H := ENNReal.toReal_nonneg
  set ε₁ := δ / (2 * (H + 1)) with hε₁
  have hε₁pos : 0 < ε₁ := by positivity
  obtain ⟨δ₁, hδ₁, hδ₁c⟩ := huc ε₁ hε₁pos
  set M' := max M 0 with hM'
  have hM'0 : 0 ≤ M' := le_max_right _ _
  set ne := ‖e‖ with hne
  have hne0 : 0 ≤ ne := norm_nonneg _
  refine ⟨min (min (1 / (ne + 1)) (δ₁ / (2 * (ne + 1))))
    (δ / (2 * ((k : ℝ) + 1) * (ne + 1) * (M' + 1))), by positivity, fun t ht htle => ?_⟩
  have ht1 : t ≤ 1 / (ne + 1) := htle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht2 : t ≤ δ₁ / (2 * (ne + 1)) := htle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht3 : t ≤ δ / (2 * ((k : ℝ) + 1) * (ne + 1) * (M' + 1)) := htle.trans (min_le_right _ _)
  have hte : ‖t • e‖ = t * ne := by rw [norm_smul, Real.norm_of_nonneg ht.le]
  have hte1 : ‖t • e‖ ≤ 1 := by
    rw [hte]
    have h2 : t * (ne + 1) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at ht1
    nlinarith
  have hteδ : ‖t • e‖ < δ₁ := by
    rw [hte]
    have h2 : t * (2 * (ne + 1)) ≤ δ₁ := by rwa [le_div_iff₀ (by positivity)] at ht2
    nlinarith
  -- the pushed net
  set G := N.s09translate (t • e) with hG
  have hGtr : G.trace = (fun x => t • e + x) '' N.trace := PolygonalTrace.trace_s09translate N _
  have hGc : IsConnected G.trace := by
    rw [hGtr]; exact hN.image _ (continuous_const.add continuous_id).continuousOn
  have hv : ∀ j, t • e + y j ∈ G.trace := fun j => by rw [hGtr]; exact ⟨y j, hy j, rfl⟩
  obtain ⟨hnc, hGsub, hp⟩ := segments_network G y (fun j => t • e + y j) hGc hv
  refine ⟨_, hnc, ?_, by rw [← hGtr]; exact hGsub, hp, ?_⟩
  · rw [PolygonalTrace.trace_append, PolygonalTrace.trace_unionFinset, ← hGtr]
    refine union_subset_union subset_rfl ?_
    intro z hz
    simp only [Finset.mem_univ, iUnion_true, mem_iUnion] at hz
    obtain ⟨j, hj⟩ := hz
    exact mem_iUnion.mpr ⟨j, segmentTrace_trace_subset _ _ hj⟩
  · -- the mass
    have hwm : Measurable (fun x => ENNReal.ofReal (f x)) :=
      ENNReal.measurable_ofReal.comp hf.measurable
    refine (s09_mass_append_le _ _ _).trans ?_
    have h1 : G.mass (fun x => ENNReal.ofReal (f x)) ≤
        N.mass (fun x => ENNReal.ofReal (f x)) + ENNReal.ofReal (δ / 2) := by
      rw [hG, PolygonalTrace.mass_s09translate]
      calc ∫⁻ x in N.trace, ENNReal.ofReal (f (t • e + x)) ∂(Measure.hausdorffMeasure 1)
          ≤ ∫⁻ x in N.trace, (ENNReal.ofReal (f x) + ENNReal.ofReal ε₁)
              ∂(Measure.hausdorffMeasure 1) := by
            refine setLIntegral_mono' N.measurableSet_trace fun x hx => ?_
            have hxS : x ∈ S := Metric.self_subset_cthickening _ hx
            have hx'S : t • e + x ∈ S := Metric.mem_cthickening_of_dist_le _ x 1 _ hx (by
              rw [dist_eq_norm, add_sub_cancel_right]; exact hte1)
            have hd : dist (t • e + x) x < δ₁ := by
              rw [dist_eq_norm, add_sub_cancel_right]; exact hteδ
            have := hδ₁c _ hx'S _ hxS hd
            rw [Real.dist_eq] at this
            calc ENNReal.ofReal (f (t • e + x)) ≤ ENNReal.ofReal (f x + ε₁) :=
                  ENNReal.ofReal_le_ofReal (by linarith [(abs_lt.mp this).2])
              _ ≤ _ := ENNReal.ofReal_add_le
        _ = N.mass (fun x => ENNReal.ofReal (f x)) +
              ENNReal.ofReal ε₁ * Measure.hausdorffMeasure 1 N.trace := by
            rw [lintegral_add_right _ measurable_const, setLIntegral_const]; rfl
        _ ≤ _ := by
            gcongr
            have hHeq : Measure.hausdorffMeasure 1 N.trace = ENNReal.ofReal H :=
              (ENNReal.ofReal_toReal N.hausdorff_trace_lt_top.ne).symm
            rw [hHeq, ← ENNReal.ofReal_mul hε₁pos.le]
            apply ENNReal.ofReal_le_ofReal
            have h3 : ε₁ * (2 * (H + 1)) = δ := div_mul_cancel₀ δ (by positivity)
            nlinarith
    have h2 : (PolygonalTrace.unionFinset Finset.univ
          (fun j => segmentTrace (y j) (t • e + y j))).mass (fun x => ENNReal.ofReal (f x)) ≤
        ENNReal.ofReal (δ / 2) := by
      rw [PolygonalTrace.mass, PolygonalTrace.trace_unionFinset]
      simp only [Finset.mem_univ, iUnion_true]
      refine (lintegral_iUnion_le _ _).trans ?_
      rw [tsum_fintype]
      have hseg : ∀ j, ∫⁻ x in (segmentTrace (y j) (t • e + y j)).trace, ENNReal.ofReal (f x)
          ∂(Measure.hausdorffMeasure 1) ≤ ENNReal.ofReal (t * ne * M') := by
        intro j
        refine (segmentTrace_mass_le _ _ _).trans ?_
        rw [lintegral_hausdorff_segment _ _ hwm]
        have hb : ∀ s ∈ Icc (0 : ℝ) 1,
            ENNReal.ofReal (f (AffineMap.lineMap (y j) (t • e + y j) s)) ≤ ENNReal.ofReal M' := by
          intro s hs
          apply ENNReal.ofReal_le_ofReal
          refine (hMS _ ?_).trans (le_max_left _ _)
          apply Metric.mem_cthickening_of_dist_le _ (y j) 1 _ (hy j)
          rw [dist_lineMap_left, dist_comm, dist_eq_norm, add_sub_cancel_right, Real.norm_eq_abs,
            abs_of_nonneg hs.1]
          calc s * ‖t • e‖ ≤ 1 * 1 := mul_le_mul hs.2 hte1 (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        calc (nndist (y j) (t • e + y j) : ℝ≥0∞) *
              ∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal (f (AffineMap.lineMap (y j) (t • e + y j) s))
            ≤ (nndist (y j) (t • e + y j) : ℝ≥0∞) * ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal M' := by
              exact mul_le_mul_right (setLIntegral_mono' measurableSet_Icc hb) _
          _ = ENNReal.ofReal (t * ne) * ENNReal.ofReal M' := by
              rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one,
                ← edist_nndist, edist_dist, dist_comm, dist_eq_norm, add_sub_cancel_right, hte]
          _ = ENNReal.ofReal (t * ne * M') := (ENNReal.ofReal_mul (by positivity)).symm
      have hP : (k : ℝ) * ne * M' ≤ ((k : ℝ) + 1) * (ne + 1) * (M' + 1) := by
        gcongr <;> linarith
      have htP : t * (2 * ((k : ℝ) + 1) * (ne + 1) * (M' + 1)) ≤ δ := by
        rwa [le_div_iff₀ (by positivity)] at ht3
      calc ∑ j, ∫⁻ x in (segmentTrace (y j) (t • e + y j)).trace, ENNReal.ofReal (f x)
            ∂(Measure.hausdorffMeasure 1)
          ≤ ∑ _j : Fin k, ENNReal.ofReal (t * ne * M') := Finset.sum_le_sum fun j _ => hseg j
        _ = ENNReal.ofReal ((k : ℝ) * (t * ne * M')) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (δ / 2) := by
            apply ENNReal.ofReal_le_ofReal
            have h4 : (k : ℝ) * (t * ne * M') = t * ((k : ℝ) * ne * M') := by ring
            rw [h4]
            have h5 := mul_le_mul_of_nonneg_left hP ht.le
            nlinarith
    calc _ ≤ (N.mass (fun x => ENNReal.ofReal (f x)) + ENNReal.ofReal (δ / 2)) +
          ENNReal.ofReal (δ / 2) := add_le_add h1 h2
      _ = _ := by
          rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- **A closed-orthant net attaches open-orthant arms inside the pushed region.** If `A` is pushed into
`A'` by `t • e` for `0 < t ≤ t₁`, and points of `A ∩ Oop` stay in `A'` along `[0, t₁] e`, then
`NetAttachesIn Ocl … A K coef Kmass` gives `NetAttachesFree Oop … A' coef (Kmass + δ₀)` for every
`δ₀ > 0`. -/
theorem netAttachesFree_of_push {Ocl Oop A A' : Set (Space d)} {v : Space d} {r₀ r₁ : ℝ}
    {f : Space d → ℝ} (hf : Continuous f) {K : PolygonalTrace (Space d)} {coef Kmass : ℝ≥0∞}
    (hnet : NetAttachesIn Ocl (fun x => ENNReal.ofReal (f x)) v r₀ r₁ A K coef Kmass)
    (hOO : Oop ⊆ Ocl) (e : Space d) {t₁ : ℝ} (ht₁ : 0 < t₁)
    (hA1 : ∀ x ∈ A, ∀ t, 0 < t → t ≤ t₁ → t • e + x ∈ A')
    (hA2 : ∀ x ∈ A ∩ Oop, ∀ t, 0 ≤ t → t ≤ t₁ → t • e + x ∈ A')
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    NetAttachesFree Oop (fun x => ENNReal.ofReal (f x)) v r₀ r₁ A' coef
      (Kmass + ENNReal.ofReal δ₀) := by
  intro k P hP hPO
  obtain ⟨N, hNc, -, hNA, hNP, hNm⟩ := hnet.2.2 k P hP (fun j => (hPO j).trans hOO)
  choose y hyN hyP using hNP
  obtain ⟨t₀, ht₀, hpush⟩ := push_net hNc hf e y hyN hδ₀
  have htpos : 0 < min t₀ t₁ := lt_min ht₀ ht₁
  obtain ⟨N', hN'c, hN'tr, -, hN'y, hN'm⟩ := hpush (min t₀ t₁) htpos (min_le_left _ _)
  refine ⟨N', hN'c, fun z hz => ?_, fun j => ⟨y j, hN'y j, hyP j⟩, ?_⟩
  · rcases hN'tr hz with ⟨x, hx, rfl⟩ | hz'
    · exact hA1 x (hNA hx) _ htpos (min_le_right _ _)
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hz'
      obtain ⟨s, hs, rfl⟩ := mem_segment_add_smul htpos.le hj
      exact hA2 (y j) ⟨hNA (hyN j), hPO j (hyP j)⟩ s hs.1 (hs.2.trans (min_le_right _ _))
  · calc N'.mass _ ≤ N.mass (fun x => ENNReal.ofReal (f x)) + ENNReal.ofReal δ₀ := hN'm
      _ ≤ (coef * ∑ j, (P j).mass (fun x => ENNReal.ofReal (f x)) + Kmass) + ENNReal.ofReal δ₀ :=
          add_le_add hNm le_rfl
      _ = _ := add_assoc _ _ _

/-- **The global surgery from a core-free net** (`surgeryOut_of_netAttachesIn` with `Kc = ∅`). -/
theorem surgeryOut_of_netAttachesFree (G : PolygonalTrace (Space d))
    (hG : IsConnected G.trace) (v : Space d) {r₀ r₁ : ℝ} (hr : r₀ < r₁)
    (w : Space d → ℝ≥0∞) {A : Set (Space d)}
    {coef Kmass : ℝ≥0∞} {O : Set (Space d)} (hnet : NetAttachesFree O w v r₀ r₁ A coef Kmass)
    (hGO : G.trace ∩ (cbox v r₁ \ obox v r₀) ⊆ O) :
    SurgeryOut G v r₀ r₁ A ∅ w (coef *
      ∫⁻ x in G.trace ∩ (cbox v r₁ \ obox v r₀), w x ∂(Measure.hausdorffMeasure 1) + Kmass) := by
  classical
  by_cases hmeet : (G.trace ∩ obox v r₀).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty] at hmeet
    have hGdiff : G.trace \ obox v r₀ = G.trace := by
      ext y
      refine ⟨fun h => h.1, fun hy => ⟨hy, fun h => ?_⟩⟩
      have : y ∈ G.trace ∩ obox v r₀ := ⟨hy, h⟩
      rw [hmeet] at this
      exact this
    refine ⟨G, PolygonalTrace.empty, hG, fun S _ hS _ => hS.trans (fun _ h => h.1), ?_,
      Or.inl ⟨hmeet, rfl⟩, ?_, ?_⟩
    · rw [hGdiff]; exact subset_union_left
    · rw [PolygonalTrace.trace_empty]; exact empty_subset _
    · simp [PolygonalTrace.mass, PolygonalTrace.trace_empty]
  set Y' := G.trace \ obox v r₀ with hY'
  let 𝒞 : Set (Set (Space d)) := {C | ∃ x ∈ Y', C = connectedComponentIn Y' x ∧ ¬ C ⊆ obox v r₁}
  let piece : Fin G.edgeCount × Fin d × Bool → Set (Space d) := exteriorEdgePiece G v r₀
  have hunion : Y' = ⋃ u, piece u := (union_exteriorEdgePiece G v r₀).symm
  have hfin : 𝒞.Finite := by
    apply (finite_range (fun u => if h : (piece u).Nonempty then
      connectedComponentIn Y' h.some else ∅)).subset
    rintro C ⟨x, hx, rfl, _⟩
    have hx' : x ∈ ⋃ u, piece u := hunion ▸ hx
    obtain ⟨u, hu⟩ := mem_iUnion.mp hx'
    refine ⟨u, ?_⟩
    have hne : (piece u).Nonempty := ⟨x, hu⟩
    simp only [hne, ↓reduceDIte]
    have hsub : piece u ⊆ connectedComponentIn Y' x :=
      (convex_exteriorEdgePiece G v r₀ u).isPreconnected.subset_connectedComponentIn hu
        (hunion ▸ subset_iUnion piece u)
    exact (connectedComponentIn_eq (hsub hne.some_mem)).symm
  have : Finite 𝒞 := hfin.to_subtype
  have hdata : ∀ c : 𝒞, ∃ Ctr P : PolygonalTrace (Space d),
      Ctr.trace = c.1 ∧ P.trace ⊆ c.1 ∧ IsBandCrossing v r₀ r₁ P := by
    rintro ⟨C, x, hx, rfl, hout⟩
    exact exists_component_trace_and_arm G hG v hr hmeet hx hout
  choose Ctr P hCtr hP hcross using hdata
  have hcsub : ∀ c : 𝒞, c.1 ⊆ Y' := by
    rintro ⟨C, x, hx, rfl, _⟩
    exact connectedComponentIn_subset _ _
  have hcpre : ∀ c : 𝒞, IsPreconnected c.1 := by
    rintro ⟨C, x, hx, rfl, _⟩
    exact isPreconnected_connectedComponentIn
  have hdisj : Pairwise (Function.onFun Disjoint fun c : 𝒞 => c.1) := by
    rintro ⟨C₁, x₁, hx₁, rfl, _⟩ ⟨C₂, x₂, hx₂, rfl, _⟩ hne
    rw [Function.onFun, Set.disjoint_left]
    intro y hy₁ hy₂
    apply hne
    apply Subtype.ext
    exact (connectedComponentIn_eq hy₁).trans (connectedComponentIn_eq hy₂).symm
  -- enumerate the arms and take the net
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin 𝒞
  obtain ⟨N, hNc, hNA, hNP, hNm⟩ :=
    hnet k (fun j => P (e.symm j)) (fun j => hcross _)
      (fun j => fun y hy => hGO ⟨(hcsub _ (hP _ hy)).1, (hcross _).2.1 hy⟩)
  have hNP' : ∀ c, (N.trace ∩ (P c).trace).Nonempty := by
    intro c
    have h := hNP (e c)
    simpa only [Equiv.symm_apply_apply] using h
  let G' : PolygonalTrace (Space d) := (PolygonalTrace.iUnionFamily Ctr).append N
  have hG'tr : G'.trace = (⋃ c : 𝒞, c.1) ∪ N.trace := by
    simp only [G', PolygonalTrace.trace_append, PolygonalTrace.trace_iUnionFamily, hCtr]
  obtain ⟨k₀, hk₀⟩ := hNc.nonempty
  refine ⟨G', N, ?_, ?_, ?_, Or.inr ?_, hNA, ?_⟩
  · -- connectedness: every retained component meets the net
    let s : Option 𝒞 → Set (Space d) := fun o => match o with
      | none => N.trace
      | some c => c.1 ∪ N.trace
    have hs : G'.trace = ⋃ o, s o := by
      rw [hG'tr]
      ext y
      simp only [mem_union, mem_iUnion, Option.exists, s]
      constructor
      · rintro (⟨c, hc⟩ | hN)
        · exact Or.inr ⟨c, Or.inl hc⟩
        · exact Or.inl hN
      · rintro (hN | ⟨c, hc | hN⟩)
        · exact Or.inr hN
        · exact Or.inl ⟨c, hc⟩
        · exact Or.inr hN
    have hspre : ∀ o, IsPreconnected (s o) := by
      rintro (_ | c)
      · exact hNc.isPreconnected
      · obtain ⟨y, hyN, hyP⟩ := hNP' c
        exact (hcpre c).union' ⟨y, hP c hyP, hyN⟩ hNc.isPreconnected
    have hinter : (⋂ o, s o).Nonempty := by
      refine ⟨k₀, mem_iInter.mpr ?_⟩
      rintro (_ | c)
      · exact hk₀
      · exact Or.inr hk₀
    rw [hs]
    exact ⟨hinter.mono (iInter_subset _ none) |>.mono (subset_iUnion s none),
      isPreconnected_iUnion hinter hspre⟩
  · intro S hSpre hSsub hSout
    obtain ⟨x, hxS, hxout⟩ := not_subset.mp hSout
    have hxY : x ∈ Y' := hSsub hxS
    have hmem : connectedComponentIn Y' x ∈ 𝒞 :=
      ⟨x, hxY, rfl, fun h => hxout (h (mem_connectedComponentIn hxY))⟩
    have hSC : S ⊆ connectedComponentIn Y' x :=
      hSpre.subset_connectedComponentIn hxS hSsub
    rw [hG'tr]
    exact hSC.trans ((subset_iUnion (fun c : 𝒞 => c.1) ⟨_, hmem⟩).trans subset_union_left)
  · rw [hG'tr]
    rintro y (hy | hy)
    · obtain ⟨c, hc⟩ := mem_iUnion.mp hy
      exact Or.inl (hcsub c hc)
    · exact Or.inr hy
  · exact empty_subset _
  · -- the mass of the net
    have hPmeas : ∀ c, MeasurableSet (P c).trace := fun c => (P c).measurableSet_trace
    have hPdisj : Pairwise (Function.onFun Disjoint fun c => (P c).trace) := by
      intro c₁ c₂ hne
      exact (hdisj hne).mono (hP c₁) (hP c₂)
    have hPband : (⋃ c, (P c).trace) ⊆ G.trace ∩ (cbox v r₁ \ obox v r₀) := by
      refine iUnion_subset fun c => subset_inter ?_ (hcross c).2.1
      exact (hP c).trans ((hcsub c).trans (fun _ h => h.1))
    have : Fintype 𝒞 := Fintype.ofFinite 𝒞
    have hsum : ∑ j, (P (e.symm j)).mass w =
        ∫⁻ x in ⋃ c, (P c).trace, w x ∂(Measure.hausdorffMeasure 1) := by
      rw [lintegral_iUnion hPmeas hPdisj, tsum_fintype]
      exact Equiv.sum_comp e.symm (fun c => (P c).mass w)
    refine hNm.trans (add_le_add ?_ le_rfl)
    rw [hsum]
    exact mul_le_mul_right (lintegral_mono_set hPband) _

end PositiveQMetric

#print axioms PositiveQMetric.mem_segment_add_smul
#print axioms PositiveQMetric.push_net
#print axioms PositiveQMetric.netAttachesFree_of_push
#print axioms PositiveQMetric.surgeryOut_of_netAttachesFree
