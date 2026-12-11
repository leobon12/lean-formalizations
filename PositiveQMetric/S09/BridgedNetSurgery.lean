import PositiveQMetric.S09.MarkedSurgery

/-!
# SV-09.7–09.8 in net form (bridged)

Proposition 8.2 (`proposition_8_2_borel`, landed for the convolution model) does not attach each crossing
arm separately: for every **finite family** of crossing curves it gives one connected net containing the
core, meeting every curve, of mass at most `coef · Σ lengths + core budget`. Round 1's surgery consumed the
per-arm form `CoreAttaches`. This file proves the surgery from the net form.

* `NetAttaches`: the per-outcome net content of Proposition 8.2 for crossing arms of the test band
  (polygonal arms; §8's curves are their parametrizations).
* `SurgeryOut`: the output of a one-graph surgery (connected replacement, retention of the exterior parts
  that leave the outer box, new material `Nw` in the working region with mass `≤ budget`, the core kept
  whenever the inner box was entered).
* `surgeryOut_of_netAttaches`: SV-09.7 from `NetAttaches`, budget `coef · ℓ + Kmass` (`ℓ` the old mass
  in the test band).
* `surgeryOut_of_coreAttaches`: round 1's SV-09.7 in the same output form.
* `marked_exterior_surgery_gen`: SV-09.8 from `SurgeryOut` data for the graph and the touched marks.
-/

noncomputable section

open Set MeasureTheory Topology
open HigherDimLFPP.DGZ
open scoped ENNReal NNReal

namespace PositiveQMetric

/-- **Net form of Proposition 8.2's per-outcome content.** A connected core `K` in the working region
`A`; for every finite family of crossing arms of the test band `cbox v r₁ \ obox v r₀`, a connected net
in `A` containing `K`, meeting every arm, of mass at most `coef · Σ (arm masses) + Kmass`. -/
def NetAttaches {d : ℕ} (w : Space d → ℝ≥0∞) (v : Space d) (r₀ r₁ : ℝ)
    (A : Set (Space d)) (K : PolygonalTrace (Space d)) (coef Kmass : ℝ≥0∞) : Prop :=
  IsConnected K.trace ∧ K.trace ⊆ A ∧
    ∀ (k : ℕ) (P : Fin k → PolygonalTrace (Space d)), (∀ j, IsBandCrossing v r₀ r₁ (P j)) →
      ∃ N : PolygonalTrace (Space d), IsConnected N.trace ∧ K.trace ⊆ N.trace ∧ N.trace ⊆ A ∧
        (∀ j, (N.trace ∩ (P j).trace).Nonempty) ∧
        N.mass w ≤ coef * ∑ j, (P j).mass w + Kmass

/-- **Output of one exterior-preserving surgery** of a connected graph `G` at the test band
`cbox v r₁ \ obox v r₀`: a connected replacement `G'` containing every connected part of the old exterior
that leaves `obox v r₁`, made of old exterior points and new material `Nw ⊆ A` of mass `≤ budget`; `G'` is
`G` if `G` never entered `obox v r₀`, and otherwise contains `Kc`. -/
def SurgeryOut {d : ℕ} (G : PolygonalTrace (Space d)) (v : Space d) (r₀ r₁ : ℝ)
    (A Kc : Set (Space d)) (w : Space d → ℝ≥0∞) (budget : ℝ≥0∞) : Prop :=
  ∃ G' Nw : PolygonalTrace (Space d), IsConnected G'.trace ∧
    (∀ S : Set (Space d), IsPreconnected S → S ⊆ G.trace \ obox v r₀ →
      ¬ S ⊆ obox v r₁ → S ⊆ G'.trace) ∧
    G'.trace ⊆ (G.trace \ obox v r₀) ∪ Nw.trace ∧
    ((G.trace ∩ obox v r₀ = ∅ ∧ G'.trace = G.trace) ∨ Kc ⊆ G'.trace) ∧
    Nw.trace ⊆ A ∧ Nw.mass w ≤ budget

/-- Mass of an appended trace. -/
theorem s09_mass_append_le {d : ℕ} (A B : PolygonalTrace (Space d)) (w : Space d → ℝ≥0∞) :
    (A.append B).mass w ≤ A.mass w + B.mass w := by
  rw [PolygonalTrace.mass, PolygonalTrace.trace_append]
  exact lintegral_union_le w _ _

/-- Round 1's SV-09.7 (`global_exterior_surgery`) in the output form `SurgeryOut`. -/
theorem surgeryOut_of_coreAttaches {d : ℕ} (G : PolygonalTrace (Space d))
    (hG : IsConnected G.trace) (v : Space d) {r₀ r₁ : ℝ} (hr : r₀ < r₁)
    (w : Space d → ℝ≥0∞) {A : Set (Space d)} {K : PolygonalTrace (Space d)}
    {coef : ℝ≥0∞} (hcore : CoreAttaches w v r₀ r₁ A K coef) :
    SurgeryOut G v r₀ r₁ A K.trace w (K.mass w + coef *
      ∫⁻ x in G.trace ∩ (cbox v r₁ \ obox v r₀), w x ∂(Measure.hausdorffMeasure 1)) := by
  obtain ⟨G', Γ, hc, hS, hsub, hor, hΓA, hΓm⟩ := global_exterior_surgery G hG v hr w hcore
  refine ⟨G', K.append Γ, hc, hS, ?_, hor, ?_, ?_⟩
  · rw [PolygonalTrace.trace_append, ← union_assoc]; exact hsub
  · rw [PolygonalTrace.trace_append]; exact union_subset hcore.2.1 hΓA
  · exact (s09_mass_append_le K Γ w).trans (add_le_add le_rfl hΓm)

/-- **SV-09.7 in net form.** From the net content of Proposition 8.2 (`NetAttaches`), a connected
finite polygonal graph has an exterior-preserving replacement whose new material is one net, of mass at
most `coef` times the old mass in the test band plus the core budget `Kmass`. -/
theorem surgeryOut_of_netAttaches {d : ℕ} (G : PolygonalTrace (Space d))
    (hG : IsConnected G.trace) (v : Space d) {r₀ r₁ : ℝ} (hr : r₀ < r₁)
    (w : Space d → ℝ≥0∞) {A : Set (Space d)} {K : PolygonalTrace (Space d)}
    {coef Kmass : ℝ≥0∞} (hnet : NetAttaches w v r₀ r₁ A K coef Kmass) :
    SurgeryOut G v r₀ r₁ A K.trace w (coef *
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
  obtain ⟨N, hNc, hKN, hNA, hNP, hNm⟩ :=
    hnet.2.2 k (fun j => P (e.symm j)) (fun j => hcross _)
  have hNP' : ∀ c, (N.trace ∩ (P c).trace).Nonempty := by
    intro c
    have h := hNP (e c)
    simpa only [Equiv.symm_apply_apply] using h
  let G' : PolygonalTrace (Space d) := (PolygonalTrace.iUnionFamily Ctr).append N
  have hG'tr : G'.trace = (⋃ c : 𝒞, c.1) ∪ N.trace := by
    simp only [G', PolygonalTrace.trace_append, PolygonalTrace.trace_iUnionFamily, hCtr]
  obtain ⟨k₀, hk₀⟩ := hnet.1.nonempty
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
      · exact hKN hk₀
      · exact Or.inr (hKN hk₀)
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
  · rw [hG'tr]; exact hKN.trans subset_union_right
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

/-- **SV-09.8 from surgery outputs.** Exterior-preserving surgery of an actual marked network, given one
`SurgeryOut` for the graph (new material in `A ⊆ ambient`, disjoint from `U`) and one for every mark that
enters the inner box (new material in `A' i ⊆ target i`, disjoint from `U`, with kept set `Kc' i` whose
coordinate projection contains `(v_j - r₁, v_j + r₁)`). -/
theorem marked_exterior_surgery_gen {d : ℕ} {T : NetworkGeometry d}
    (G : MarkedPolygonalNetwork T) (v : Space d) {r₀ r₁ : ℝ} (hr : r₀ < r₁)
    (w : Space d → ℝ≥0∞) {U : Set (Space d)} (hU : U ⊆ obox v r₀)
    {A Kg : Set (Space d)} {Bg : ℝ≥0∞}
    (hglob : SurgeryOut G.graph v r₀ r₁ A Kg w Bg) (hA : A ⊆ T.ambient) (hAU : Disjoint A U)
    (A' Kc' : Fin 2 → Set (Space d)) (B : Fin 2 → ℝ≥0∞)
    (hmark : ∀ i, (G.mark i).trace ∩ obox v r₀ = ∅ ∨
      (SurgeryOut (G.mark i) v r₀ r₁ (A' i) (Kc' i) w (B i) ∧ A' i ⊆ T.target i ∧
        Disjoint (A' i) U ∧
        Ioo (v (T.coordinate i) - r₁) (v (T.coordinate i) + r₁) ⊆ T.coord i '' Kc' i))
    (hlong : ∀ i, 2 * r₁ ≤ T.right i - T.left i) :
    ∃ G' : MarkedPolygonalNetwork T,
      Disjoint G'.graph.trace U ∧
      G.graph.trace \ obox v r₁ ⊆ G'.graph.trace ∧
      (∀ i, (G.mark i).trace \ obox v r₁ ⊆ (G'.mark i).trace) ∧
      (∀ i, (G'.mark i).trace ⊆ (G.mark i).trace ∪ A' i) ∧
      (∀ i, ((G.mark i).trace ∩ obox v r₀ = ∅ ∧ (G'.mark i).trace = (G.mark i).trace) ∨
        Kc' i ⊆ (G'.mark i).trace) ∧
      (Kg ⊆ G'.graph.trace ∨ G.graph.trace ∩ obox v r₀ = ∅) ∧
      G'.graph.mass w ≤ G.graph.mass w + (Bg + (B 0 + B 1)) := by
  classical
  obtain ⟨Gg, Ng, hGgc, hGgS, hGgsub, hGgor, hNgA, hNgm⟩ := hglob
  have hGgret : G.graph.trace \ obox v r₁ ⊆ Gg.trace :=
    global_exterior_surgery_retains hr.le hGgS
  have hmk : ∀ i, ∃ M Nw : PolygonalTrace (Space d),
      IsConnected M.trace ∧ (G.mark i).trace \ obox v r₁ ⊆ M.trace ∧
      M.trace ⊆ ((G.mark i).trace \ obox v r₀) ∪ Nw.trace ∧
      (((G.mark i).trace ∩ obox v r₀ = ∅ ∧ M.trace = (G.mark i).trace) ∨ Kc' i ⊆ M.trace) ∧
      Nw.trace ⊆ A' i ∧ M.trace ⊆ T.target i ∧ M.trace ⊆ (G.mark i).trace ∪ A' i ∧
      Icc (T.left i) (T.right i) ⊆ T.coord i '' M.trace ∧
      Nw.mass w ≤ B i ∧ Disjoint M.trace U := by
    intro i
    rcases hmark i with hno | ⟨⟨M, Nw, hMc, hMS, hMsub, hMor, hNwA, hNwm⟩, hAt, hA'U, hcross⟩
    · have hdiff : (G.mark i).trace \ obox v r₀ = (G.mark i).trace := by
        ext y
        refine ⟨fun h => h.1, fun hy => ⟨hy, fun h => ?_⟩⟩
        have : y ∈ (G.mark i).trace ∩ obox v r₀ := ⟨hy, h⟩
        rw [hno] at this
        exact this
      refine ⟨G.mark i, PolygonalTrace.empty, G.mark_connected i, fun _ h => h.1, ?_,
        Or.inl ⟨hno, rfl⟩, ?_, G.mark_subset_target i, subset_union_left, G.covers i, ?_, ?_⟩
      · rw [hdiff]; exact subset_union_left
      · rw [PolygonalTrace.trace_empty]; exact empty_subset _
      · simp [PolygonalTrace.mass, PolygonalTrace.trace_empty]
      · rw [Set.disjoint_left]
        intro y hy hyU
        have : y ∈ (G.mark i).trace ∩ obox v r₀ := ⟨hy, hU hyU⟩
        rw [hno] at this
        exact this
    · have hMret : (G.mark i).trace \ obox v r₁ ⊆ M.trace :=
        global_exterior_surgery_retains hr.le hMS
      have hMA : M.trace ⊆ (G.mark i).trace ∪ A' i := by
        intro y hy
        rcases hMsub hy with h | h
        · exact Or.inl h.1
        · exact Or.inr (hNwA h)
      refine ⟨M, Nw, hMc, hMret, hMsub, hMor, hNwA, ?_, hMA, ?_, hNwm, ?_⟩
      · intro y hy
        rcases hMA hy with h | h
        · exact G.mark_subset_target i h
        · exact hAt h
      · intro t ht
        obtain ⟨x, hx, rfl⟩ := G.covers i ht
        by_cases hxo : x ∈ obox v r₁
        · have hxj := abs_lt.mp (hxo (T.coordinate i))
          have htI : T.coord i x ∈
              Ioo (v (T.coordinate i) - r₁) (v (T.coordinate i) + r₁) :=
            ⟨by change v (T.coordinate i) - r₁ < x (T.coordinate i); linarith [hxj.1],
              by change x (T.coordinate i) < v (T.coordinate i) + r₁; linarith [hxj.2]⟩
          rcases hMor with h | h
          · exact ⟨x, h.2 ▸ hx, rfl⟩
          · obtain ⟨y, hy, hyx⟩ := hcross htI
            exact ⟨y, h hy, hyx⟩
        · exact ⟨x, hMret ⟨hx, hxo⟩, rfl⟩
      · rw [Set.disjoint_left]
        intro y hy hyU
        rcases hMsub hy with h | h
        · exact h.2 (hU hyU)
        · exact Set.disjoint_left.mp hA'U (hNwA h) hyU
  choose M Nw hMc hMret hMsub hMor hNwA hMT hMA hMcov hNwm hMU using hmk
  have hpoint : ∀ i, ∃ x, x ∈ (G.mark i).trace \ obox v r₁ := by
    intro i
    by_contra hall
    simp only [not_exists] at hall
    have hin : ∀ t ∈ Icc (T.left i) (T.right i),
        |t - v (T.coordinate i)| < r₁ := by
      intro t ht
      obtain ⟨x, hx, rfl⟩ := G.covers i ht
      have hxo : x ∈ obox v r₁ := by
        by_contra h
        exact hall x ⟨hx, h⟩
      exact hxo (T.coordinate i)
    have h1 := abs_lt.mp (hin _ ⟨le_rfl, (T.interval_pos i).le⟩)
    have h2 := abs_lt.mp (hin _ ⟨(T.interval_pos i).le, le_rfl⟩)
    linarith [hlong i]
  let graph' : PolygonalTrace (Space d) := Gg.append ((M 0).append (M 1))
  have hgtr : graph'.trace = Gg.trace ∪ ((M 0).trace ∪ (M 1).trace) := by
    simp only [graph', PolygonalTrace.trace_append]
  have hmeetM : ∀ i, (Gg.trace ∩ (M i).trace).Nonempty := by
    intro i
    obtain ⟨x, hx⟩ := hpoint i
    exact ⟨x, hGgret ⟨G.mark_subset_graph i hx.1, hx.2⟩, hMret i hx⟩
  have hconn : IsConnected graph'.trace := by
    rw [hgtr]
    have h0 : IsConnected (Gg.trace ∪ (M 0).trace) :=
      hGgc.union (hmeetM 0) (hMc 0)
    have h1 : IsConnected ((Gg.trace ∪ (M 0).trace) ∪ (M 1).trace) :=
      h0.union ⟨_, Or.inl (hmeetM 1).some_mem.1, (hmeetM 1).some_mem.2⟩ (hMc 1)
    simpa only [union_assoc] using h1
  have hamb : graph'.trace ⊆ T.ambient := by
    rw [hgtr]
    refine union_subset ?_ (union_subset ?_ ?_)
    · intro y hy
      rcases hGgsub hy with h | h
      · exact G.graph_subset h.1
      · exact hA (hNgA h)
    · exact (hMT 0).trans (T.target_subset 0)
    · exact (hMT 1).trans (T.target_subset 1)
  let G' : MarkedPolygonalNetwork T :=
    { graph := graph'
      graph_connected := hconn
      graph_subset := hamb
      mark := M
      mark_connected := hMc
      mark_subset_graph := by
        intro i
        rw [hgtr]
        fin_cases i
        · exact subset_union_left.trans subset_union_right
        · exact subset_union_right.trans subset_union_right
      mark_subset_target := hMT
      covers := hMcov }
  refine ⟨G', ?_, ?_, hMret, hMA, hMor, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro y hy hyU
    have hyo : y ∉ G.graph.trace \ obox v r₀ := fun h => h.2 (hU hyU)
    change y ∈ graph'.trace at hy
    rw [hgtr] at hy
    rcases hy with hy | hy | hy
    · rcases hGgsub hy with h | h
      · exact hyo h
      · exact Set.disjoint_left.mp hAU (hNgA h) hyU
    · exact Set.disjoint_left.mp (hMU 0) hy hyU
    · exact Set.disjoint_left.mp (hMU 1) hy hyU
  · change G.graph.trace \ obox v r₁ ⊆ graph'.trace
    rw [hgtr]
    exact hGgret.trans subset_union_left
  · rcases hGgor with h | h
    · exact Or.inr h.1
    · left
      change Kg ⊆ graph'.trace
      rw [hgtr]
      exact h.trans subset_union_left
  · change graph'.mass w ≤ _
    have hcover : graph'.trace ⊆ G.graph.trace ∪ (Ng.trace ∪ ((Nw 0).trace ∪ (Nw 1).trace)) := by
      rw [hgtr]
      have hmk' : ∀ i, (M i).trace ⊆ G.graph.trace ∪ (Nw i).trace := by
        intro i y hy
        rcases hMsub i hy with h | h
        · exact Or.inl (G.mark_subset_graph i h.1)
        · exact Or.inr h
      rintro y (hy | hy | hy)
      · rcases hGgsub hy with h | h
        · exact Or.inl h.1
        · exact Or.inr (Or.inl h)
      · rcases hmk' 0 hy with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
      · rcases hmk' 1 hy with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr h))
    have hm := setLIntegral_le_of_subset_union (μ := Measure.hausdorffMeasure 1) (w := w) hcover
    have hm1 := setLIntegral_le_of_subset_union (μ := Measure.hausdorffMeasure 1) (w := w)
      (S := Ng.trace ∪ ((Nw 0).trace ∪ (Nw 1).trace)) Subset.rfl
    have hm2 := setLIntegral_le_of_subset_union (μ := Measure.hausdorffMeasure 1) (w := w)
      (S := (Nw 0).trace ∪ (Nw 1).trace) Subset.rfl
    simp only [PolygonalTrace.mass] at hNgm hNwm ⊢
    exact hm.trans (add_le_add le_rfl (hm1.trans (add_le_add hNgm
      (hm2.trans (add_le_add (hNwm 0) (hNwm 1))))))

end PositiveQMetric

#print axioms PositiveQMetric.surgeryOut_of_netAttaches
#print axioms PositiveQMetric.surgeryOut_of_coreAttaches
#print axioms PositiveQMetric.marked_exterior_surgery_gen
