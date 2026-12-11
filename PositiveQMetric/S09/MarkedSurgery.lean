import PositiveQMetric.S09.Surgery

/-!
# Both marked surgeries and preserved overlaps (SV-09.8)

Blueprint step SV-09.8; paper Lemma 9.2, (9.4), PDF p. 34, text lines
1819–1838 ("Apply the surgery globally and to each marked graph ... Taking
their union preserves connectedness").

Deterministic and exact: the old network is an actual `MarkedPolygonalNetwork`
of §6 (union mass, literal interval coverage). The global graph and every
affected mark are cut at `obox v r₀` and repaired by `global_exterior_surgery`;
a mark whose local core contains a crossing of the full interval
`(v_j - r₁, v_j + r₁)` keeps covering its whole coordinate interval. The old
connected global graph meets every mark outside `obox v r₁` because the marked
interval is longer than the block (hypothesis `hlong`), so the union of the
three replacements is connected and contains both new marks. At most three cores
are paid, and each attachment family costs `coef` times the old band mass.
-/

noncomputable section

open Set MeasureTheory Topology
open HigherDimLFPP.DGZ
open scoped ENNReal

namespace PositiveQMetric

/-- Union-mass subadditivity for a trace covered by finitely many sets. -/
theorem setLIntegral_le_of_subset_union {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {w : E → ℝ≥0∞} {S S₁ S₂ : Set E} (h : S ⊆ S₁ ∪ S₂) :
    ∫⁻ x in S, w x ∂μ ≤ (∫⁻ x in S₁, w x ∂μ) + ∫⁻ x in S₂, w x ∂μ :=
  (lintegral_mono_set h).trans (lintegral_union_le _ _ _)

/-- **SV-09.8.** Exterior-preserving surgery of an actual marked network.
`K, A` are the global core and working region of Proposition 8.2; each mark
`i` is either untouched by the inner box or has a local core `K' i` in a working
region `A' i` inside its target cube whose coordinate projection contains the
full interval `(v_j - r₁, v_j + r₁)` (the prescribed crossing of Prop. 8.2). -/
theorem marked_exterior_surgery {d : ℕ} {T : NetworkGeometry d}
    (G : MarkedPolygonalNetwork T) (v : Space d) {r₀ r₁ : ℝ} (hr : r₀ < r₁)
    (w : Space d → ℝ≥0∞) {coef : ℝ≥0∞} {U : Set (Space d)} (hU : U ⊆ obox v r₀)
    {A : Set (Space d)} {K : PolygonalTrace (Space d)}
    (hglob : CoreAttaches w v r₀ r₁ A K coef) (hA : A ⊆ T.ambient) (hAU : Disjoint A U)
    (A' : Fin 2 → Set (Space d)) (K' : Fin 2 → PolygonalTrace (Space d))
    (hmark : ∀ i, (G.mark i).trace ∩ obox v r₀ = ∅ ∨
      (CoreAttaches w v r₀ r₁ (A' i) (K' i) coef ∧ A' i ⊆ T.target i ∧ Disjoint (A' i) U ∧
        Ioo (v (T.coordinate i) - r₁) (v (T.coordinate i) + r₁) ⊆
          T.coord i '' (K' i).trace))
    (hlong : ∀ i, 2 * r₁ ≤ T.right i - T.left i) :
    ∃ G' : MarkedPolygonalNetwork T,
      Disjoint G'.graph.trace U ∧
      G.graph.trace \ obox v r₁ ⊆ G'.graph.trace ∧
      (∀ i, (G.mark i).trace \ obox v r₁ ⊆ (G'.mark i).trace) ∧
      (∀ i, (G'.mark i).trace ⊆ (G.mark i).trace ∪ A' i) ∧
      (∀ i, ((G.mark i).trace ∩ obox v r₀ = ∅ ∧ (G'.mark i).trace = (G.mark i).trace) ∨
        (K' i).trace ⊆ (G'.mark i).trace) ∧
      G'.graph.mass w ≤ G.graph.mass w + (K.mass w + (K' 0).mass w + (K' 1).mass w) +
        3 * (coef * ∫⁻ x in G.graph.trace ∩ (cbox v r₁ \ obox v r₀), w x
          ∂(Measure.hausdorffMeasure 1)) := by
  classical
  set band := cbox v r₁ \ obox v r₀ with hband
  set ℓ := ∫⁻ x in G.graph.trace ∩ band, w x ∂(Measure.hausdorffMeasure 1) with hℓ
  -- global surgery
  obtain ⟨Gg, Γg, hGgc, hGgS, hGgsub, _, hΓgA, hΓgm⟩ :=
    global_exterior_surgery G.graph G.graph_connected v hr w hglob
  have hGgret : G.graph.trace \ obox v r₁ ⊆ Gg.trace :=
    global_exterior_surgery_retains hr.le hGgS
  -- mark surgeries
  have hmk : ∀ i, ∃ M Γ : PolygonalTrace (Space d),
      IsConnected M.trace ∧ (G.mark i).trace \ obox v r₁ ⊆ M.trace ∧
      M.trace ⊆ ((G.mark i).trace \ obox v r₀) ∪ (K' i).trace ∪ Γ.trace ∧
      (((G.mark i).trace ∩ obox v r₀ = ∅ ∧ M.trace = (G.mark i).trace) ∨
        (K' i).trace ⊆ M.trace) ∧
      Γ.trace ⊆ A' i ∧ M.trace ⊆ T.target i ∧ M.trace ⊆ (G.mark i).trace ∪ A' i ∧
      Icc (T.left i) (T.right i) ⊆ T.coord i '' M.trace ∧
      Γ.mass w ≤ coef * ℓ ∧ Disjoint M.trace U := by
    intro i
    rcases hmark i with hno | ⟨hcore, hAt, hA'U, hcross⟩
    · have hdiff : (G.mark i).trace \ obox v r₀ = (G.mark i).trace := by
        ext y
        refine ⟨fun h => h.1, fun hy => ⟨hy, fun h => ?_⟩⟩
        have : y ∈ (G.mark i).trace ∩ obox v r₀ := ⟨hy, h⟩
        rw [hno] at this
        exact this
      refine ⟨G.mark i, PolygonalTrace.empty, G.mark_connected i, fun _ h => h.1, ?_,
        Or.inl ⟨hno, rfl⟩, ?_, G.mark_subset_target i, subset_union_left, G.covers i, ?_, ?_⟩
      · rw [hdiff]; exact subset_union_left.trans subset_union_left
      · rw [PolygonalTrace.trace_empty]; exact empty_subset _
      · simp [PolygonalTrace.mass, PolygonalTrace.trace_empty]
      · rw [Set.disjoint_left]
        intro y hy hyU
        have : y ∈ (G.mark i).trace ∩ obox v r₀ := ⟨hy, hU hyU⟩
        rw [hno] at this
        exact this
    · obtain ⟨M, Γ, hMc, hMS, hMsub, hMor, hΓA, hΓm⟩ :=
        global_exterior_surgery (G.mark i) (G.mark_connected i) v hr w hcore
      have hMret : (G.mark i).trace \ obox v r₁ ⊆ M.trace :=
        global_exterior_surgery_retains hr.le hMS
      have hMA : M.trace ⊆ (G.mark i).trace ∪ A' i := by
        intro y hy
        rcases hMsub hy with (h | h) | h
        · exact Or.inl h.1
        · exact Or.inr (hcore.2.1 h)
        · exact Or.inr (hΓA h)
      refine ⟨M, Γ, hMc, hMret, hMsub, hMor, hΓA, ?_, hMA, ?_, ?_, ?_⟩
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
      · refine hΓm.trans (mul_le_mul_right (lintegral_mono_set ?_) _)
        exact inter_subset_inter_left _ (G.mark_subset_graph i)
      · rw [Set.disjoint_left]
        intro y hy hyU
        rcases hMsub hy with (h | h) | h
        · exact h.2 (hU hyU)
        · exact Set.disjoint_left.mp hA'U (hcore.2.1 h) hyU
        · exact Set.disjoint_left.mp hA'U (hΓA h) hyU
  choose M Γ hMc hMret hMsub hMor hΓA hMT hMA hMcov hΓm hMU using hmk
  -- each new mark meets the new global graph outside the outer box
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
      rcases hGgsub hy with (h | h) | h
      · exact G.graph_subset h.1
      · exact hA (hglob.2.1 h)
      · exact hA (hΓgA h)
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
  refine ⟨G', ?_, ?_, hMret, hMA, hMor, ?_⟩
  · -- avoidance of the forbidden set
    rw [Set.disjoint_left]
    intro y hy hyU
    have hyo : y ∉ G.graph.trace \ obox v r₀ := fun h => h.2 (hU hyU)
    change y ∈ graph'.trace at hy
    rw [hgtr] at hy
    rcases hy with hy | hy | hy
    · rcases hGgsub hy with (h | h) | h
      · exact hyo h
      · exact Set.disjoint_left.mp hAU (hglob.2.1 h) hyU
      · exact Set.disjoint_left.mp hAU (hΓgA h) hyU
    · exact Set.disjoint_left.mp (hMU 0) hy hyU
    · exact Set.disjoint_left.mp (hMU 1) hy hyU
  · change G.graph.trace \ obox v r₁ ⊆ graph'.trace
    rw [hgtr]
    exact hGgret.trans subset_union_left
  · -- mass
    change graph'.mass w ≤ _
    have hcover : graph'.trace ⊆ G.graph.trace ∪ (K.trace ∪ ((K' 0).trace ∪ (K' 1).trace)) ∪
        (Γg.trace ∪ ((Γ 0).trace ∪ (Γ 1).trace)) := by
      rw [hgtr]
      have hmk' : ∀ i, (M i).trace ⊆ G.graph.trace ∪ (K' i).trace ∪ (Γ i).trace := by
        intro i y hy
        rcases hMsub i hy with (h | h) | h
        · exact Or.inl (Or.inl (G.mark_subset_graph i h.1))
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      rintro y (hy | hy | hy)
      · rcases hGgsub hy with (h | h) | h
        · exact Or.inl (Or.inl h.1)
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inr (Or.inl h)
      · rcases hmk' 0 hy with (h | h) | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inl h))
      · rcases hmk' 1 hy with (h | h) | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
        · exact Or.inr (Or.inr (Or.inr h))
    have hm := setLIntegral_le_of_subset_union (μ := Measure.hausdorffMeasure 1) (w := w) hcover
    have hm1 := setLIntegral_le_of_subset_union (μ := Measure.hausdorffMeasure 1) (w := w)
      (S := G.graph.trace ∪ (K.trace ∪ ((K' 0).trace ∪ (K' 1).trace))) Subset.rfl
    have hm2 := setLIntegral_le_of_subset_union (μ := Measure.hausdorffMeasure 1) (w := w)
      (S := K.trace ∪ ((K' 0).trace ∪ (K' 1).trace)) Subset.rfl
    have hm3 := setLIntegral_le_of_subset_union (μ := Measure.hausdorffMeasure 1) (w := w)
      (S := (K' 0).trace ∪ (K' 1).trace) Subset.rfl
    have hm4 := setLIntegral_le_of_subset_union (μ := Measure.hausdorffMeasure 1) (w := w)
      (S := Γg.trace ∪ ((Γ 0).trace ∪ (Γ 1).trace)) Subset.rfl
    have hm5 := setLIntegral_le_of_subset_union (μ := Measure.hausdorffMeasure 1) (w := w)
      (S := (Γ 0).trace ∪ (Γ 1).trace) Subset.rfl
    simp only [PolygonalTrace.mass] at hΓgm hΓm ⊢
    calc ∫⁻ x in graph'.trace, w x ∂(Measure.hausdorffMeasure 1)
        ≤ (∫⁻ x in G.graph.trace, w x ∂(Measure.hausdorffMeasure 1)) +
            ((∫⁻ x in K.trace, w x ∂(Measure.hausdorffMeasure 1)) +
              ((∫⁻ x in (K' 0).trace, w x ∂(Measure.hausdorffMeasure 1)) +
                ∫⁻ x in (K' 1).trace, w x ∂(Measure.hausdorffMeasure 1))) +
            ((∫⁻ x in Γg.trace, w x ∂(Measure.hausdorffMeasure 1)) +
              ((∫⁻ x in (Γ 0).trace, w x ∂(Measure.hausdorffMeasure 1)) +
                ∫⁻ x in (Γ 1).trace, w x ∂(Measure.hausdorffMeasure 1))) := by
          refine hm.trans (add_le_add (hm1.trans (add_le_add le_rfl
            (hm2.trans (add_le_add le_rfl hm3)))) (hm4.trans (add_le_add le_rfl hm5)))
      _ ≤ _ := by
          have hΓ := add_le_add hΓgm (add_le_add (hΓm 0) (hΓm 1))
          calc _ ≤ (∫⁻ x in G.graph.trace, w x ∂(Measure.hausdorffMeasure 1)) +
                ((∫⁻ x in K.trace, w x ∂(Measure.hausdorffMeasure 1)) +
                  ((∫⁻ x in (K' 0).trace, w x ∂(Measure.hausdorffMeasure 1)) +
                    ∫⁻ x in (K' 1).trace, w x ∂(Measure.hausdorffMeasure 1))) +
                (coef * ℓ + (coef * ℓ + coef * ℓ)) := add_le_add le_rfl hΓ
            _ = _ := by ring

end PositiveQMetric

#print axioms PositiveQMetric.marked_exterior_surgery
