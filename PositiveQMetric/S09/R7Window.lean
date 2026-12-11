import PositiveQMetric.S09.BridgedNetIncrement

/-!
# Round 7: the mark window only on `[left, right]`

`marked_exterior_surgery_gen` (and every consumer up to `conv_active_increment_box`) asks a touched mark's
kept core to project onto the **whole** window `(v_j − r₁, v_j + r₁)`, `j` the mark's coordinate. Its proof
uses this only for `t ∈ [left, right]` (to keep `covers`). At a target face perpendicular to `j` the whole
window leaves the target's `j`-range while every new mark piece must stay in the target, so the hypothesis
is unsatisfiable there; on `[left, right]` it is vacuous (the interval stays `3/4` of the half side away
from those faces). This file restates the two lowest links with the refined window
`Ioo (v_j − r₁) (v_j + r₁) ∩ Icc left right ⊆ coord '' Kc'`:

* `marked_exterior_surgery_win` (copy of `marked_exterior_surgery_gen`, one line of the proof changed);
* `network_refresh_log_increment_win` (copy of `network_refresh_log_increment_gen`).

The original hypothesis implies the refined one (`subset_trans inter_subset_left`).
-/

noncomputable section

open Set MeasureTheory Topology
open HigherDimLFPP.DGZ
open scoped ENNReal NNReal

namespace PositiveQMetric

/-- **SV-09.8 from surgery outputs, refined window** (copy of `marked_exterior_surgery_gen` whose mark
window is only asked on `[left, right]`: `Ioo (v_j - r₁) (v_j + r₁) ∩ Icc left right ⊆ coord '' Kc'`).
Original docstring: **SV-09.8 from surgery outputs.** Exterior-preserving surgery of an actual marked network, given one
`SurgeryOut` for the graph (new material in `A ⊆ ambient`, disjoint from `U`) and one for every mark that
enters the inner box (new material in `A' i ⊆ target i`, disjoint from `U`, with kept set `Kc' i` whose
coordinate projection contains `(v_j - r₁, v_j + r₁)`). -/
theorem marked_exterior_surgery_win {d : ℕ} {T : NetworkGeometry d}
    (G : MarkedPolygonalNetwork T) (v : Space d) {r₀ r₁ : ℝ} (hr : r₀ < r₁)
    (w : Space d → ℝ≥0∞) {U : Set (Space d)} (hU : U ⊆ obox v r₀)
    {A Kg : Set (Space d)} {Bg : ℝ≥0∞}
    (hglob : SurgeryOut G.graph v r₀ r₁ A Kg w Bg) (hA : A ⊆ T.ambient) (hAU : Disjoint A U)
    (A' Kc' : Fin 2 → Set (Space d)) (B : Fin 2 → ℝ≥0∞)
    (hmark : ∀ i, (G.mark i).trace ∩ obox v r₀ = ∅ ∨
      (SurgeryOut (G.mark i) v r₀ r₁ (A' i) (Kc' i) w (B i) ∧ A' i ⊆ T.target i ∧
        Disjoint (A' i) U ∧
        Ioo (v (T.coordinate i) - r₁) (v (T.coordinate i) + r₁) ∩ Icc (T.left i) (T.right i) ⊆
          T.coord i '' Kc' i))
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
          · obtain ⟨y, hy, hyx⟩ := hcross ⟨htI, ht⟩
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


section

variable {d : ℕ} {T : NetworkGeometry d}

/-- **One block refresh of the actual objective, from surgery outputs, refined mark window** (copy of
`network_refresh_log_increment_gen` with the window of `marked_exterior_surgery_win`). -/
theorem network_refresh_log_increment_win (G : MarkedPolygonalNetwork T)
    (w w' : NetworkDensity d) (Z Z' : Fin 2 → NetworkBarrier d) (C : Scale)
    (lam : NetworkPenaltyParameter) {ε : ℝ} (hε : 0 ≤ ε)
    (hnear : G.objective w Z C lam ≤ networkF T w Z C lam + ε)
    (v : Space d) {r₀ r₁ : ℝ} (hr : r₀ < r₁) {U : Set (Space d)} (hU : U ⊆ obox v r₀)
    (hwloc : ∀ x ∉ U, w'.val x = w.val x) (hZloc : ∀ i, ∀ x ∉ U, (Z' i).val x = (Z i).val x)
    {A Kg : Set (Space d)} {Bg : ℝ≥0∞} (hBg : Bg ≠ ⊤)
    (hglob : SurgeryOut G.graph v r₀ r₁ A Kg (fun x => ENNReal.ofReal (w.val x)) Bg)
    (hA : A ⊆ T.ambient) (hAU : Disjoint A U)
    (A' : Fin 2 → Set (Space d)) (K' : Fin 2 → PolygonalTrace (Space d)) (B : Fin 2 → ℝ≥0∞)
    (hB : ∀ i, B i ≠ ⊤)
    (hmark : ∀ i, (G.mark i).trace ∩ obox v r₀ = ∅ ∨
      (SurgeryOut (G.mark i) v r₀ r₁ (A' i) (K' i).trace (fun x => ENNReal.ofReal (w.val x)) (B i) ∧
        A' i ⊆ T.target i ∧ Disjoint (A' i) U ∧
        Ioo (v (T.coordinate i) - r₁) (v (T.coordinate i) + r₁) ∩ Icc (T.left i) (T.right i) ⊆
          T.coord i '' (K' i).trace))
    (hlong : ∀ i, 2 * r₁ ≤ T.right i - T.left i)
    (x : Fin 2 → ℝ → Space d) (Nset : Fin 2 → Set ℝ) (hN : ∀ i, volume (Nset i) = 0)
    (hx : ∀ i, ∀ t ∈ Icc (T.left i) (T.right i), t ∉ Nset i → x i t ∈ (G.mark i).trace ∧
      T.coord i (x i t) = t ∧
      ∀ y ∈ (G.mark i).trace, T.coord i y = t → (Z i).val (x i t) ≤ (Z i).val y)
    (Eset J : Fin 2 → Set ℝ)
    (hEset : ∀ i, Eset i = {t | t ∈ Icc (T.left i) (T.right i) ∧ x i t ∈ obox v r₁})
    (hEm : ∀ i, MeasurableSet (Eset i)) (hEJ : ∀ i, Eset i ⊆ J i)
    (hJ : ∀ i, MeasurableSet (J i)) (hJfin : ∀ i, volume (J i) < ⊤)
    (hJpos : ∀ i, 0 < volume.real (J i)) {δ : ℝ}
    (hJδ : ∀ i, volume.real (J i) ≤ δ * (T.right i - T.left i))
    (Zc : Fin 2 → ℝ → ℝ) (hZcm : ∀ i, Measurable (Zc i)) (hZc0 : ∀ i, ∀ t ∈ J i, 0 ≤ Zc i t)
    (Aamp : Fin 2 → ℝ) {c : ℝ} (hc : 0 < c) (hAamp : ∀ i, 1 ≤ Aamp i)
    (htail : ∀ i, ∀ u ≥ 0, volume.real {t | t ∈ J i ∧ u < Zc i t} ≤
      volume.real (J i) * min 1 (Aamp i * Real.exp (-c * u)))
    (hcrossK : ∀ i, ∀ t ∈ J i, ∃ y ∈ (K' i).trace, T.coord i y = t ∧ (Z' i).val y ≤ Zc i t) :
    ∃ dpen : Fin 2 → ℝ,
      (∀ i, 0 ≤ dpen i ∧ (volume.real (Eset i) / (T.right i - T.left i) = 0 → dpen i = 0) ∧
        (0 < volume.real (Eset i) / (T.right i - T.left i) →
          dpen i ≤ c⁻¹ * (volume.real (Eset i) / (T.right i - T.left i)) *
            ((1 + Real.log (Aamp i)) +
              Real.log (δ / (volume.real (Eset i) / (T.right i - T.left i))))) ∧
        volume.real (Eset i) / (T.right i - T.left i) ≤ δ) ∧
      max (Real.log (networkF T w' Z' C lam) - Real.log (networkF T w Z C lam)) 0 ≤
        Real.log (1 + (Bg + (B 0 + B 1)).toReal / networkF T w Z C lam) +
          lam.val * (dpen 0 + dpen 1) + Real.log (1 + ε / (2 * C.val)) := by
  set W : Space d → ℝ≥0∞ := fun x => ENNReal.ofReal (w.val x) with hW
  obtain ⟨G', hG'U, _, hMret, _, hMor, _, hmass⟩ :=
    marked_exterior_surgery_win G v hr W hU hglob hA hAU A' (fun i => (K' i).trace) B hmark hlong
  have hpen : ∀ i, ∃ dp : ℝ, G'.penalty (Z' i) i ≤ G.penalty (Z i) i + dp ∧ 0 ≤ dp ∧
      (volume.real (Eset i) / (T.right i - T.left i) = 0 → dp = 0) ∧
      (0 < volume.real (Eset i) / (T.right i - T.left i) →
        dp ≤ c⁻¹ * (volume.real (Eset i) / (T.right i - T.left i)) *
          ((1 + Real.log (Aamp i)) +
            Real.log (δ / (volume.real (Eset i) / (T.right i - T.left i))))) ∧
      volume.real (Eset i) / (T.right i - T.left i) ≤ δ := by
    intro i
    have h := mark_penalty_increment_le G G' i (Z i) (Z' i) v hr hU (hZloc i) (K' i)
      (hMret i) (hMor i) (x i) (Nset i) (hN i) (hx i) (hEset i) (hEm i) (hEJ i) (hJ i)
      (hJfin i) (hJpos i)
      (hJδ i) (Zc i) (hZcm i) (hZc0 i) hc (hAamp i) (htail i) (hcrossK i)
    exact ⟨_, h⟩
  choose dpen hdpen using hpen
  refine ⟨dpen, fun i => ⟨(hdpen i).2.1, (hdpen i).2.2.1, (hdpen i).2.2.2.1,
    (hdpen i).2.2.2.2⟩, ?_⟩
  have hmass' : G'.graph.mass (fun x => ENNReal.ofReal (w'.val x)) = G'.graph.mass W := by
    unfold PolygonalTrace.mass
    apply setLIntegral_congr_fun G'.graph.measurableSet_trace
    intro y hy
    simp only [hW]
    rw [hwloc y (fun hyU => Set.disjoint_left.mp hG'U hy hyU)]
  set X : ℝ≥0∞ := Bg + (B 0 + B 1) with hX
  have hGfin : G.graph.mass W < ⊤ := G.density_mass_lt_top w
  have hXfin : X ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hBg, ENNReal.add_ne_top.mpr ⟨hB 0, hB 1⟩⟩
  have hmassR : (G'.graph.mass (fun x => ENNReal.ofReal (w'.val x))).toReal ≤
      (G.graph.mass (fun x => ENNReal.ofReal (w.val x))).toReal + X.toReal := by
    rw [hmass', ← ENNReal.toReal_add hGfin.ne hXfin]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hGfin.ne, hXfin⟩) hmass
  exact log_network_refresh_posPart_le_nearMin G G' w w' Z Z' C lam ENNReal.toReal_nonneg
    (hdpen 0).2.1 (hdpen 1).2.1 hε hnear hmassR (hdpen 0).1 (hdpen 1).1


end


/-- The refined window is implied by the whole window. -/
theorem mark_window_refine {d : ℕ} {T : NetworkGeometry d} (i : Fin 2) {a b : ℝ} {S : Set (Space d)}
    (h : Ioo a b ⊆ T.coord i '' S) : Ioo a b ∩ Icc (T.left i) (T.right i) ⊆ T.coord i '' S :=
  inter_subset_left.trans h

end PositiveQMetric

#print axioms PositiveQMetric.marked_exterior_surgery_win
#print axioms PositiveQMetric.network_refresh_log_increment_win
#print axioms PositiveQMetric.mark_window_refine
