import ParameterizedWalk.Tiling.Connected

/-!
# Boundaries of vertex sets and start selections

Blueprint W2 Corollary 3.F and W1 Remark 1.4.A: `∂A ≠ ∅` for a non-empty set `A` of vertices with cells inside
the covered open set; and the non-vacuity of start selections (ARCHITECTURE §2.5), W1 Setup 1.4(a).
-/

open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace ENNReal

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ} (T : OrthogonalTiling d)

/-- Blueprint W2 Corollary 3.F: if `A ≠ ∅` has all its cells inside the open set `D₀`, which is covered by `T`
off `X`, and `⋃_{v ∈ A} P_v` is bounded, then `∂A ≠ ∅`. (The blueprint's proof walks along a generic line from
cell to cell; here we look at the last point of the generic line in the cells of `A`.) -/
theorem vertexBoundary_nonempty (hd : 2 ≤ d) (hZ : ZeroPerimeterAtInfinity T) {D₀ : Set (Euc d)}
    (hD₀ : IsOpen D₀) (hcov : D₀ \ singularSet T ⊆ ⋃ v, (T.cell v).carrier) {A : Set T.V}
    (hne : A.Nonempty) (hA : ∀ v ∈ A, (T.cell v).carrier ⊆ D₀)
    (hb : Bornology.IsBounded (⋃ v ∈ A, (T.cell v).carrier)) : (T.vertexBoundary A).Nonempty := by
  classical
  by_contra hemp
  have hclosed : ∀ v ∈ A, ∀ w, T.adj v w → w ∈ A := fun v hv w hvw => by
    by_contra hw
    exact hemp ⟨w, hw, v, hv, hvw⟩
  obtain ⟨v₁, hv₁⟩ := hne
  have hnt : Nontrivial (Euc d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨e, he⟩ := exists_ne (0 : Euc d)
  have hepos : 0 < ‖e‖ := norm_pos_iff.mpr he
  obtain ⟨ρ, hρ, hρb⟩ := Metric.isOpen_iff.mp isOpen_interior _ (T.pos_mem_interior v₁)
  obtain ⟨h, -, hnorm, hgen⟩ := exists_generic_line hd
    (hausdorffMeasure_singularSet_union_ridgeSet_eq_zero T hd hZ) (T.pos v₁) he hρ
  let ℓ : ℝ → Euc d := fun t => T.pos v₁ + h + t • e
  have hℓc : Continuous ℓ := by fun_prop
  obtain ⟨M, hM⟩ := hb.subset_closedBall 0
  set T₀ : ℝ := (M + ‖T.pos v₁ + h‖) / ‖e‖ with hT₀
  have hbound : ∀ t, ∀ v ∈ A, ℓ t ∈ (T.cell v).carrier → t ∈ Icc (-T₀) T₀ := by
    intro t v hv ht
    have hin : ℓ t ∈ Metric.closedBall (0 : Euc d) M := hM (mem_iUnion₂.mpr ⟨v, hv, ht⟩)
    have hnorm' : ‖ℓ t‖ ≤ M := by simpa using hin
    have hsmul : ‖t • e‖ ≤ ‖ℓ t‖ + ‖T.pos v₁ + h‖ := by
      have : t • e = ℓ t - (T.pos v₁ + h) := by simp [ℓ]
      rw [this]
      exact norm_sub_le _ _
    rw [norm_smul, Real.norm_eq_abs] at hsmul
    have habs : |t| ≤ T₀ := by
      rw [hT₀, le_div_iff₀ hepos]
      linarith
    exact abs_le.mp habs
  let K : Set (Euc d) := ℓ '' Icc (-T₀) T₀
  have hK : IsCompact K := isCompact_Icc.image hℓc
  have hKX : Disjoint K (singularSet T) := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, -, rfl⟩ hX
    exact hgen t (Or.inl hX)
  have hF : (cellsMeeting T K).Finite := finite_cellsMeeting_of_isCompact T hK hKX
  let Y : Set ℝ := ⋃ v ∈ A ∩ cellsMeeting T K, ℓ ⁻¹' (T.cell v).carrier
  have hYmem : ∀ t, t ∈ Y ↔ ∃ v ∈ A, ℓ t ∈ (T.cell v).carrier := by
    intro t
    constructor
    · intro ht
      obtain ⟨v, hv, htv⟩ := mem_iUnion₂.mp ht
      exact ⟨v, hv.1, htv⟩
    · rintro ⟨v, hv, htv⟩
      exact mem_iUnion₂.mpr ⟨v, ⟨hv, ℓ t, htv, t, hbound t v hv htv, rfl⟩, htv⟩
  have hYclosed : IsClosed Y :=
    (hF.subset inter_subset_right).isClosed_biUnion fun v _ =>
      (T.cell v).compact.isClosed.preimage hℓc
  have hYsub : Y ⊆ Icc (-T₀) T₀ := fun t ht => by
    obtain ⟨v, hv, htv⟩ := (hYmem t).mp ht
    exact hbound t v hv htv
  have hYc : IsCompact Y := isCompact_Icc.of_isClosed_subset hYclosed hYsub
  have hYne : Y.Nonempty := by
    refine ⟨0, (hYmem 0).mpr ⟨v₁, hv₁, interior_subset (hρb ?_)⟩⟩
    simpa [ℓ, dist_eq_norm] using hnorm
  obtain ⟨b, hbY, hbmax⟩ := hYc.exists_isGreatest hYne
  obtain ⟨vs, hvs, hzvs⟩ := (hYmem b).mp hbY
  set z : Euc d := ℓ b with hz
  have hzD : z ∈ D₀ := hA vs hvs hzvs
  have hzX : z ∉ singularSet T := fun hX => hgen b (Or.inl hX)
  have hzR : z ∉ ridgeSet T := fun hR => hgen b (Or.inr hR)
  have hopen : IsOpen (D₀ \ singularSet T) := hD₀.sdiff (isClosed_singularSet T)
  obtain ⟨η₁, hη₁, hball₁⟩ := Metric.isOpen_iff.mp hopen z ⟨hzD, hzX⟩
  obtain ⟨η₂, hη₂, hfin₂⟩ := exists_ball_finite_of_notMem T hzX
  set η := min η₁ η₂ with hη
  have hηpos : 0 < η := lt_min hη₁ hη₂
  let W : Set T.V := cellsMeeting T (Metric.ball z η) \ {vs}
  have hWfin : W.Finite :=
    (hfin₂.subset (cellsMeeting_mono T (Metric.ball_subset_ball (min_le_right _ _)))).subset
      Set.sdiff_subset
  let C : Set (Euc d) := ⋃ w ∈ W, (T.cell w).carrier
  have hCclosed : IsClosed C := hWfin.isClosed_biUnion fun w _ => (T.cell w).compact.isClosed
  have hstep : ∀ s : ℝ, ℓ (b + s) = z + s • e := by
    intro s
    simp only [hz, ℓ, add_smul]
    abel
  have hdist : ∀ s : ℝ, 0 < s → dist (ℓ (b + s)) z = s * ‖e‖ := by
    intro s hs
    rw [hstep, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
  have hout : ∀ s : ℝ, 0 < s → ∀ v ∈ A, ℓ (b + s) ∉ (T.cell v).carrier := by
    intro s hs v hv hmem
    have := hbmax ((hYmem _).mpr ⟨v, hv, hmem⟩)
    linarith
  have hsmall : ∀ r : ℝ, 0 < r → 0 < r / (2 * ‖e‖) ∧ r / (2 * ‖e‖) * ‖e‖ < r := by
    intro r hr
    refine ⟨by positivity, ?_⟩
    field_simp
    linarith
  have hinC : ∀ s : ℝ, 0 < s → s * ‖e‖ < η → ℓ (b + s) ∈ C := by
    intro s hs hsη
    have hball : ℓ (b + s) ∈ Metric.ball z η := by rw [Metric.mem_ball, hdist s hs]; exact hsη
    have hmem := hball₁ (Metric.ball_subset_ball (min_le_left _ _) hball)
    obtain ⟨w, hw⟩ := mem_iUnion.mp (hcov hmem)
    refine mem_iUnion₂.mpr ⟨w, ⟨⟨_, hw, hball⟩, ?_⟩, hw⟩
    rintro rfl
    exact hout s hs _ hvs hw
  have hzC : z ∈ C := by
    by_contra hzC
    obtain ⟨η₃, hη₃, hball₃⟩ := Metric.isOpen_iff.mp hCclosed.isOpen_compl z hzC
    obtain ⟨hs, hs'⟩ := hsmall (min η η₃) (lt_min hηpos hη₃)
    have h1 : ℓ (b + _) ∈ C := hinC _ hs (hs'.trans_le (min_le_left _ _))
    refine hball₃ ?_ h1
    rw [Metric.mem_ball, hdist _ hs]
    exact hs'.trans_le (min_le_right _ _)
  obtain ⟨w, hwW, hzw⟩ := mem_iUnion₂.mp hzC
  have hvw : vs ≠ w := fun h => hwW.2 (by simp [h])
  obtain ⟨n, -, -, -, ρ', hρ', hha, hhb⟩ := exists_contact_halfBalls T hvw hzvs hzw hzR
  have hadj : T.adj vs w := adj_of_mem_of_notMem_ridgeSet T (by omega) hvw hzvs hzw hzR
  have hwA : w ∈ A := hclosed vs hvs w hadj
  obtain ⟨hs, hs'⟩ := hsmall ρ' hρ'
  have hxball : ℓ (b + ρ' / (2 * ‖e‖)) ∈ Metric.ball z ρ' := by
    rw [Metric.mem_ball, hdist _ hs]
    exact hs'
  by_cases hsign : ⟪n, ℓ (b + ρ' / (2 * ‖e‖)) - z⟫ ≤ 0
  · exact hout _ hs vs hvs (hha _ hxball hsign)
  · exact hout _ hs w hwA (hhb _ hxball (not_le.mp hsign).le)

/-- `CoversWithZeroPerimeter` passes to subsets. -/
theorem CoversWithZeroPerimeter.mono {T : OrthogonalTiling d} {U D : Set (Euc d)}
    (h : CoversWithZeroPerimeter T D) (hUD : U ⊆ D) : CoversWithZeroPerimeter T U :=
  ⟨(Set.sdiff_subset_sdiff_left hUD).trans h.1, h.2⟩

/-- Blueprint W2 Corollary 3.F, last sentence: `∂V[U] ≠ ∅`, if all cells of `V[U]` lie in the covered open set
`D₀ ⊇ U` and their union is bounded. -/
theorem boundaryCellsMeeting_nonempty (hd : 2 ≤ d) {U D₀ : Set (Euc d)}
    (hZ : CoversWithZeroPerimeter T D₀) (hD₀ : IsOpen D₀) (hUD : U ⊆ D₀) (hUo : IsOpen U)
    (hUne : U.Nonempty) (hA : ∀ v ∈ cellsMeeting T U, (T.cell v).carrier ⊆ D₀)
    (hb : Bornology.IsBounded (⋃ v ∈ cellsMeeting T U, (T.cell v).carrier)) :
    (boundaryCellsMeeting T U).Nonempty :=
  vertexBoundary_nonempty T hd hZ.2 hD₀ hZ.1
    (cellsMeeting_nonempty T hd hZ.2 hUo hUne (hZ.mono hUD).1) hA hb

/-- The mesh of a tiling with at least one cell is positive. -/
theorem mesh_pos (hd : 1 ≤ d) (v : T.V) : 0 < T.mesh := by
  have hnt : Nontrivial (Euc d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hcarrier : (T.cell v).carrier.Nontrivial := by
    by_contra hsub
    rw [Set.not_nontrivial_iff] at hsub
    have hsub' : (interior (T.cell v).carrier).Subsingleton := hsub.anti interior_subset
    have h0 := hsub'.measure_zero (volume : Measure (Euc d))
    exact (isOpen_interior.measure_pos _ (T.cell v).interior_nonempty).ne' h0
  have hdiam : 0 < Metric.diam (T.cell v).carrier := Metric.diam_pos hcarrier (T.cell v).compact.isBounded
  have hle : (T.cell v).diamENN ≤ T.mesh := le_iSup (fun w : T.V => (T.cell w).diamENN) v
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hdiam) hle

/-- `edist` between two points of a cell is at most the mesh. -/
theorem edist_le_mesh {v : T.V} {x y : Euc d} (hx : x ∈ (T.cell v).carrier)
    (hy : y ∈ (T.cell v).carrier) : edist x y ≤ T.mesh := by
  refine le_trans ?_ (le_iSup (fun w : T.V => (T.cell w).diamENN) v)
  rw [edist_dist, ConvexPolytope.diamENN]
  exact ENNReal.ofReal_le_ofReal (Metric.dist_le_diam_of_mem (T.cell v).compact.isBounded hx hy)

/-- Blueprint W1 Setup 1.4(a), core: near any `z ∈ U` there is a vertex of `V[U]` at distance at most
mesh + `ρ`. -/
theorem exists_mem_cellsMeeting_edist_le (hd : 2 ≤ d) {U : Set (Euc d)}
    (hZ : CoversWithZeroPerimeter T U) (hUo : IsOpen U) {z : Euc d} (hz : z ∈ U) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ v ∈ cellsMeeting T U, edist (T.pos v) z ≤ T.mesh + ENNReal.ofReal ρ := by
  have hO : IsOpen (U ∩ Metric.ball z ρ) := hUo.inter Metric.isOpen_ball
  obtain ⟨v, y, hyv, hyU, hyz⟩ := cellsMeeting_nonempty T hd hZ.2 hO ⟨z, hz, Metric.mem_ball_self hρ⟩
    ((Set.sdiff_subset_sdiff_left inter_subset_left).trans hZ.1)
  refine ⟨v, ⟨y, hyv, hyU⟩, (edist_triangle _ y _).trans (add_le_add ?_ ?_)⟩
  · exact edist_le_mesh T (interior_subset (T.pos_mem_interior v)) hyv
  · rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (Metric.mem_ball.mp hyz).le

/-- Blueprint W1 Setup 1.4(a): for `z ∈ U` there is a vertex of `V[U]` with `‖z^n - z‖ ≤ 2 ε`. -/
theorem exists_mem_cellsMeeting_edist_le_two_mesh (hd : 2 ≤ d) {U : Set (Euc d)}
    (hZ : CoversWithZeroPerimeter T U) (hUo : IsOpen U) {z : Euc d} (hz : z ∈ U)
    (hmesh : T.mesh ≠ ⊤) : ∃ v ∈ cellsMeeting T U, edist (T.pos v) z ≤ 2 * T.mesh := by
  obtain ⟨v₀, -, -⟩ := exists_mem_cellsMeeting_edist_le T hd hZ hUo hz one_pos
  have hpos : 0 < T.mesh.toReal := ENNReal.toReal_pos (mesh_pos T (by omega) v₀).ne' hmesh
  obtain ⟨v, hv, hle⟩ := exists_mem_cellsMeeting_edist_le T hd hZ hUo hz hpos
  rw [ENNReal.ofReal_toReal hmesh, ← two_mul] at hle
  exact ⟨v, hv, hle⟩

/-! ### Sequences of tilings -/

section Sequence

variable {G : ℕ → OrthogonalTiling d} {D U : Set (Euc d)}

/-- Blueprint W1 Remark 1.4.A: `V_n[U] ≠ ∅` for every `n`. -/
theorem IsTilingSequenceFor.cellsMeeting_nonempty (hG : IsTilingSequenceFor G D) (hd : 2 ≤ d)
    (hUo : IsOpen U) (hUne : U.Nonempty) (hUD : U ⊆ D) (n : ℕ) :
    (cellsMeeting (G n) U).Nonempty :=
  ParameterizedWalk.cellsMeeting_nonempty (G n) hd (hG.covers n).2 hUo hUne ((hG.covers n).mono hUD).1

/-- Blueprint W1 Remark 1.4.A (ruling W15): the reference graphs are connected, for every `n`. -/
theorem IsTilingSequenceFor.connected_refGraph (hG : IsTilingSequenceFor G D) (hd : 2 ≤ d)
    (hUo : IsOpen U) (hUc : IsConnected U) (hUD : U ⊆ D) (n : ℕ) :
    (refGraph (G n) (hG.locallyFinite n) U).toSimpleGraph.Connected :=
  ParameterizedWalk.connected_refGraph (G n) hd _ ((hG.covers n).mono hUD) hUo hUc

/-- Blueprint W1 Setup 1.4 and W2 Lemma 3.D(a): for large `n`, all cells of `\overline{V_n[U]}` lie in `D`. -/
theorem IsTilingSequenceFor.eventually_cell_subset (hG : IsTilingSequenceFor G D) (hDo : IsOpen D)
    (hUb : Bornology.IsBounded U) (hUD : closure U ⊆ D) :
    ∀ᶠ n in atTop, ∀ v ∈ closedCellsMeeting (G n) U, ((G n).cell v).carrier ⊆ D := by
  obtain ⟨δ, hδ, hsub⟩ := hUb.isCompact_closure.exists_cthickening_subset_open hDo hUD
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (δ / 2) := ENNReal.ofReal_pos.mpr (by positivity)
  filter_upwards [hG.mesh.eventually_lt_const hpos] with n hn v hv
  have hfin : (G n).mesh ≠ ⊤ := (hn.trans ENNReal.ofReal_lt_top).ne
  refine cell_subset_of_mem_closedCellsMeeting (G n) hv hfin hsub ?_
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hn.le
  rw [ENNReal.toReal_ofReal (by positivity)] at this
  linarith

/-- Blueprint W1 Remark 1.4.A: for large `n`, `∂V_n[U] ≠ ∅`. -/
theorem IsTilingSequenceFor.eventually_boundaryCellsMeeting_nonempty (hG : IsTilingSequenceFor G D)
    (hd : 2 ≤ d) (hDo : IsOpen D) (hUo : IsOpen U) (hUne : U.Nonempty)
    (hUb : Bornology.IsBounded U) (hUD : closure U ⊆ D) :
    ∀ᶠ n in atTop, (boundaryCellsMeeting (G n) U).Nonempty := by
  filter_upwards [hG.eventually_cell_subset hDo hUb hUD] with n hn
  refine boundaryCellsMeeting_nonempty (G n) hd (hG.covers n) hDo (subset_closure.trans hUD) hUo hUne
    (fun v hv => hn v (subset_closedCellsMeeting _ _ hv)) ((hG.bounded n).subset ?_)
  exact iUnion₂_subset fun v _ => subset_iUnion (fun w => ((G n).cell w).carrier) v

/-- A selection with `‖z^n - z‖ ≤ 2 ε_n` (blueprint W1 Setup 1.4(a)) is a start selection. -/
theorem isStartSelection_of_edist_le (hG : MeshTendsToZero G)
    {s : (n : ℕ) → Euc d → closedCellsMeeting (G n) U} {c : ℕ → ENNReal}
    (hc : Tendsto c atTop (𝓝 0))
    (hs : ∀ n, ∀ z ∈ U, edist ((G n).pos (s n z)) z ≤ (G n).mesh + c n) :
    IsStartSelection G U s := by
  intro ε hε
  have hlim : Tendsto (fun n => (G n).mesh + c n) atTop (𝓝 0) := by simpa using hG.add hc
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  filter_upwards [hlim.eventually_lt_const hpos] with n hn z hz
  have h1 := (hs n z hz).trans_lt hn
  rw [edist_dist] at h1
  exact ((ENNReal.ofReal_lt_ofReal_iff hε).mp h1).le

/-- ARCHITECTURE §2.5 (non-vacuity of the quantifier over start selections; blueprint W1 Setup 1.4(a)): start
selections exist, whenever `U ⊆ D` is open and non-empty. -/
theorem exists_isStartSelection (hG : IsTilingSequenceFor G D) (hd : 2 ≤ d) (hUo : IsOpen U)
    (hUne : U.Nonempty) (hUD : U ⊆ D) : ∃ s, IsStartSelection G U s := by
  have hex : ∀ (n : ℕ) (z : Euc d), ∃ v : closedCellsMeeting (G n) U, z ∈ U →
      edist ((G n).pos v) z ≤ (G n).mesh + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n z
    by_cases hz : z ∈ U
    · obtain ⟨v, hv, hle⟩ := exists_mem_cellsMeeting_edist_le (G n) hd ((hG.covers n).mono hUD) hUo hz
        (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
      exact ⟨⟨v, subset_closedCellsMeeting _ _ hv⟩, fun _ => hle⟩
    · obtain ⟨v, hv⟩ := hG.cellsMeeting_nonempty hd hUo hUne hUD n
      exact ⟨⟨v, subset_closedCellsMeeting _ _ hv⟩, fun h => absurd h hz⟩
  choose s hs using hex
  refine ⟨s, isStartSelection_of_edist_le hG.mesh (c := fun n => ENNReal.ofReal (1 / ((n : ℝ) + 1)))
    ?_ fun n z hz => hs n z hz⟩
  simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat

end Sequence

end ParameterizedWalk
