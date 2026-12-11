import GMCTilings.Limit.WalkLaw
import ParameterizedWalk.Glue.TilingAdjacency

/-!
# Bridge 4 of ruling G9: the paper's walk as PW's `walkLaw` (T6 Remark 7.7.b(4))

Let `T` be a finite tiling that is a complete Voronoi patch of `S` around `U`, with cells meeting `U` inside `D`, and let `(𝓧, Y)` be any continuous version of PW's walk, with `μ = 2ν|_D`.
Then `walkLaw U v₀ 𝓧 Y` is the law of the natural-clock path of (7.2) from `T.pos v₀`, stopped at its exit from `U`:

* the walk of PW is `natPath` of its jump chain and holding times, by `ae_walkPath_eq`, and these have the law of `Theorem16.map_embeddedPairOf`;
* on the vertices whose cells meet `U`, PW's rates and jump probabilities are those of (7.3) (`jumpProb_eq`, `expMeasure_refRate_eq`);
* `map_freeze_eq`, `stoppedNat_freeze` compare the two chains up to the first vertex outside `V[U]`, which lies outside `U`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk ReflectedWalk ReflectedWalk.Theorem16 ReflectedWalk.Theorem16.TimeChange Limit

variable {d : ℕ}

local notation "tStep" => ReflectedWalk.Theorem16.stepTime

section Version

variable {T : OrthogonalTiling d} {U : Set (Euc d)} {hfin : GraphLocallyFinite T} {μ : Measure (Euc d)}
  [Fintype (closedCellsMeeting T U)] {v₀ : closedCellsMeeting T U} {𝓧 : ProcessFamily (closedCellsMeeting T U)}
  {Y : 𝓧.Ω → C(ℝ≥0, Euc d)}

/-- **The path of PW's walk in terms of its jump chain.** -/
theorem ae_walkPath_eq (hv : IsInterpolatedWalkVersion T hfin U μ v₀ 𝓧 Y)
    (hconn : (refGraph T hfin U).toSimpleGraph.Connected) :
    ∀ᵐ ω ∂𝓧.P v₀, walkPath U 𝓧 Y ω =
      stoppedNat U (fun v : closedCellsMeeting T U => T.pos v) (embeddedPairOf 𝓧.X Finset.univ v₀ ω) := by
  classical
  have := hv.walk.nontrivial v₀
  have hrate := hv.walk.refRate_pos
  obtain ⟨hmin, hw⟩ := id hv.walk
  filter_upwards [ae_goodJump hw hconn hrate v₀, hv.interpolates, hv.walk.ae_hasCompleteHoldingIntervals hconn v₀]
    with ω hj hint hhold
  set τ := holdingSeqOf 𝓧.X Finset.univ ω with hτ
  set chain := embeddedChainOf 𝓧.X Finset.univ v₀ ω with hchain
  have hA : GoodTimes (jumpTimes τ) := hj.goodTimes
  have hval : ∀ n, posAt 𝓧.X Finset.univ n ω = some (chain n) := hj.posAt_eq_embedded v₀
  have hYeq : ∀ t, Y ω t = (natPath (jumpTimes τ) fun j => T.pos (chain j)).path t := by
    intro t
    obtain ⟨n, h1, h2⟩ := hA.exists_piece t
    rw [natPath_apply_of_mem hA _ h1 h2]
    have hhold' := hj.isHoldingInterval n (hval n) (hval (n + 1))
    rw [← hj.jumpTimes_eq n, ← hj.jumpTimes_eq (n + 1)] at hhold'
    rw [hint _ _ _ _ hhold' t ⟨h1, h2⟩, affinePiece, AffineMap.lineMap_apply]
    simp [add_comm]
    rfl
  have hY : Y ω = (natPath (jumpTimes τ) fun j => T.pos (chain j)).path := ContinuousMap.ext hYeq
  have hexit : interpolatedExitTime (fun v : closedCellsMeeting T U => T.pos v) U (𝓧.trajectory ω) = pathExitTime U (Y ω) := by
    rw [interpolatedExitTime_eq_of_interpolatesOn hint hhold U]
    have hset : ∀ t : ℝ≥0, (t ∈ {t : ℝ≥0 | 𝓧.trajectory ω t ≠ none ∧ Y ω t ∉ U}) ↔ 0 + Y ω t ∉ U := by
      intro t
      simp [hj.trajectory_ne_none t]
    unfold pathExitTime continuousExitTime
    refine le_antisymm (le_iInf fun t => ?_) (le_iInf₂ fun t ht => ?_)
    · exact iInf₂_le_of_le t.1 ((hset _).2 t.2) le_rfl
    · exact iInf_le_of_le ⟨t, (hset t).1 ht⟩ le_rfl
  change PathSpace.mk (stopAt (Y ω) _) = stoppedPath U _
  rw [hexit, stoppedPath, hY]
  rfl

end Version

section RefLaw

variable {V : Type} [Fintype V] [Nontrivial V] [MeasurableSpace V] [MeasurableSingletonClass V] {G : ConductanceGraph V}
  {w : V → ℝ} {hmin : G.EnergyMinimizer} {𝓧 : ProcessFamily V}

open Classical in
/-- The prefix probabilities of the jump chain with its holding times, on a finite graph (`Theorem16.map_embeddedPairOf` with `G_n` all the vertices). -/
theorem map_embeddedPair_pairRect (h : IsReflectedWalk G w hmin 𝓧) (hG : G.toSimpleGraph.Connected) (hw : ∀ x, 0 < w x) (z : V)
    (m : ℕ) (g : ℕ → V) {B : ℕ → Set ℝ} (hB : ∀ j, MeasurableSet (B j)) :
    ((𝓧.P z).map (embeddedPairOf 𝓧.X Finset.univ z)) (pairRect m g B) =
      (if g 0 = z then 1 else 0) * ∏ i ∈ Finset.range m,
        (ProbabilityTheory.expMeasure (w (g i)) (B i) * ENNReal.ofReal (G.c (g i) (g (i + 1)) / G.pi (g i))) := by
  have hR : ∀ v, RightContinuousAtInfty (𝓧.P v) 𝓧.X := fun v => (h v).2.2.2.1
  have hnon : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty
  rw [map_embeddedPairOf h hG hw hR hnon z z]
  have hA : MeasurableSet {y : ℕ → V | ∀ j ≤ m, y j = g j} := measurableSet_prefixEvent (S := V) g m
  have hD : MeasurableSet (Set.pi (↑(Finset.range m)) B) :=
    MeasurableSet.pi (Finset.range m).countable_toSet fun j _ => hB j
  have hker : ∀ y ∈ {y : ℕ → V | ∀ j ≤ m, y j = g j},
      holdingKernel w y (Set.pi (↑(Finset.range m)) B) =
        ∏ i ∈ Finset.range m, ProbabilityTheory.expMeasure (w (g i)) (B i) := by
    intro y hy
    have : ∀ i : ℕ, IsProbabilityMeasure (ProbabilityTheory.expMeasure (w (y i))) :=
      fun i => ProbabilityTheory.isProbabilityMeasure_expMeasure (hw (y i))
    rw [holdingKernel_apply hw y, Measure.infinitePi_pi _ fun j _ => hB j]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [hy i (le_of_lt (Finset.mem_range.1 hi))]
  rw [pairRect, Measure.compProd_apply_prod hA hD, lintegral_congr_ae ((ae_restrict_iff' hA).2 (ae_of_all _ hker)),
    setLIntegral_const, chainLaw_prefixEvent (G.stepKernel hG hnon) m z g, Finset.prod_mul_distrib]
  have hstep : ∀ i, (G.stepKernel hG hnon) (g i) {g (i + 1)} = ENNReal.ofReal (G.c (g i) (g (i + 1)) / G.pi (g i)) := by
    intro i
    rw [G.stepKernel_singleton hG hnon (g i) (g (i + 1)), G.transProb_of_mem hG (Finset.mem_coe.1 (by simp))]
  simp_rw [hstep]
  ring

end RefLaw

section Patch

variable {S : Set (Euc d)} {T : OrthogonalTiling d} {U D : Set (Euc d)} {hfin : GraphLocallyFinite T}

lemma ofReal_conductanceReal (T : OrthogonalTiling d) {i j : T.V} (hij : i ≠ j) :
    ENNReal.ofReal (T.conductanceReal i j) = T.conductance i j := by
  classical
  by_cases hadj : T.adj i j
  · have hpos := T.edge_norm_pos hadj
    have hlt := (T.toTilingData.facetVolume_pos_lt_top hadj).2
    rw [T.conductanceReal_of_adj hadj, ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_toReal hlt.ne]
    rfl
  · have h0 : T.facetVolume i j = 0 := by
      by_contra hne
      exact hadj ((adj_iff_facetVolume_pos T hij).2 (pos_iff_ne_zero.2 hne))
    have h1 : T.conductanceReal i j = 0 := by simp [OrthogonalTiling.conductanceReal, hadj]
    simp [h1, TilingData.conductance, OrthogonalTiling.conductance, h0]

/-- The vertices of the reference graph as nuclei. -/
def patchVertex (hP : IsCompletePatch S T U D) (v : closedCellsMeeting T U) : S :=
  ⟨T.pos v, hP.patch.pos_mem v⟩

lemma patchVertex_injective (hP : IsCompletePatch S T U D) : Function.Injective (patchVertex hP) := fun _ _ hab =>
  Subtype.ext (T.toTilingData.pos_injective (congrArg Subtype.val hab))

/-- `V[U]` in terms of the nuclei. -/
def cellsMeetingNuclei (S : Set (Euc d)) (U : Set (Euc d)) : Set S := {c | (voronoiCell S c ∩ U).Nonempty}

lemma notMem_of_notMem_cellsMeetingNuclei {c : S} (hc : c ∉ cellsMeetingNuclei S U) : (c : Euc d) ∉ U := by
  intro hU
  refine hc ⟨c, ?_, hU⟩
  intro w _
  simp

lemma exists_vertex_of_mem (hP : IsCompletePatch S T U D) {c : S} (hc : c ∈ cellsMeetingNuclei S U) :
    ∃ v : closedCellsMeeting T U, patchVertex hP v = c ∧ (v : T.V) ∈ cellsMeeting T U := by
  obtain ⟨i, hi⟩ := hP.vertex_of_meets c c.2 hc
  have hm : i ∈ cellsMeeting T U := by
    change ((T.cell i).carrier ∩ U).Nonempty
    rw [hP.patch.cell_eq i, hi]
    exact hc
  exact ⟨⟨i, Or.inl hm⟩, Subtype.ext hi, hm⟩

lemma mem_cellsMeetingNuclei_of_vertex (hP : IsCompletePatch S T U D) {v : closedCellsMeeting T U} (hv : (v : T.V) ∈ cellsMeeting T U) :
    patchVertex hP v ∈ cellsMeetingNuclei S U := by
  change (voronoiCell S (T.pos v) ∩ U).Nonempty
  rw [← hP.patch.cell_eq v]
  exact hv

/-- A neighbour in the Voronoi tessellation of a vertex of `V[U]` is a vertex of the reference graph. -/
lemma exists_vertex_of_cond (hP : IsCompletePatch S T U D) {v : closedCellsMeeting T U} (hv : (v : T.V) ∈ cellsMeeting T U)
    {c : S} (hne : (c : Euc d) ≠ T.pos v) (hc : voronoiCond S (T.pos v) c ≠ 0) : ∃ u, patchVertex hP u = c := by
  classical
  obtain ⟨j, hj⟩ := hP.vertex_of_neighbor v hv c c.2 hne hc
  have hij : (v : T.V) ≠ j := fun h => hne (by rw [← hj, h])
  have hcond : T.conductance v j ≠ 0 := by
    rw [hP.patch.conductance_eq, hj]
    exact hc
  have hadj : T.adj v j := by
    refine (adj_iff_facetVolume_pos T hij).2 (pos_iff_ne_zero.2 fun h0 => hcond ?_)
    simp [OrthogonalTiling.conductance, TilingData.conductance, h0]
  have hmem : j ∈ closedCellsMeeting T U := by
    by_cases hjm : j ∈ cellsMeeting T U
    · exact Or.inl hjm
    · exact Or.inr ⟨hjm, v, hv, hadj⟩
  exact ⟨⟨j, hmem⟩, Subtype.ext hj⟩

lemma refGraph_c_of_mem {v : closedCellsMeeting T U} (hv : (v : T.V) ∈ cellsMeeting T U) (u : closedCellsMeeting T U) :
    (refGraph T hfin U).c v u = T.conductanceReal v u := by
  classical
  simp [refGraph, hv]

/-- `π` of the tessellation at a vertex of `V[U]` is `π_H` of the reference graph. -/
theorem voronoiPi_eq_ofReal_pi [Finite (closedCellsMeeting T U)] (hP : IsCompletePatch S T U D) {v : closedCellsMeeting T U}
    (hv : (v : T.V) ∈ cellsMeeting T U) : voronoiPi S (T.pos v) = ENNReal.ofReal ((refGraph T hfin U).pi v) := by
  classical
  have := Fintype.ofFinite (closedCellsMeeting T U)
  set f : S → ℝ≥0∞ := fun w => if (w : Euc d) = T.pos v then 0 else voronoiCond S (T.pos v) w with hf
  have hpi : voronoiPi S (T.pos v) = ∑' w, f w := by
    unfold voronoiPi
    refine tsum_congr fun w => ?_
    simp only [hf]
  have hsupp : Function.support f ⊆ Set.range (patchVertex hP) := by
    intro c hc
    have hne : (c : Euc d) ≠ T.pos v := fun h => hc (by simp [hf, h])
    have hcond : voronoiCond S (T.pos v) c ≠ 0 := fun h => hc (by simp [hf, hne, h])
    exact exists_vertex_of_cond hP hv hne hcond
  rw [hpi, ← (patchVertex_injective hP).tsum_eq hsupp, tsum_fintype, ConductanceGraph.pi, tsum_fintype,
    ENNReal.ofReal_sum_of_nonneg fun u _ => (refGraph T hfin U).c_nonneg _ _]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases huv : (u : T.V) = v
  · have huv' : u = v := Subtype.ext huv
    subst huv'
    simp [hf, patchVertex, (refGraph T hfin U).c_self]
  · have hpos : T.pos u ≠ T.pos v := fun h => huv (T.toTilingData.pos_injective h)
    have h1 : f (patchVertex hP u) = T.conductance v u := by
      simp only [hf, patchVertex, hpos, ite_false]
      rw [hP.patch.conductance_eq]
    rw [h1, refGraph_c_of_mem hv u, ofReal_conductanceReal T (Ne.symm huv)]

/-- On `V[U]` the jump probabilities of the two walks agree. -/
theorem jumpProb_eq [Finite (closedCellsMeeting T U)] (hP : IsCompletePatch S T U D) {v : closedCellsMeeting T U}
    (hv : (v : T.V) ∈ cellsMeeting T U) (hπ : voronoiPi S (T.pos v) ≠ 0) (u : closedCellsMeeting T U) :
    jumpProb S (T.pos v) (T.pos u) = ENNReal.ofReal ((refGraph T hfin U).c v u / (refGraph T hfin U).pi v) := by
  classical
  have hpi := voronoiPi_eq_ofReal_pi (hfin := hfin) hP hv
  have hpipos : 0 < (refGraph T hfin U).pi v := by
    rw [hpi] at hπ
    exact ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 hπ)
  by_cases huv : (u : T.V) = v
  · have huv' : u = v := Subtype.ext huv
    subst huv'
    simp [jumpProb, (refGraph T hfin U).c_self]
  · have hne : T.pos u ≠ T.pos v := fun h => huv (T.toTilingData.pos_injective h)
    simp only [jumpProb, hP.patch.pos_mem, hne, ne_eq, not_false_eq_true, and_true, ite_true]
    rw [ENNReal.ofReal_div_of_pos hpipos, ← hpi, refGraph_c_of_mem hv u, ofReal_conductanceReal T (Ne.symm huv),
      hP.patch.conductance_eq]

/-- The walk does not jump from `V[U]` to a nucleus off the reference graph. -/
theorem jumpProb_eq_zero (hP : IsCompletePatch S T U D) {v : closedCellsMeeting T U} (hv : (v : T.V) ∈ cellsMeeting T U)
    {c : S} (hc : c ∉ Set.range (patchVertex hP)) : jumpProb S (T.pos v) c = 0 := by
  classical
  by_cases hne : (c : Euc d) = T.pos v
  · simp [jumpProb, hne]
  · have hcond : voronoiCond S (T.pos v) c = 0 := by
      by_contra hcon
      exact hc (exists_vertex_of_cond hP hv hne hcon)
    simp [jumpProb, hcond]

/-- On `V[U]`, the holding time `2 g(v) E` of (7.2) is exponential with PW's rate `π_H/μ(P_v)`, for `μ = 2ν|_D`. -/
theorem expMeasure_refRate_eq [Finite (closedCellsMeeting T U)] (hP : IsCompletePatch S T U D) {ν : Measure (Euc d)}
    {v : closedCellsMeeting T U} (hv : (v : T.V) ∈ cellsMeeting T U) (hπ0 : voronoiPi S (T.pos v) ≠ 0)
    (hm0 : ν (voronoiCell S (T.pos v)) ≠ 0) (hmt : ν (voronoiCell S (T.pos v)) ≠ ⊤) {B : Set ℝ} (hB : MeasurableSet B) :
    ProbabilityTheory.expMeasure (refRate T hfin U ((2 : ℝ≥0∞) • ν.restrict D) v) B =
      ProbabilityTheory.expMeasure 1 {e | holdScale ν S (T.pos v) * e ∈ B} := by
  classical
  have hpi := voronoiPi_eq_ofReal_pi (hfin := hfin) hP hv
  have hpipos : 0 < (refGraph T hfin U).pi v := by
    rw [hpi] at hπ0
    exact ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 hπ0)
  have hcell : (T.cell v).carrier = voronoiCell S (T.pos v) := hP.patch.cell_eq v
  have hsub : voronoiCell S (T.pos v) ⊆ D := by
    rw [← hcell]
    exact hP.cell_subset v hv
  have hmeas : MeasurableSet (voronoiCell S (T.pos v)) := (isClosed_voronoiCell S _).measurableSet
  have hmass : cellMass T ((2 : ℝ≥0∞) • ν.restrict D) v = 2 * (ν (voronoiCell S (T.pos v))).toReal := by
    simp only [cellMass, Measure.smul_apply, smul_eq_mul]
    rw [hcell, Measure.restrict_apply hmeas, Set.inter_eq_left.2 hsub, ENNReal.toReal_mul]
    simp
  have hmpos : 0 < (ν (voronoiCell S (T.pos v))).toReal := ENNReal.toReal_pos hm0 hmt
  have hpireal : (voronoiPi S (T.pos v)).toReal = (refGraph T hfin U).pi v := by
    rw [hpi, ENNReal.toReal_ofReal hpipos.le]
  set r := refRate T hfin U ((2 : ℝ≥0∞) • ν.restrict D) v with hr
  have hrval : r = (refGraph T hfin U).pi v / (2 * (ν (voronoiCell S (T.pos v))).toReal) := by
    rw [hr, refRate, hmass]
  have hrpos : 0 < r := by rw [hrval]; positivity
  have hscale : holdScale ν S (T.pos v) = r⁻¹ := by
    rw [holdScale, speedRatio, ENNReal.toReal_div, hpireal, hrval]
    field_simp
  rw [← Existence.expMeasure_one_map_div hrpos, Measure.map_apply (by fun_prop : Measurable fun x : ℝ => x / r) hB]
  congr 1
  ext e
  simp only [mem_preimage, mem_ofPred_eq, hscale]
  rw [div_eq_inv_mul]

end Patch

section Main

variable {S : Set (Euc d)} {T : OrthogonalTiling d} {U D : Set (Euc d)} {hfin : GraphLocallyFinite T} {ν : Measure (Euc d)}
  {L : Measure (ℕ → Euc d)}

/-- The prefix probabilities of `pairLaw`. -/
theorem pairLaw_pairRect {o : Euc d} (hS : S.Countable) (ho : o ∈ S) (n : ℕ) (g : ℕ → S) {B : ℕ → Set ℝ} (hB : ∀ j, MeasurableSet (B j)) :
    pairLaw ν L ho (pairRect n g B) = (L.map (toSeq ho)) {y | ∀ j ≤ n, y j = g j} *
      ∏ i ∈ Finset.range n, ProbabilityTheory.expMeasure 1 {e | holdScale ν S (g i) * e ∈ B i} := by
  have : Countable S := hS.to_subtype
  have hmB : ∀ i, MeasurableSet {e : ℝ | holdScale ν S (g i) * e ∈ B i} := fun i =>
    (measurable_const.mul measurable_id) (hB i)
  have hset : withHolds S ν ⁻¹' pairRect n g B =
      {y : ℕ → S | ∀ j ≤ n, y j = g j} ×ˢ Set.pi (↑(Finset.range n)) fun i => {e : ℝ | holdScale ν S (g i) * e ∈ B i} := by
    ext ⟨y, e⟩
    simp only [pairRect, withHolds, mem_preimage, mem_prod, mem_ofPred_eq, Finset.coe_range, Set.mem_pi, mem_Iio]
    refine and_congr_right fun hy => forall₂_congr fun j hj => ?_
    rw [hy j hj.le]
  rw [pairLaw, Measure.map_apply (measurable_withHolds ν hS) (measurableSet_pairRect n g hB), hset, Measure.prod_prod, expIid,
    Measure.infinitePi_pi _ fun j _ => hmB j]

/-- **Bridge 4 of ruling G9.** For every version of PW's walk on a finite complete Voronoi patch, with `μ = 2ν|_D`, `walkLaw` is the law of the natural-clock path of (7.2) stopped at its
exit from `U`. -/
theorem walkLaw_eq_natLaw_stopped [Finite T.V] (hP : IsCompletePatch S T U D) (hS : S.Countable)
    (hπ : ∀ v ∈ S, voronoiPi S v ≠ 0 ∧ voronoiPi S v ≠ ⊤) (hmass : ∀ v ∈ S, ν (voronoiCell S v) ≠ 0 ∧ ν (voronoiCell S v) ≠ ⊤)
    (hU : IsOpen U) (hconn : (refGraph T hfin U).toSimpleGraph.Connected) {v₀ : closedCellsMeeting T U}
    (hL : IsWalkLaw S (T.pos v₀) L)
    (hne : ∀ᵐ p ∂L.prod expIid, GoodTimes (jumpTimes fun j => holdScale ν S (p.1 j) * p.2 j))
    {𝓧 : ProcessFamily (closedCellsMeeting T U)} {Y : 𝓧.Ω → C(ℝ≥0, Euc d)}
    (hv : IsInterpolatedWalkVersion T hfin U ((2 : ℝ≥0∞) • ν.restrict D) v₀ 𝓧 Y) :
    walkLaw U v₀ 𝓧 Y = (natLaw ν S L).map (fun f => stoppedPath U f.path) := by
  classical
  have ho : T.pos v₀ ∈ S := hP.patch.pos_mem v₀
  have hcS : Countable S := hS.to_subtype
  let _ : Fintype (closedCellsMeeting T U) := Fintype.ofFinite _
  let mV : MeasurableSpace (closedCellsMeeting T U) := ⊤
  have : DiscreteMeasurableSpace (closedCellsMeeting T U) := ⟨fun _ => trivial⟩
  have := hv.walk.nontrivial v₀
  have := hL.prob
  have hrate := hv.walk.refRate_pos
  obtain ⟨hmin, hw⟩ := id hv.walk
  have hR : ∀ x, RightContinuousAtInfty (𝓧.P x) 𝓧.X := fun x => (hw x).2.2.2.1
  set E := embeddedPairOf 𝓧.X Finset.univ v₀ with hE
  have hdef : ∀ k : ℕ, ∀ᵐ ω ∂𝓧.P v₀, ∃ x, stoppedValue 𝓧.X (tStep 𝓧.X Finset.univ k) ω = some x := by
    intro k
    filter_upwards [ae_goodJump hw hconn hrate v₀] with ω hω using (hω.defined k).2
  have hEm : AEMeasurable E (𝓧.P v₀) :=
    aemeasurable_embeddedPairOf 𝓧.measurable_X (hw v₀).2.2.1 (hR v₀) Finset.univ v₀ hdef
  let ι : (ℕ → closedCellsMeeting T U) × (ℕ → ℝ) → (ℕ → S) × (ℕ → ℝ) := fun p => (fun j => patchVertex hP (p.1 j), p.2)
  have hιm : Measurable ι := by
    refine Measurable.prodMk (measurable_pi_iff.2 fun j => ?_) measurable_snd
    exact (measurable_of_countable (patchVertex hP)).comp ((measurable_pi_apply j).comp measurable_fst)
  set L₁ := (𝓧.P v₀).map E with hL₁
  have hL₁prob : IsProbabilityMeasure L₁ := (Measure.isProbabilityMeasure_map_iff hEm).2 inferInstance
  set L₁' := L₁.map ι with hL₁'
  have hL₁'prob : IsProbabilityMeasure L₁' := (Measure.isProbabilityMeasure_map_iff hιm.aemeasurable).2 inferInstance
  set L₂' := pairLaw ν L ho with hL₂'
  have hmS := measurable_toSeq hS ho
  have hW := measurable_withHolds (S := S) ν hS
  have : IsProbabilityMeasure (L.map (toSeq ho)) := (Measure.isProbabilityMeasure_map_iff hmS.aemeasurable).2 inferInstance
  have hL₂'prob : IsProbabilityMeasure L₂' := (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).2 inferInstance
  -- the prefix probabilities agree up to the first exit from `V[U]`
  have hprefix : ∀ (n : ℕ) (g : ℕ → S) (B : ℕ → Set ℝ), (∀ j, MeasurableSet (B j)) →
      (∀ i < n, g i ∈ cellsMeetingNuclei S U) → L₁' (pairRect n g B) = L₂' (pairRect n g B) := by
    intro n g B hB hgW
    have hRect := measurableSet_pairRect n g hB
    rw [hL₂', pairLaw_pairRect hS ho n g hB, hL.map_toSeq_prefix hS ho hπ n g, hL₁', Measure.map_apply hιm hRect]
    have hgv : ∀ i < n, ∃ v : closedCellsMeeting T U, patchVertex hP v = g i ∧ (v : T.V) ∈ cellsMeeting T U :=
      fun i hi => exists_vertex_of_mem hP (hgW i hi)
    by_cases hall : ∀ j ≤ n, g j ∈ Set.range (patchVertex hP)
    · choose! g₀ hg₀ using hall
      have hset : ι ⁻¹' pairRect n g B = pairRect n g₀ B := by
        ext ⟨y, τ⟩
        simp only [pairRect, ι, mem_preimage, mem_prod, mem_ofPred_eq]
        refine and_congr_left fun _ => forall₂_congr fun j hj => ?_
        rw [← hg₀ j hj]
        exact (patchVertex_injective hP).eq_iff
      rw [hset, hL₁, map_embeddedPair_pairRect hw hconn hrate v₀ n g₀ hB, Finset.prod_mul_distrib]
      have hmem : ∀ i < n, (g₀ i : T.V) ∈ cellsMeeting T U := by
        intro i hi
        obtain ⟨v, hv1, hv2⟩ := hgv i hi
        have heq := patchVertex_injective hP (hv1.trans (hg₀ i hi.le).symm)
        rwa [← heq]
      have hcoe : ∀ j ≤ n, (g j : Euc d) = T.pos (g₀ j) := fun j hj => by rw [← hg₀ j hj]; rfl
      have hposS : ∀ j, T.pos (g₀ j) ∈ S := fun j => hP.patch.pos_mem _
      have hE : ∏ i ∈ Finset.range n, ProbabilityTheory.expMeasure (refRate T hfin U ((2 : ℝ≥0∞) • ν.restrict D) (g₀ i)) (B i) =
          ∏ i ∈ Finset.range n, ProbabilityTheory.expMeasure 1 {e | holdScale ν S (g i) * e ∈ B i} := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hi' := Finset.mem_range.1 hi
        rw [hcoe i hi'.le]
        exact expMeasure_refRate_eq hP (hmem i hi') (hπ _ (hposS i)).1 (hmass _ (hposS i)).1 (hmass _ (hposS i)).2 (hB i)
      have hJ : ∏ i ∈ Finset.range n, ENNReal.ofReal ((refGraph T hfin U).c (g₀ i) (g₀ (i + 1)) / (refGraph T hfin U).pi (g₀ i)) =
          ∏ i ∈ Finset.range n, jumpProb S (g i) (g (i + 1)) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hi' := Finset.mem_range.1 hi
        rw [hcoe i hi'.le, hcoe (i + 1) hi']
        exact (jumpProb_eq hP (hmem i hi') (hπ _ (hposS i)).1 _).symm
      have hstart : (g₀ 0 = v₀) ↔ ((g 0 : Euc d) = T.pos v₀) := by
        rw [hcoe 0 (Nat.zero_le n)]
        exact ⟨fun h => by rw [h], fun h => Subtype.ext (T.toTilingData.pos_injective h)⟩
      rw [hE, hJ]
      simp only [hstart]
      ring
    · have hset : ι ⁻¹' pairRect n g B = ∅ := by
        ext ⟨y, τ⟩
        simp only [pairRect, ι, mem_preimage, mem_prod, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro h
        exact absurd (fun j hj => ⟨y j, h j hj⟩) hall
      rw [hset, measure_empty]
      push Not at hall
      obtain ⟨j, hj, hjr⟩ := hall
      have hjn : j = n := by
        by_contra hne
        obtain ⟨v, hv1, -⟩ := hgv j (lt_of_le_of_ne hj hne)
        exact hjr ⟨v, hv1⟩
      subst hjn
      symm
      rcases j with _ | k
      · have hne : (g 0 : Euc d) ≠ T.pos v₀ := fun h => hjr ⟨v₀, Subtype.ext h.symm⟩
        simp [hne]
      · obtain ⟨v, hv1, hv2⟩ := hgv k (Nat.lt_succ_self k)
        have hz : jumpProb S (g k) (g (k + 1)) = 0 := by
          rw [← hv1]
          exact jumpProb_eq_zero hP hv2 hjr
        rw [Finset.prod_eq_zero (Finset.mem_range.2 (Nat.lt_succ_self k)) hz]
        simp
  have : Nonempty S := ⟨⟨_, ho⟩⟩
  have hfreeze := map_freeze_eq (L₁ := L₁') (L₂ := L₂') hprefix
  have hcoeS : Measurable fun y : ℕ → S => fun j => (y j : Euc d) :=
    measurable_pi_iff.2 fun j => measurable_subtype_coe.comp (measurable_pi_apply j)
  have hsN : Measurable (stoppedNat U fun c : S => (c : Euc d)) :=
    ((measurable_stoppedPath hU).comp PathSpace.measurable_path).comp
      (measurable_natPath.comp ((measurable_jumpTimes.comp measurable_snd).prodMk (hcoeS.comp measurable_fst)))
  have hFm := measurable_freeze (C := S) (cellsMeetingNuclei S U)
  have hG : MeasurableSet {p : (ℕ → S) × (ℕ → ℝ) | GoodTimes (jumpTimes p.2)} :=
    (measurable_jumpTimes.comp measurable_snd) measurableSet_goodTimes
  have hG₀ : MeasurableSet {p : (ℕ → closedCellsMeeting T U) × (ℕ → ℝ) | GoodTimes (jumpTimes p.2)} :=
    (measurable_jumpTimes.comp measurable_snd) measurableSet_goodTimes
  have hae₀ : ∀ᵐ p ∂L₁, GoodTimes (jumpTimes p.2) := by
    refine (ae_map_iff hEm hG₀).2 ?_
    filter_upwards [ae_goodJump hw hconn hrate v₀] with ω hω using hω.goodTimes
  have hae₁ : ∀ᵐ p ∂L₁', GoodTimes (jumpTimes p.2) := (ae_map_iff hιm.aemeasurable hG).2 hae₀
  have hae₂ : ∀ᵐ p ∂L₂', GoodTimes (jumpTimes p.2) := by
    refine (ae_map_iff hW.aemeasurable hG).2 ?_
    have hprodm : (L.map (toSeq ho)).prod expIid = (L.prod expIid).map (Prod.map (toSeq ho) id) := by
      conv_lhs => rw [← Measure.map_id (μ := expIid)]
      rw [Measure.map_prod_map _ _ hmS measurable_id]
    rw [hprodm]
    have hm2 : Measurable (Prod.map (toSeq ho) id : (ℕ → Euc d) × (ℕ → ℝ) → (ℕ → S) × (ℕ → ℝ)) := hmS.prodMap measurable_id
    refine (ae_map_iff hm2.aemeasurable (hW hG)).2 ?_
    have hmem : ∀ᵐ p ∂L.prod expIid, ∀ i, p.1 i ∈ S :=
      Measure.quasiMeasurePreserving_fst.ae (hL.ae_mem hS ho hπ)
    filter_upwards [hne, hmem] with p hp hpm
    have hc := coe_toSeq ho hpm
    convert hp using 3 with j
    change holdScale ν S (toSeq ho p.1 j) * p.2 j = _
    rw [show (toSeq ho p.1 j : Euc d) = p.1 j from congrFun hc j]
  have hstopF : ∀ p : (ℕ → S) × (ℕ → ℝ), GoodTimes (jumpTimes p.2) →
      stoppedNat U (fun c : S => (c : Euc d)) (freeze (cellsMeetingNuclei S U) p) = stoppedNat U (fun c : S => (c : Euc d)) p :=
    fun p hp => stoppedNat_freeze (fun c hc => notMem_of_notMem_cellsMeetingNuclei hc) hp
  calc walkLaw U v₀ 𝓧 Y
      = (𝓧.P v₀).map (stoppedNat U (fun v : closedCellsMeeting T U => T.pos v) ∘ E) :=
        Measure.map_congr (ae_walkPath_eq hv hconn)
    _ = L₁'.map (stoppedNat U fun c : S => (c : Euc d)) := by
        rw [hL₁', hL₁, Measure.map_map hsN hιm, AEMeasurable.map_map_of_aemeasurable (hsN.comp hιm).aemeasurable hEm]
        rfl
    _ = L₁'.map ((stoppedNat U fun c : S => (c : Euc d)) ∘ freeze (cellsMeetingNuclei S U)) :=
        Measure.map_congr (hae₁.mono fun p hp => (hstopF p hp).symm)
    _ = (L₁'.map (freeze (cellsMeetingNuclei S U))).map (stoppedNat U fun c : S => (c : Euc d)) :=
        (Measure.map_map hsN hFm).symm
    _ = (L₂'.map (freeze (cellsMeetingNuclei S U))).map (stoppedNat U fun c : S => (c : Euc d)) := by rw [hfreeze]
    _ = L₂'.map ((stoppedNat U fun c : S => (c : Euc d)) ∘ freeze (cellsMeetingNuclei S U)) := Measure.map_map hsN hFm
    _ = L₂'.map (stoppedNat U fun c : S => (c : Euc d)) := Measure.map_congr (hae₂.mono fun p hp => hstopF p hp)
    _ = (natLaw ν S L).map (fun f => stoppedPath U f.path) := (hL.map_natLaw_stopped ν ho hU hS hπ).symm

end Main

end GMCTilings
