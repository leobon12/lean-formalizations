import ParameterizedWalk.Ends.WalkEnds
import ParameterizedWalk.Path.TilingCrossings

/-!
# The point of an end of a tiling graph with totally disconnected singular set (Proposition 3.14, Remark 3.15) — packet PW2-E

Revised paper (L. Bonanno, 7 Dec 2026), §3.5, PDF p. 25.

* `crossings G pos O`, `FiniteCrossings G pos`: the vertices with position in `O` and a neighbour outside `O`, and the property
  that every point has arbitrarily small open neighbourhoods with finitely many of them (for a graph with vertex positions
  `pos`; for a conductance graph this is `HasFiniteCrossings`). For a bounded orthogonal tiling graph with totally disconnected
  singular set it holds by the crossing step of the proof of Proposition 3.14 (`finiteCrossings_toConductanceGraph`).
* `IsRay.exists_tendsto`: every ray converges; `IsRay.eq_of_thirdRay`: equivalent rays have the same limit; `endPoint G pos ω`:
  the common limit of the rays of `ω` (the map `i` of Proposition 3.14);
* `endLimitCondition_endPoint`: `endPoint` satisfies (3.52), with `V_n` the first `n + 1` vertices of an enumeration together
  with the crossing vertices of the neighbourhoods `O_0, …, O_n` of the end point (radii `1/(k+1)`);
* `continuous_interpolation_endModification`: the linear interpolation of the walk, redefined at the `∞`-times by `endPoint`,
  is continuous (Remark 3.15, second claim), from `continuous_interpolation_endPosition` (PW-WP4B).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set Metric
open scoped NNReal ENNReal

namespace ParameterizedWalk.GraphEnds

open BouRabeeGwynne ReflectedWalk ParameterizedWalk

universe u

variable {d : ℕ} {W : Type u}

/-! ## Crossings -/

/-- The vertices with position in `O` that have a neighbour with position outside `O`. -/
def crossings (G : SimpleGraph W) (pos : W → Euc d) (O : Set (Euc d)) : Set W :=
  {a | pos a ∈ O ∧ ∃ b, G.Adj a b ∧ pos b ∉ O}

/-- Every point has arbitrarily small open neighbourhoods `O` with finitely many crossing vertices. -/
def FiniteCrossings (G : SimpleGraph W) (pos : W → Euc d) : Prop :=
  ∀ (p : Euc d) (ε : ℝ), 0 < ε → ∃ O : Set (Euc d), IsOpen O ∧ p ∈ O ∧ O ⊆ ball p ε ∧ (crossings G pos O).Finite

/-- For a conductance graph, `FiniteCrossings` is the path layer's `HasFiniteCrossings`. -/
lemma finiteCrossings_iff (G : ConductanceGraph W) (pos : W → Euc d) :
    FiniteCrossings G.toSimpleGraph pos ↔ HasFiniteCrossings G pos :=
  Iff.rfl

variable {G : SimpleGraph W} {pos : W → Euc d}

/-- A walk from a vertex with position in `O` to one with position outside `O` passes through a crossing vertex. -/
lemma exists_mem_support_crossings {O : Set (Euc d)} {a b : W} (p : G.Walk a b) (ha : pos a ∈ O) (hb : pos b ∉ O) :
    ∃ u ∈ p.support, u ∈ crossings G pos O := by
  obtain ⟨u, hu, huO, v, huv, hvO⟩ := exists_mem_support_adj_of_walk (fun v => pos v ∈ O) p ha hb
  exact ⟨u, hu, huO, v, huv, hvO⟩

/-- Vertices joined avoiding the crossing vertices of `O` are both in `O` or both outside. -/
lemma JoinedAvoiding.mem_of_crossings {O : Set (Euc d)} {K : Set W} (hK : crossings G pos O ⊆ K) {a b : W}
    (h : JoinedAvoiding G K a b) (ha : pos a ∈ O) : pos b ∈ O := by
  by_contra hb
  obtain ⟨p, hp⟩ := h
  obtain ⟨u, hu, huC⟩ := exists_mem_support_crossings p ha hb
  exact hp u hu (hK huC)

/-! ## Rays converge -/

/-- Along a ray that avoids the crossing vertices of `O` from index `m` on, a position in `O` at a time `n ≥ m` stays in `O`. -/
lemma IsRay.mem_of_ge {P : ℕ → W} (hP : IsRay G P) {O : Set (Euc d)} {m : ℕ} (hm : ∀ n, m ≤ n → P n ∉ crossings G pos O)
    {n : ℕ} (hmn : m ≤ n) (hn : pos (P n) ∈ O) : ∀ j, n ≤ j → pos (P j) ∈ O := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact hn
  | succ j hnj ih =>
    by_contra hj1
    exact hm j (hmn.trans hnj) ⟨ih, P (j + 1), hP.adj j, hj1⟩

/-- **Every ray converges** (proof of Proposition 3.14): a cluster point exists by boundedness, and around it, by finite
crossings, the ray can leave a small neighbourhood only through finitely many vertices. -/
theorem IsRay.exists_tendsto (hcross : FiniteCrossings G pos) (hbdd : Bornology.IsBounded (range pos)) {P : ℕ → W}
    (hP : IsRay G P) : ∃ y, Tendsto (fun n => pos (P n)) atTop (𝓝 y) := by
  have hK : IsCompact (closure (range pos)) := hbdd.isCompact_closure
  have hmem : Tendsto (fun n => pos (P n)) atTop (𝓟 (closure (range pos))) :=
    tendsto_principal.2 (Eventually.of_forall fun n => subset_closure ⟨P n, rfl⟩)
  obtain ⟨y, -, hy⟩ := hK.exists_mapClusterPt hmem
  refine ⟨y, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨O, hOo, hyO, hOb, hOfin⟩ := hcross y ε hε
  obtain ⟨m, hm⟩ := hP.exists_forall_notMem hOfin
  obtain ⟨n, hmn, hn⟩ := Filter.frequently_atTop.1 (hy.frequently (hOo.mem_nhds hyO)) m
  exact ⟨n, fun j hj => mem_ball.1 (hOb (hP.mem_of_ge hm hmn hn j hj))⟩

/-- **Equivalent rays have the same limit** (proof of Proposition 3.14): otherwise a small neighbourhood `O` of one limit
would contain a tail of one ray and miss a tail of the other, and the two tails, joined avoiding the finitely many crossing
vertices of `O` (the rays are equivalent), would have to cross. -/
theorem IsRay.eq_of_thirdRay (hcross : FiniteCrossings G pos) {P Q : ℕ → W} (hP : IsRay G P) (hQ : IsRay G Q)
    (h : ThirdRay G P Q) {y y' : Euc d} (hy : Tendsto (fun n => pos (P n)) atTop (𝓝 y))
    (hy' : Tendsto (fun n => pos (Q n)) atTop (𝓝 y')) : y = y' := by
  by_contra hne
  have hε : 0 < dist y y' / 2 := half_pos (dist_pos.2 hne)
  obtain ⟨O, hOo, hyO, hOb, hOfin⟩ := hcross y _ hε
  obtain ⟨m, hm⟩ := hP.sameTail_of_thirdRay hQ h hOfin
  obtain ⟨i, hi⟩ := (eventually_atTop.1 (hy (hOo.mem_nhds hyO)))
  obtain ⟨j, hj⟩ := (eventually_atTop.1 (hy' (ball_mem_nhds y' hε)))
  have hQO : pos (Q (max m j)) ∉ O := by
    intro hO
    have h1 : dist (pos (Q (max m j))) y < dist y y' / 2 := mem_ball.1 (hOb hO)
    have h2 : dist (pos (Q (max m j))) y' < dist y y' / 2 := mem_ball.1 (hj (max m j) (le_max_right _ _))
    have h3 := dist_triangle y (pos (Q (max m j))) y'
    rw [dist_comm] at h1
    linarith
  exact hQO ((hm (max m i) (le_max_left _ _) (max m j) (le_max_left _ _)).mem_of_crossings le_rfl
    (hi (max m i) (le_max_right _ _)))

/-- **The point of an end** (the map `i` of Proposition 3.14): the limit of the positions along a chosen ray of the end; under
finite crossings and bounded positions, every ray of the end converges to it (`tendsto_endPoint`). -/
noncomputable def endPoint (G : SimpleGraph W) (pos : W → Euc d) (ω : Ends G) : Euc d :=
  limUnder atTop fun n => pos ((Quotient.out ω).1 n)

theorem tendsto_endPoint (hcross : FiniteCrossings G pos) (hbdd : Bornology.IsBounded (range pos)) {P : ℕ → W}
    (hP : IsRay G P) : Tendsto (fun n => pos (P n)) atTop (𝓝 (endPoint G pos (Ends.mk P hP))) := by
  set Q := Quotient.out (Ends.mk P hP) with hQdef
  have hQP : ThirdRay G Q.1 P := Quotient.mk_out (s := raySetoid G) (⟨P, hP⟩ : Ray G)
  obtain ⟨y, hy⟩ := hP.exists_tendsto hcross hbdd
  obtain ⟨y', hy'⟩ := Q.2.exists_tendsto hcross hbdd
  have hend : endPoint G pos (Ends.mk P hP) = y' := hy'.limUnder_eq
  rw [hend, Q.2.eq_of_thirdRay hcross hP hQP hy' hy]
  exact hy

/-! ## Proposition 3.14: the condition (3.52) -/

/-- **(3.52) for `endPoint`** (proof of Proposition 3.14): with `O_k` a neighbourhood of the end point of radius `1/(k+1)` with
finitely many crossing vertices, and `V_n` the first `n + 1` vertices of an enumeration together with the crossing vertices of
`O_0, …, O_n`, the component `C_n(ω)` lies in `O_n` and the end points of `E^n_ω` lie in its closure. -/
theorem endLimitCondition_endPoint [Countable W] (hcross : FiniteCrossings G pos)
    (hbdd : Bornology.IsBounded (range pos)) (ω : Ends G) : EndLimitCondition G pos (endPoint G pos) ω := by
  classical
  obtain ⟨P, hP, rfl⟩ := ω.exists_rep
  set y := endPoint G pos (Ends.mk P hP) with hy
  have hPy := tendsto_endPoint hcross hbdd hP
  have : Nonempty W := ⟨P 0⟩
  obtain ⟨e, he⟩ := exists_surjective_nat W
  have hr : ∀ k : ℕ, (0 : ℝ) < 1 / (k + 1) := fun k => by positivity
  choose O hOo hyO hOb hOfin using fun k : ℕ => hcross y (1 / (k + 1)) (hr k)
  set Vset : ℕ → Set W := fun n => e '' Iic n ∪ ⋃ k ∈ Iic n, crossings G pos (O k) with hVset
  have hVfin : ∀ n, (Vset n).Finite := fun n =>
    ((finite_Iic n).image e).union ((finite_Iic n).biUnion fun k _ => hOfin k)
  set Vn : ℕ → Finset W := fun n => (hVfin n).toFinset with hVn
  have hVcoe : ∀ n, (↑(Vn n) : Set W) = Vset n := fun n => (hVfin n).coe_toFinset
  have hVmono : Monotone Vset := fun m n hmn =>
    union_subset_union (image_mono (Iic_subset_Iic.2 hmn)) (biUnion_subset_biUnion_left (Iic_subset_Iic.2 hmn))
  refine ⟨Vn, ⟨fun m n hmn => ?_, fun v => ?_⟩, ?_⟩
  · intro v hv
    rw [← Finset.mem_coe, hVcoe] at hv ⊢
    exact hVmono hmn hv
  · obtain ⟨j, rfl⟩ := he v
    exact ⟨j, by rw [← Finset.mem_coe, hVcoe]; exact Or.inl ⟨j, (Set.mem_Iic.2 le_rfl), rfl⟩⟩
  · -- the oscillation at stage `n` is at most `1/(n+1)`
    have hbound : ∀ n, endOscillation G pos (endPoint G pos) (↑(Vn n)) (Ends.mk P hP) ≤
        ENNReal.ofReal (1 / (n + 1)) := by
      intro n
      set K : Set W := ↑(Vn n) with hK
      have hKfin : K.Finite := (Vn n).finite_toSet
      have hcK : crossings G pos (O n) ⊆ K := by
        intro a ha
        rw [hK, hVcoe]
        exact Or.inr (mem_biUnion (Set.mem_Iic.2 le_rfl) ha)
      -- every vertex of `C_n(ω)` has its position in `O_n`
      have hC : ∀ b ∈ endComponent G K (Ends.mk P hP), pos b ∈ O n := by
        intro b hb
        obtain ⟨m, -, hmC⟩ := eventually_mem_endComponent hKfin hP
        obtain ⟨j, hj⟩ := eventually_atTop.1 (hPy ((hOo n).mem_nhds (hyO n)))
        have hjC := hmC (max m j) (le_max_left _ _)
        exact ((mem_endComponent_iff hKfin hjC b).1 hb).mem_of_crossings hcK (hj _ (le_max_right _ _))
      refine max_le (iSup₂_le fun b hb => ?_) (iSup₂_le fun ω' hω' => ?_)
      · rw [edist_comm, edist_dist]
        exact ENNReal.ofReal_le_ofReal (mem_ball.1 (hOb n (hC b hb))).le
      · obtain ⟨Q, hQ, rfl⟩ := ω'.exists_rep
        obtain ⟨m, -, hmC⟩ := eventually_mem_endComponent hKfin hQ
        have hQO : ∀ j, m ≤ j → pos (Q j) ∈ closedBall y (1 / (n + 1)) := fun j hj => by
          have hj' := hmC j hj
          rw [← hω'] at hj'
          exact ball_subset_closedBall (hOb n (hC _ hj'))
        have hmemc := isClosed_closedBall.mem_of_tendsto (tendsto_endPoint hcross hbdd hQ)
          (eventually_atTop.2 ⟨m, hQO⟩)
        rw [edist_comm, edist_dist]
        exact ENNReal.ofReal_le_ofReal (mem_closedBall.1 hmemc)
    have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) hbound

/-! ## Finite crossings for a tiling graph -/

variable {T : OrthogonalTiling d}

/-- **The crossing step of the proof of Proposition 3.14** for the tiling graph itself: for a locally finite tiling with totally
disconnected singular set, every point has arbitrarily small open neighbourhoods `O` (with `∂O ∩ X = ∅`, Lemma 3.13) with only
finitely many vertices in `O` having a neighbour outside `O`. -/
theorem finiteCrossings_toConductanceGraph (hfin : GraphLocallyFinite T) (hX : IsTotallyDisconnected (singularSet T)) :
    FiniteCrossings (toConductanceGraph T hfin).toSimpleGraph T.pos := by
  intro p ε hε
  obtain ⟨O, hOo, hpO, hOb, hOX⟩ := exists_isOpen_frontier_disjoint (isClosed_singularSet T) hX p hε
  refine ⟨O, hOo, hpO, hOb, ?_⟩
  have hFc : IsCompact (frontier O) :=
    (isBounded_ball.subset hOb).isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hF : (cellsMeeting T (frontier O)).Finite := finite_cellsMeeting_of_isCompact T hFc hOX
  refine (hF.union (hF.biUnion fun f _ => hfin f)).subset ?_
  rintro a ⟨haO, b, hab, hbO⟩
  have hadj : T.adj a b := T.conductanceReal_pos_iff.1 hab
  rcases cellsMeeting_frontier_of_adj T hOo hadj haO hbO with h | h
  · exact Or.inl h
  · exact Or.inr (mem_iUnion₂.2 ⟨b, h, T.toTilingData.adj_symm hadj⟩)

/-- The vertex positions of a bounded tiling are bounded. -/
theorem isBounded_range_tiling_pos (hb : Bornology.IsBounded (⋃ v, (T.cell v).carrier)) :
    Bornology.IsBounded (range T.pos) :=
  hb.subset (range_subset_iff.2 fun v => mem_iUnion.2 ⟨v, interior_subset (T.pos_mem_interior v)⟩)

/-! ## Remark 3.15: the interpolated walk -/

section Interpolation

variable {G : ConductanceGraph W} {x : ℝ≥0 → Option W}

/-- Two interpolations of a trajectory with complete holding intervals agree when their extensions agree at the `∞`-times. -/
lemma interpolation_eq_of_eqOn_none (hhold : HasCompleteHoldingIntervals x) {Z₁ Z₂ : ℝ≥0 → Euc d}
    (h : ∀ r, x r = none → Z₁ r = Z₂ r) (pos : W → Euc d) : interpolation pos x Z₁ = interpolation pos x Z₂ := by
  funext r
  rcases hxr : x r with _ | u
  · rw [interpolation_eq_of_none hxr, interpolation_eq_of_none hxr, h r hxr]
  · obtain ⟨w, s, t, hI, hmem⟩ := hhold r u hxr
    rw [interpolation_eq_of_mem hI hmem, interpolation_eq_of_mem hI hmem]

/-- At an `∞`-time where the modification `X̃` is continuous, its value is the end position of PW-WP4B (the limit of the
positions at nearby vertex times). -/
lemma endModification_eq_endPosition (hx : IsWalkTrajectory G x) (hcross : HasFiniteCrossings G pos)
    (hbdd : Bornology.IsBounded (range pos)) {i : Ends G.toSimpleGraph → Euc d} {t : ℝ≥0} (ht : x t = none)
    (hc : ContinuousAt (endModification G.toSimpleGraph pos i x) t) :
    endModification G.toSimpleGraph pos i x t = endPosition pos x t := by
  have hne : (𝓝[vertexTimes x] t).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (hx.regular.dense.closure_eq ▸ mem_univ t)
  have h1 : Tendsto (vertexPosition pos x) (𝓝[vertexTimes x] t)
      (𝓝 (endModification G.toSimpleGraph pos i x t)) := by
    refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r ⟨v, hv⟩
    simp only [endModification, vertexPosition, hv, Option.elim]
  exact tendsto_nhds_unique h1 (tendsto_endPosition hx hcross hbdd ht)

/-- **Remark 3.15, second claim, pathwise**: if `X̃` is continuous at every `∞`-time, the linear interpolation of the walk
with the values of `X̃` at the `∞`-times is continuous (it is PW-WP4B's continuous interpolation with the end positions). -/
theorem continuous_interpolation_endModification (hx : IsWalkTrajectory G x) (hcross : HasFiniteCrossings G pos)
    (hbdd : Bornology.IsBounded (range pos)) {i : Ends G.toSimpleGraph → Euc d}
    (hc : ∀ t, x t = none → ContinuousAt (endModification G.toSimpleGraph pos i x) t) :
    Continuous (interpolation pos x (endModification G.toSimpleGraph pos i x)) := by
  rw [interpolation_eq_of_eqOn_none hx.regular.hold (Z₂ := endPosition pos x)
    (fun r hr => endModification_eq_endPosition hx hcross hbdd hr (hc r hr)) pos]
  exact continuous_interpolation_endPosition hx hcross hbdd

end Interpolation

end ParameterizedWalk.GraphEnds
