import ParameterizedWalk.Ends.Rays
import ParameterizedWalk.Path.BallCondition

/-!
# The end of the reflected walk at an `∞`-time ([GS25, Proposition 5.3]) and Lemma 3.12 — packet PW2-E

Revised paper (L. Bonanno, 7 Dec 2026), §3.5, PDF p. 24. The walk reflected off of `∞` takes values in `V ∪ {∞}` (`Option V`,
`none = ∞`); the paper refines `∞` into the ends of the graph: "Let `T_∞` be the set of times where `(X_t)` takes value in the
set of ends of `G`" (Lemma 3.12, via [GS25, Proposition 5.3]). Here, pathwise, for a trajectory `x` with the regularity of a
reflected walk (`IsWalkTrajectory`, which holds almost surely for every reflected walk on a countable, connected, locally finite
graph: `ae_isWalkTrajectory`):

* `walkDirection G x t`: near an `∞`-time `t` the walk avoids every finite `K` and never jumps between components of `G - K`
  ([GS25, Lemmas 3.11(2), 3.12]); the components of the vertices visited near `t` form a direction (`isDirection_walkDirection`);
* `IsWalkEndAt G x t ω`: the property (G2) of blueprint W2 §3.5 ([GS25, Proposition 5.3]): for every finite `K`, near `t` every
  vertex visited lies in `C_K(ω)`; `existsUnique_isWalkEndAt`: at every `∞`-time exactly one end has it, `walkEnd G x t`;
* `endModification G pos i x`: the modification `X̃` of Lemma 3.12 (`X̃_t = pos(X_t)` at vertex times, `i(ω_t)` at `∞`-times);
* `continuousAt_endModification`: **Lemma 3.12, pathwise**: under (3.52), `X̃` is continuous at every `∞`-time;
  `ae_continuousAt_endModification`: the almost sure statement for every reflected walk.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set Metric
open scoped NNReal ENNReal

namespace ParameterizedWalk.GraphEnds

open BouRabeeGwynne ReflectedWalk ParameterizedWalk

universe u

variable {d : ℕ} {V : Type u}

/-! ## The direction of the walk at an `∞`-time -/

/-- The direction of the trajectory `x` at time `t`: for each `K`, the vertices joined avoiding `K` to every vertex visited at
times close to `t`. At an `∞`-time of a regular trajectory these are the components of `G - K` containing the vertices visited
near `t` (`isDirection_walkDirection`). -/
def walkDirection (G : SimpleGraph V) (x : ℝ≥0 → Option V) (t : ℝ≥0) (K : Set V) : Set V :=
  {b | ∀ᶠ s in 𝓝 t, ∀ a, x s = some a → JoinedAvoiding G K a b}

section Pathwise

variable {G : ConductanceGraph V} {x : ℝ≥0 → Option V}

/-- Near an `∞`-time, any two vertices visited are joined avoiding `K`, for every finite `K` ([GS25, Lemmas 3.11(2), 3.12]):
the walk avoids `K` near `t`, and it cannot pass between two components of `G - K` without visiting `K`. -/
theorem exists_ball_joinedAvoiding (hx : IsWalkTrajectory G x) {t : ℝ≥0} (ht : x t = none) {K : Set V}
    (hK : K.Finite) : ∃ δ > 0, ∀ s ∈ ball t δ, ∀ s' ∈ ball t δ, ∀ a b, x s = some a → x s' = some b →
      JoinedAvoiding G.toSimpleGraph K a b := by
  classical
  obtain ⟨δ, hδ, hδX⟩ := Metric.eventually_nhds_iff.1 (hx.avoids t ht hK.toFinset)
  have hnot : ∀ s ∈ ball t δ, ∀ a, x s = some a → a ∉ K := fun s hs a ha haK =>
    hδX hs ⟨a, hK.mem_toFinset.2 haK, ha.symm⟩
  have key : ∀ s ∈ ball t δ, ∀ s' ∈ ball t δ, s ≤ s' → ∀ a b, x s = some a → x s' = some b →
      JoinedAvoiding G.toSimpleGraph K a b := by
    intro s hs s' hs' hss' a b ha hb
    by_contra hJ
    have hsep : ∀ p : G.toSimpleGraph.Walk a b, ∃ v ∈ p.support, v ∈ hK.toFinset := by
      intro p
      by_contra hp
      push Not at hp
      exact hJ ⟨p, fun v hv hvK => hp v hv (hK.mem_toFinset.2 hvK)⟩
    obtain ⟨u, hu, c, hc, hxu⟩ := hx.separators s s' a b hK.toFinset hss' ha hb hsep
    exact hδX (mem_ball_of_mem_Icc hs hs' hu) ⟨c, hc, hxu.symm⟩
  refine ⟨δ, hδ, fun s hs s' hs' a b ha hb => ?_⟩
  rcases le_total s s' with h | h
  · exact key s hs s' hs' h a b ha hb
  · exact (key s' hs' s hs h b a hb ha).symm

/-- In every neighbourhood of every time there is a vertex time (vertex times are dense). -/
lemma exists_vertexTime_of_eventually (hx : IsWalkTrajectory G x) {t : ℝ≥0} {p : ℝ≥0 → Prop}
    (hp : ∀ᶠ s in 𝓝 t, p s) : ∃ s a, p s ∧ x s = some a := by
  obtain ⟨U, hUp, hUo, htU⟩ := _root_.eventually_nhds_iff.1 hp
  obtain ⟨s, ⟨a, ha⟩, hsU⟩ := hx.regular.dense.exists_mem_open hUo ⟨t, htU⟩
  exact ⟨s, a, hUp s hsU, ha⟩

/-- A vertex visited within the ball of `exists_ball_joinedAvoiding` belongs to the walk's direction. -/
lemma mem_walkDirection_of_mem_ball {t : ℝ≥0} {K : Set V} {δ : ℝ}
    (hδ : ∀ s ∈ ball t δ, ∀ s' ∈ ball t δ, ∀ a b, x s = some a → x s' = some b → JoinedAvoiding G.toSimpleGraph K a b)
    {s : ℝ≥0} (hs : s ∈ ball t δ) {b : V} (hb : x s = some b) : b ∈ walkDirection G.toSimpleGraph x t K := by
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (pos_of_mem_ball hs))] with s' hs' a ha
  exact hδ s' hs' s hs a b ha hb

/-- **At an `∞`-time the components of the visited vertices form a direction.** -/
theorem isDirection_walkDirection (hx : IsWalkTrajectory G x) {t : ℝ≥0} (ht : x t = none) :
    IsDirection G.toSimpleGraph (walkDirection G.toSimpleGraph x t) := by
  refine ⟨fun K hK => ?_, fun K hK a ha b => ?_, fun K K' _ hKK' b hb => ?_⟩
  · obtain ⟨δ, hδ, hδJ⟩ := exists_ball_joinedAvoiding hx ht hK
    obtain ⟨s, a, hs, ha⟩ := exists_vertexTime_of_eventually hx (isOpen_ball.mem_nhds (mem_ball_self hδ))
    exact ⟨a, mem_walkDirection_of_mem_ball hδJ hs ha⟩
  · constructor
    · intro hb
      obtain ⟨s, c, ⟨hsa, hsb⟩, hc⟩ := exists_vertexTime_of_eventually hx (ha.and hb)
      exact (hsa c hc).symm.trans (hsb c hc)
    · intro hab
      filter_upwards [ha] with s hs c hc using (hs c hc).trans hab
  · filter_upwards [hb] with s hs c hc using (hs c hc).mono hKK'

end Pathwise

/-! ## The end of the walk at an `∞`-time: [GS25, Proposition 5.3] -/

/-- **The end `ω` of the trajectory at time `t`** (the property (G2) of blueprint W2 §3.5, [GS25, Proposition 5.3]): for every
finite set `K` of vertices, every vertex visited at times close enough to `t` lies in the component `C_K(ω)` of `G - K`. For an
exhaustion `(V_n)` this is the printed "for every `n` there is `ε > 0` with `X_s ∈ C_n(ω) ∪ {∞}` for `s ∈ (t - ε, t + ε)`". -/
def IsWalkEndAt (G : SimpleGraph V) (x : ℝ≥0 → Option V) (t : ℝ≥0) (ω : Ends G) : Prop :=
  ∀ K : Set V, K.Finite → ∀ᶠ s in 𝓝 t, ∀ a, x s = some a → a ∈ endComponent G K ω

open Classical in
/-- The end of the trajectory at an `∞`-time ([GS25, Proposition 5.3]; `existsUnique_isWalkEndAt`), `none` if there is none. -/
noncomputable def walkEnd (G : SimpleGraph V) (x : ℝ≥0 → Option V) (t : ℝ≥0) : Option (Ends G) :=
  if h : ∃ ω, IsWalkEndAt G x t ω then some h.choose else none

/-- **The modification `X̃` of Lemma 3.12**: `X̃_t = X_t` (the position of the vertex) away from the `∞`-times, and
`X̃_t = i(X_t)` at the `∞`-times, where `X_t = walkEnd G x t` is the end of the walk ([GS25, Proposition 5.3]); junk `0` if the
walk has no end at an `∞`-time (almost surely never: `existsUnique_isWalkEndAt`). -/
noncomputable def endModification (G : SimpleGraph V) (pos : V → Euc d) (i : Ends G → Euc d) (x : ℝ≥0 → Option V)
    (t : ℝ≥0) : Euc d :=
  (x t).elim ((walkEnd G x t).elim 0 i) pos

section Pathwise

variable {G : ConductanceGraph V} {x : ℝ≥0 → Option V}

/-- **[GS25, Proposition 5.3], pathwise**: at every `∞`-time of a regular trajectory on a graph with countably many vertices
there is exactly one end `ω_t` with the property (G2). The exceptional set is that of `IsWalkTrajectory`, which does not depend
on the exhaustion (blueprint W2 (G2), R2-W2#06). -/
theorem existsUnique_isWalkEndAt [Countable V] (hx : IsWalkTrajectory G x) {t : ℝ≥0} (ht : x t = none) :
    ∃! ω, IsWalkEndAt G.toSimpleGraph x t ω := by
  obtain ⟨ω, hω⟩ := (isDirection_walkDirection hx ht).exists_end
  refine ⟨ω, fun K hK => ?_, fun ω' hω' => ?_⟩
  · obtain ⟨δ, hδ, hδJ⟩ := exists_ball_joinedAvoiding hx ht hK
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with s hs a ha
    rw [hω K hK]
    exact mem_walkDirection_of_mem_ball hδJ hs ha
  · refine Ends.eq_of_forall_inter_nonempty fun K hK => ?_
    obtain ⟨δ, hδ, hδJ⟩ := exists_ball_joinedAvoiding hx ht hK
    obtain ⟨s, a, ⟨has, hs⟩, ha⟩ := exists_vertexTime_of_eventually hx
      ((hω' K hK).and (isOpen_ball.mem_nhds (mem_ball_self hδ)))
    refine ⟨a, has a ha, ?_⟩
    rw [hω K hK]
    exact mem_walkDirection_of_mem_ball hδJ hs ha

lemma walkEnd_eq_some [Countable V] (hx : IsWalkTrajectory G x) {t : ℝ≥0} (ht : x t = none) {ω : Ends G.toSimpleGraph}
    (hω : IsWalkEndAt G.toSimpleGraph x t ω) : walkEnd G.toSimpleGraph x t = some ω := by
  have h : ∃ ω, IsWalkEndAt G.toSimpleGraph x t ω := ⟨ω, hω⟩
  simp only [walkEnd, h, ↓reduceDIte, Option.some_inj]
  exact (existsUnique_isWalkEndAt hx ht).unique h.choose_spec hω

/-- The end of the walk at an `∞`-time, with its property (G2). -/
lemma exists_walkEnd_eq [Countable V] (hx : IsWalkTrajectory G x) {t : ℝ≥0} (ht : x t = none) :
    ∃ ω, walkEnd G.toSimpleGraph x t = some ω ∧ IsWalkEndAt G.toSimpleGraph x t ω := by
  obtain ⟨ω, hω, -⟩ := existsUnique_isWalkEndAt hx ht
  exact ⟨ω, walkEnd_eq_some hx ht hω, hω⟩

end Pathwise

/-! ## Lemma 3.12 -/

/-- `(V_n)` is a sequence of finite sets of vertices increasing to `V`. -/
def IsExhaustion (Vn : ℕ → Finset V) : Prop := Monotone Vn ∧ ∀ v, ∃ n, v ∈ Vn n

/-- `E^n_ω = {ω' : C_n(ω) = C_n(ω')}` for the finite set `K = V_n` (PDF p. 24). -/
def endFiber (G : SimpleGraph V) (K : Set V) (ω : Ends G) : Set (Ends G) :=
  {ω' | endComponent G K ω = endComponent G K ω'}

/-- The quantity of (3.52): `max(sup_{x ∈ C_n(ω)} |i(ω) - x|, sup_{ω' ∈ E^n_ω} |i(ω) - i(ω')|)`, for `K = V_n`, in `[0, ∞]`
(vertices are points `pos x` of `ℝ^d`). -/
noncomputable def endOscillation (G : SimpleGraph V) (pos : V → Euc d) (i : Ends G → Euc d) (K : Set V) (ω : Ends G) :
    ℝ≥0∞ :=
  max (⨆ x ∈ endComponent G K ω, edist (i ω) (pos x)) (⨆ ω' ∈ endFiber G K ω, edist (i ω) (i ω'))

/-- **The condition (3.52)** on `i : Ends(G) → ℝ^d` at the end `ω`: for some sequence of finite sets of vertices increasing to
`V`, `lim_n max(sup_{x ∈ C_n(ω)} |i(ω) - x|, sup_{ω' ∈ E^n_ω} |i(ω) - i(ω')|) = 0`. -/
def EndLimitCondition (G : SimpleGraph V) (pos : V → Euc d) (i : Ends G → Euc d) (ω : Ends G) : Prop :=
  ∃ Vn : ℕ → Finset V, IsExhaustion Vn ∧ Tendsto (fun n => endOscillation G pos i ↑(Vn n) ω) atTop (𝓝 0)

lemma edist_le_endOscillation_of_mem {G : SimpleGraph V} {pos : V → Euc d} {i : Ends G → Euc d} {K : Set V}
    {ω : Ends G} {a : V} (ha : a ∈ endComponent G K ω) : edist (i ω) (pos a) ≤ endOscillation G pos i K ω :=
  (le_iSup₂ (f := fun x (_ : x ∈ endComponent G K ω) => edist (i ω) (pos x)) a ha).trans (le_max_left _ _)

lemma edist_le_endOscillation_of_fiber {G : SimpleGraph V} {pos : V → Euc d} {i : Ends G → Euc d} {K : Set V}
    {ω ω' : Ends G} (h : ω' ∈ endFiber G K ω) : edist (i ω) (i ω') ≤ endOscillation G pos i K ω :=
  (le_iSup₂ (f := fun ω' (_ : ω' ∈ endFiber G K ω) => edist (i ω) (i ω')) ω' h).trans (le_max_right _ _)

section Pathwise

variable {G : ConductanceGraph V} {x : ℝ≥0 → Option V}

/-- **Lemma 3.12, pathwise**: if `i` satisfies (3.52) at every end, the modification `X̃` of a regular trajectory is continuous
at every `∞`-time. Near `t` the vertices visited lie in `C_n(ω_t)`, and the ends at nearby `∞`-times lie in `E^n_{ω_t}` (a
vertex time between them lies in both components, blueprint W2 (3.66)–(3.67)). -/
theorem continuousAt_endModification [Countable V] (hx : IsWalkTrajectory G x) (pos : V → Euc d)
    (i : Ends G.toSimpleGraph → Euc d) (hi : ∀ ω, EndLimitCondition G.toSimpleGraph pos i ω) {t : ℝ≥0}
    (ht : x t = none) : ContinuousAt (endModification G.toSimpleGraph pos i x) t := by
  obtain ⟨ω, hωt, hω⟩ := exists_walkEnd_eq hx ht
  have hXt : endModification G.toSimpleGraph pos i x t = i ω := by
    simp only [endModification, ht, Option.elim, hωt]
  rw [ContinuousAt, hXt, EMetric.tendsto_nhds]
  intro ε hε
  obtain ⟨Vn, -, hlim⟩ := hi ω
  have hε' : 0 < min (ε / 2) 1 := lt_min (ENNReal.half_pos hε.ne') one_pos
  obtain ⟨n, hn⟩ := ((ENNReal.tendsto_nhds_zero.1 hlim) _ hε').exists
  set K : Set V := ↑(Vn n) with hK
  have hKfin : K.Finite := (Vn n).finite_toSet
  have hlt : endOscillation G.toSimpleGraph pos i K ω < ε := by
    refine lt_of_le_of_lt hn ?_
    rcases eq_or_ne ε ⊤ with h | h
    · rw [h]
      exact lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top
    · exact lt_of_le_of_lt (min_le_left _ _) (ENNReal.half_lt_self hε.ne' h)
  obtain ⟨δ, hδ, hδX⟩ := Metric.eventually_nhds_iff.1 (hω K hKfin)
  filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
  rw [edist_comm]
  rcases hxs : x s with _ | a
  · -- a nearby `∞`-time: its end is in `E^n_ω`
    obtain ⟨ω', hω's, hω'⟩ := exists_walkEnd_eq hx hxs
    have hXs : endModification G.toSimpleGraph pos i x s = i ω' := by
      simp only [endModification, hxs, Option.elim, hω's]
    rw [hXs]
    obtain ⟨q, a, ⟨hq', hqt⟩, ha⟩ := exists_vertexTime_of_eventually hx
      ((hω' K hKfin).and (isOpen_ball.mem_nhds hs))
    have hfib : ω' ∈ endFiber G.toSimpleGraph K ω :=
      endComponent_eq_of_mem hKfin (hδX hqt a ha) (hq' a ha)
    exact lt_of_le_of_lt (edist_le_endOscillation_of_fiber hfib) hlt
  · -- a nearby vertex time: the vertex is in `C_n(ω)`
    have hXs : endModification G.toSimpleGraph pos i x s = pos a := by
      simp only [endModification, hxs, Option.elim]
    rw [hXs]
    exact lt_of_le_of_lt (edist_le_endOscillation_of_mem (hδX hs a hxs)) hlt

end Pathwise

section Walk

variable {G : ConductanceGraph V} {w : V → ℝ} {hmin : G.EnergyMinimizer} {𝓧 : ProcessFamily V}

/-- On a graph with at most one vertex a reflected walk has almost surely no `∞`-time: right after an `∞`-time it would avoid the
only vertex on an interval, where vertex times are dense. -/
lemma ae_forall_ne_none_of_subsingleton [Subsingleton V] (h : IsReflectedWalk G w hmin 𝓧) (z : V) :
    ∀ᵐ ω ∂𝓧.P z, ∀ t, 𝓧.trajectory ω t ≠ none := by
  filter_upwards [ae_rightRegular_of_isReflectedWalk h z, ae_dense_of_isReflectedWalk h z] with ω hreg hdense
  intro t ht
  obtain ⟨ε, hε, hεX⟩ := hreg.2 t ht z
  obtain ⟨s, ⟨v, hv⟩, hs⟩ := hdense.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 (lt_add_of_pos_right t hε))
  exact hεX s hs (by rw [hv, Subsingleton.elim v z])

/-- **Lemma 3.12, almost surely**: for a reflected walk (any rate function) on a countable, connected, locally finite graph,
almost surely at every `∞`-time the walk has a unique end ([GS25, Proposition 5.3]) and, if `i` satisfies (3.52) at every end,
the modification `X̃` is continuous there. -/
theorem ae_continuousAt_endModification [Countable V] (h : IsReflectedWalk G w hmin 𝓧)
    (hG : G.toSimpleGraph.Connected) (hlf : ∀ v, {u | G.toSimpleGraph.Adj v u}.Finite) (pos : V → Euc d)
    (i : Ends G.toSimpleGraph → Euc d) (hi : ∀ ω, EndLimitCondition G.toSimpleGraph pos i ω) (z : V) :
    ∀ᵐ ω ∂𝓧.P z, ∀ t, 𝓧.trajectory ω t = none →
      (∃ e, walkEnd G.toSimpleGraph (𝓧.trajectory ω) t = some e ∧ IsWalkEndAt G.toSimpleGraph (𝓧.trajectory ω) t e ∧
        ∀ e', IsWalkEndAt G.toSimpleGraph (𝓧.trajectory ω) t e' → e' = e) ∧
        ContinuousAt (endModification G.toSimpleGraph pos i (𝓧.trajectory ω)) t := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · filter_upwards [ae_forall_ne_none_of_subsingleton h z] with ω hω t ht using absurd ht (hω t)
  · filter_upwards [ae_isWalkTrajectory h hG hlf z] with ω hω t ht
    obtain ⟨e, he, hu⟩ := existsUnique_isWalkEndAt hω ht
    exact ⟨⟨e, walkEnd_eq_some hω ht he, he, hu⟩, continuousAt_endModification hω pos i hi ht⟩

end Walk

end ParameterizedWalk.GraphEnds
