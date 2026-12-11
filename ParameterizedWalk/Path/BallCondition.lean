import ParameterizedWalk.Path.WalkSojourns

/-!
# The ends of a trajectory and the ball condition at `∞`-times (PW-WP4B)

Blueprint W2 Lemma 3.12, Propositions 3.14 and 3.15, in a form that does not mention ends. For a trajectory with
the regularity of a reflected walk (`IsWalkTrajectory`) on a graph whose vertices have positions `pos v ∈ ℝ^d`,
assume

* the positions are bounded, and
* **finite crossings**: every point has arbitrarily small open neighbourhoods `O` such that only finitely many
  vertices in `O` have a neighbour outside `O` (`HasFiniteCrossings`).

For the reference graph of a bounded orthogonal tiling with totally disconnected singular set the second condition
is the crossing argument of the proof of W2 Proposition 3.14 (file `Path/WalkVersion.lean`).

Then at every `∞`-time `t` the positions of the walk at nearby vertex times converge
(`tendsto_endPosition`): two distinct cluster points `L ≠ L'` would give a neighbourhood `O` of `L` with finitely
many crossing vertices; near `t` the walk avoids these (it avoids finite sets near `∞`-times) and visits both `O`
and the complement of `O`, so it would skip the finite set separating them, which [GS25, Lemma 3.12] forbids. The
limit `endPosition pos x t` is the point `i(ω_t)` of the end of the walk at time `t` (W2 Proposition 3.14, [GS25,
Proposition 5.3]); no ends are needed. The ball condition of `continuous_interpolation` follows
(`ballConditionAt_endPosition`), hence **the interpolation with the end positions at the `∞`-times is continuous**
(`continuous_interpolation_endPosition`, W2 Proposition 3.15).
-/

open MeasureTheory Filter Topology Set Metric
open scoped NNReal ENNReal

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk

universe u

variable {d : ℕ} {V : Type u}

/-! ## Crossing sets -/

/-- The vertices with position in `O` that have a neighbour with position outside `O`. -/
def crossingSet (G : ConductanceGraph V) (pos : V → Euc d) (O : Set (Euc d)) : Set V :=
  {a | pos a ∈ O ∧ ∃ b, G.toSimpleGraph.Adj a b ∧ pos b ∉ O}

/-- **Finite crossings**: every point has arbitrarily small open neighbourhoods with finitely many crossing
vertices. -/
def HasFiniteCrossings (G : ConductanceGraph V) (pos : V → Euc d) : Prop :=
  ∀ (p : Euc d) (ε : ℝ), 0 < ε → ∃ O : Set (Euc d), IsOpen O ∧ p ∈ O ∧ O ⊆ ball p ε ∧
    (crossingSet G pos O).Finite

/-- A walk from a vertex with position in `O` to one with position outside `O` passes through a crossing
vertex. -/
theorem exists_mem_support_crossingSet {G : ConductanceGraph V} {pos : V → Euc d} {O : Set (Euc d)}
    {a b : V} (p : G.toSimpleGraph.Walk a b) (ha : pos a ∈ O) (hb : pos b ∉ O) :
    ∃ u ∈ p.support, u ∈ crossingSet G pos O := by
  obtain ⟨u, hu, huO, v, huv, hvO⟩ := exists_mem_support_adj_not_of_walk (fun v => pos v ∈ O) p ha hb
  exact ⟨u, hu, huO, v, huv, hvO⟩

/-- Same, from outside to inside. -/
theorem exists_mem_support_crossingSet' {G : ConductanceGraph V} {pos : V → Euc d} {O : Set (Euc d)}
    {a b : V} (p : G.toSimpleGraph.Walk a b) (ha : pos a ∉ O) (hb : pos b ∈ O) :
    ∃ u ∈ p.support, u ∈ crossingSet G pos O := by
  obtain ⟨u, hu, hC⟩ := exists_mem_support_crossingSet p.reverse hb ha
  rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hu
  exact ⟨u, hu, hC⟩

/-! ## The end position at an `∞`-time -/

/-- The position of the walk at a vertex time (junk `0` at `∞`-times). -/
def vertexPosition (pos : V → Euc d) (x : ℝ≥0 → Option V) (r : ℝ≥0) : Euc d :=
  (x r).elim 0 pos

/-- The vertex times of a trajectory. -/
def vertexTimes (x : ℝ≥0 → Option V) : Set ℝ≥0 := {r | ∃ v, x r = some v}

/-- **The end position** `i(ω_t)` at time `t`: the limit of the positions at vertex times `r → t`
(W2 Proposition 3.14; [GS25, Proposition 5.3]); junk where the limit does not exist. -/
noncomputable def endPosition (pos : V → Euc d) (x : ℝ≥0 → Option V) (t : ℝ≥0) : Euc d :=
  limUnder (𝓝[vertexTimes x] t) (vertexPosition pos x)

lemma vertexPosition_of_eq {pos : V → Euc d} {x : ℝ≥0 → Option V} {r : ℝ≥0} {v : V}
    (h : x r = some v) : vertexPosition pos x r = pos v := by
  simp [vertexPosition, h]

/-- Between two times of a ball of `ℝ≥0`, the ball. -/
lemma mem_ball_of_mem_Icc {t r₁ r₂ u : ℝ≥0} {δ : ℝ} (h₁ : r₁ ∈ ball t δ) (h₂ : r₂ ∈ ball t δ)
    (hu : u ∈ Icc r₁ r₂) : u ∈ ball t δ := by
  rw [mem_ball, NNReal.dist_eq] at h₁ h₂ ⊢
  have hu1 : (r₁ : ℝ) ≤ u := NNReal.coe_le_coe.2 hu.1
  have hu2 : (u : ℝ) ≤ r₂ := NNReal.coe_le_coe.2 hu.2
  rw [abs_lt] at h₁ h₂ ⊢
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

section Ends

variable {G : ConductanceGraph V} {pos : V → Euc d} {x : ℝ≥0 → Option V}

/-- Near an `∞`-time a regular walk trajectory has no two distinct cluster points of positions. -/
theorem eq_of_mapClusterPt (hx : IsWalkTrajectory G x) (hcross : HasFiniteCrossings G pos) {t : ℝ≥0}
    (ht : x t = none) {L L' : Euc d} (hL : MapClusterPt L (𝓝[vertexTimes x] t) (vertexPosition pos x))
    (hL' : MapClusterPt L' (𝓝[vertexTimes x] t) (vertexPosition pos x)) : L = L' := by
  classical
  by_contra hne
  have hε : 0 < dist L L' / 2 := half_pos (dist_pos.2 hne)
  obtain ⟨O, hOo, hLO, hOb, hfin⟩ := hcross L _ hε
  -- near `t` the walk avoids the crossing vertices
  obtain ⟨δ, hδ, hδX⟩ := Metric.eventually_nhds_iff.1 (hx.avoids t ht hfin.toFinset)
  -- `L'` is outside the closure of `O`
  have hL'O : L' ∉ closure O := by
    intro hmem
    have h1 : dist L' L ≤ dist L L' / 2 :=
      mem_closedBall.1 ((closure_mono hOb).trans closure_ball_subset_closedBall hmem)
    rw [dist_comm] at h1
    linarith
  have hnear : ∀ᶠ r in 𝓝[vertexTimes x] t, r ∈ ball t δ ∧ r ∈ vertexTimes x :=
    Filter.mem_of_superset (inter_mem_nhdsWithin (vertexTimes x) (ball_mem_nhds t hδ))
      fun r hr => ⟨hr.2, hr.1⟩
  obtain ⟨r₁, hO₁, hr₁, hv₁⟩ := ((mapClusterPt_iff_frequently.1 hL O (hOo.mem_nhds hLO)).and_eventually
    hnear).exists
  obtain ⟨r₂, hO₂, hr₂, hv₂⟩ := ((mapClusterPt_iff_frequently.1 hL' _
    (isClosed_closure.isOpen_compl.mem_nhds hL'O)).and_eventually hnear).exists
  obtain ⟨a, ha⟩ := hv₁
  obtain ⟨b, hb⟩ := hv₂
  rw [vertexPosition_of_eq ha] at hO₁
  rw [vertexPosition_of_eq hb] at hO₂
  have hbO : pos b ∉ O := fun h => hO₂ (subset_closure h)
  rcases le_total r₁ r₂ with h12 | h21
  · obtain ⟨u, hu, c, hc, hXu⟩ := hx.separators r₁ r₂ a b hfin.toFinset h12 ha hb fun p => by
      obtain ⟨u, hu, hC⟩ := exists_mem_support_crossingSet p hO₁ hbO
      exact ⟨u, hu, hfin.mem_toFinset.2 hC⟩
    exact hδX (mem_ball_of_mem_Icc hr₁ hr₂ hu) ⟨c, hc, hXu.symm⟩
  · obtain ⟨u, hu, c, hc, hXu⟩ := hx.separators r₂ r₁ b a hfin.toFinset h21 hb ha fun p => by
      obtain ⟨u, hu, hC⟩ := exists_mem_support_crossingSet' p hbO hO₁
      exact ⟨u, hu, hfin.mem_toFinset.2 hC⟩
    exact hδX (mem_ball_of_mem_Icc hr₂ hr₁ hu) ⟨c, hc, hXu.symm⟩

/-- **The positions converge at every `∞`-time** (W2 Proposition 3.14: every ray converges and equivalent rays
have the same limit; [GS25, Proposition 5.3]), to the end position. -/
theorem tendsto_endPosition (hx : IsWalkTrajectory G x) (hcross : HasFiniteCrossings G pos)
    (hbdd : Bornology.IsBounded (range pos)) {t : ℝ≥0} (ht : x t = none) :
    Tendsto (vertexPosition pos x) (𝓝[vertexTimes x] t) (𝓝 (endPosition pos x t)) := by
  have hne : (𝓝[vertexTimes x] t).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (hx.regular.dense.closure_eq ▸ mem_univ t)
  have hK : IsCompact (closure (range pos)) := hbdd.isCompact_closure
  have hmem : ∀ᶠ r in 𝓝[vertexTimes x] t, vertexPosition pos x r ∈ closure (range pos) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    obtain ⟨v, hv⟩ := hr
    rw [vertexPosition_of_eq hv]
    exact subset_closure ⟨v, rfl⟩
  obtain ⟨L, -, hL⟩ := hK.exists_mapClusterPt (f := 𝓝[vertexTimes x] t) (u := vertexPosition pos x)
    (le_principal_iff.2 hmem)
  have hlim : Tendsto (vertexPosition pos x) (𝓝[vertexTimes x] t) (𝓝 L) :=
    hK.tendsto_nhds_of_unique_mapClusterPt hmem fun L' _ hL' => eq_of_mapClusterPt hx hcross ht hL' hL
  rwa [endPosition, hlim.limUnder_eq]

/-- **The ball condition at every `∞`-time** for the end positions (the proof of W2 Proposition 3.15). -/
theorem ballConditionAt_endPosition (hx : IsWalkTrajectory G x) (hcross : HasFiniteCrossings G pos)
    (hbdd : Bornology.IsBounded (range pos)) {t : ℝ≥0} (ht : x t = none) :
    BallConditionAt pos x (endPosition pos x) t := by
  classical
  intro ε hε
  obtain ⟨O, hOo, hZO, hOb, hfin⟩ := hcross (endPosition pos x t) (ε / 2) (half_pos hε)
  have h1 : ∀ᶠ r in 𝓝 t, x r ∉ some '' (hfin.toFinset : Set V) := hx.avoids t ht hfin.toFinset
  have h2 : ∀ᶠ r in 𝓝 t, r ∈ vertexTimes x → vertexPosition pos x r ∈ O :=
    eventually_nhdsWithin_iff.1 (tendsto_endPosition hx hcross hbdd ht (hOo.mem_nhds hZO))
  obtain ⟨δ, hδ, hδX⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  filter_upwards [ball_mem_nhds t hδ] with r hr
  refine ⟨fun hrn => ?_, fun v w s' t' hI hmem => ?_⟩
  · -- the end position at a nearby `∞`-time
    have hlim := tendsto_endPosition hx hcross hbdd hrn
    have hball : ∀ᶠ r' in 𝓝[vertexTimes x] r, vertexPosition pos x r' ∈ closedBall
        (endPosition pos x t) (ε / 2) := by
      obtain ⟨δ', hδ', hsub⟩ := Metric.isOpen_iff.1 isOpen_ball r hr
      filter_upwards [inter_mem_nhdsWithin _ (ball_mem_nhds r hδ')] with r' hr'
      exact ball_subset_closedBall (hOb ((hδX (hsub hr'.2)).2 hr'.1))
    have : (𝓝[vertexTimes x] r).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (hx.regular.dense.closure_eq ▸ mem_univ r)
    have := isClosed_closedBall.mem_of_tendsto hlim hball
    exact lt_of_le_of_lt (mem_closedBall.1 this) (half_lt_self hε)
  · have hxr : x r = some v := hI.eq_some hmem
    have hvO : pos v ∈ O := by
      have := (hδX hr).2 ⟨v, hxr⟩
      rwa [vertexPosition_of_eq hxr] at this
    have hvC : v ∉ crossingSet G pos O := fun hC => (hδX hr).1 ⟨v, hfin.mem_toFinset.2 hC, hxr.symm⟩
    have hwO : pos w ∈ O := by
      by_contra hwO
      exact hvC ⟨hvO, w, hx.adj v w s' t' hI, hwO⟩
    exact ⟨(mem_ball.1 (hOb hvO)).trans (half_lt_self hε), (mem_ball.1 (hOb hwO)).trans (half_lt_self hε)⟩

/-- **W2 Proposition 3.15**: the interpolation with the end positions at the `∞`-times is continuous. -/
theorem continuous_interpolation_endPosition (hx : IsWalkTrajectory G x)
    (hcross : HasFiniteCrossings G pos) (hbdd : Bornology.IsBounded (range pos)) :
    Continuous (interpolation pos x (endPosition pos x)) :=
  continuous_interpolation hx.regular.hold hx.chain fun _ ht =>
    ballConditionAt_endPosition hx hcross hbdd ht

end Ends

end ParameterizedWalk
