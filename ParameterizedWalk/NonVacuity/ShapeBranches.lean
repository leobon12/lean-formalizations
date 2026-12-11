import ParameterizedWalk.NonVacuity.QuasiUniformNet

/-!
# Non-vacuity of the shape branches of Theorems 1.9, 1.10, 1.14 with `X_n ≠ ∅` (PW-SHAPE)

For every `d ≥ 2`: `U` the unit ball, `D` the ball of radius `2`, `G` the clipped Voronoi tessellations of quasi-uniform radial
nets (`exists_isTilingSequenceFor_shapeCondition_singularSet_eq`), with `X_n = {0} ⊆ U`, and the other data of
`ParameterizedWalk/NonVacuity/Hypotheses.lean`: `μ = λ|_D` with its PCAF `t ∧ τ_D`, a start selection `s`, and `u_C ≡ 0` for
Theorem 1.14.

* `theorem19_shape_hypotheses`, `theorem110_shape_hypotheses`, `theorem114_shape_hypotheses`: the conjunction of all hypotheses
  of each statement, in its shape branch, is satisfiable with a nonempty, totally disconnected singular set inside `U` and
  infinitely many cells;
* `theorem19_shape_applies`, `theorem110_shape_applies`, `theorem114_shape_applies`: each frozen statement applied to these
  witnesses, through its shape branch. As in `Hypotheses.lean`, these are not results about the walks: they assume the statement.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk

variable {d : ℕ}

/-- A tiling with nonempty singular set has infinitely many cells. -/
theorem infinite_V_of_singularSet_nonempty {T : OrthogonalTiling d} (h : (singularSet T).Nonempty) : Infinite T.V := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  exact h.ne_empty (singularSet_eq_empty_of_finite T)

/-- All tiling hypotheses of the shape branches, for the balls and the quasi-uniform Voronoi tessellations. -/
theorem exists_shape_walk_witness (hd : 2 ≤ d) :
    ∃ (G : ℕ → OrthogonalTiling d) (s : (n : ℕ) → Euc d →
        closedCellsMeeting (G n) (Metric.ball (0 : Euc d) 1)),
      IsTilingSequenceFor G (Metric.ball (0 : Euc d) 2) ∧ ShapeCondition G ∧
      (∀ n, singularSet (G n) = {0}) ∧ IsStartSelection G (Metric.ball (0 : Euc d) 1) s := by
  obtain ⟨G, hG, hshape, hX⟩ := exists_isTilingSequenceFor_shapeCondition_singularSet_eq (d := d) hd
    (Metric.isBounded_ball (x := (0 : Euc d)) (r := 2))
  obtain ⟨s, hs⟩ := exists_isStartSelection hG hd Metric.isOpen_ball
    ⟨0, Metric.mem_ball_self one_pos⟩ (Metric.ball_subset_ball one_le_two)
  exact ⟨G, s, hG, hshape, hX, hs⟩

/-- The singular set `{0}` is nonempty, totally disconnected, inside the unit ball, and forces infinitely many cells. -/
theorem singularSet_properties_of_eq {T : OrthogonalTiling d} (hX : singularSet T = {0}) :
    (singularSet T).Nonempty ∧ IsTotallyDisconnected (singularSet T) ∧
      singularSet T ⊆ Metric.ball (0 : Euc d) 1 ∧ Infinite T.V := by
  have hne : (singularSet T).Nonempty := by
    rw [hX]
    exact singleton_nonempty _
  refine ⟨hne, ?_, ?_, infinite_V_of_singularSet_nonempty hne⟩
  · rw [hX]
    exact isTotallyDisconnected_singleton
  · rw [hX, singleton_subset_iff]
    exact Metric.mem_ball_self one_pos

/-- **The hypotheses of Theorem 1.9, shape branch, are satisfiable with `X_n ≠ ∅`**, for every `d ≥ 2`. -/
theorem theorem19_shape_hypotheses (hd : 2 ≤ d) :
    ∃ (U D : Set (Euc d)) (G : ℕ → OrthogonalTiling d) (s : (n : ℕ) → Euc d → closedCellsMeeting (G n) U) (A : _),
      StandingDomains d U D ∧ IsTilingSequenceFor G D ∧
      (ShapeCondition G ∧ ∀ n, IsTotallyDisconnected (singularSet (G n))) ∧
      IsStartSelection G U s ∧ IsRevuzPCAF D (volume.restrict D) A ∧ HasFullSupport D A ∧
      ∀ n, (singularSet (G n)).Nonempty ∧ singularSet (G n) ⊆ U ∧ Infinite (G n).V := by
  obtain ⟨G, s, hG, hshape, hX, hs⟩ := exists_shape_walk_witness (d := d) hd
  refine ⟨_, _, G, s, lebesguePCAF _, standingDomains_ball hd, hG,
    ⟨hshape, fun n => (singularSet_properties_of_eq (hX n)).2.1⟩, hs,
    isRevuzPCAF_lebesguePCAF Metric.isOpen_ball, hasFullSupport_lebesguePCAF Metric.isOpen_ball, fun n => ?_⟩
  obtain ⟨h1, -, h3, h4⟩ := singularSet_properties_of_eq (hX n)
  exact ⟨h1, h3, h4⟩

/-- **The hypotheses of Theorem 1.10 are satisfiable with `X_n ≠ ∅`**, for every `d ≥ 2`. (The statement assumes the shape
condition, and no assumption on the singular set; this witness has `X_n = {0}`, so it does not exhibit a singular set which is
not totally disconnected.) -/
theorem theorem110_shape_hypotheses (hd : 2 ≤ d) :
    ∃ (U D : Set (Euc d)) (G : ℕ → OrthogonalTiling d) (s : (n : ℕ) → Euc d → closedCellsMeeting (G n) U) (A : _),
      StandingDomains d U D ∧ IsTilingSequenceFor G D ∧ ShapeCondition G ∧
      IsStartSelection G U s ∧ IsRevuzPCAF D (volume.restrict D) A ∧ HasFullSupport D A ∧
      ∀ n, (singularSet (G n)).Nonempty ∧ singularSet (G n) ⊆ U ∧ Infinite (G n).V := by
  obtain ⟨U, D, G, s, A, hSD, hG, ⟨hshape, -⟩, hs, hA, hfull, hX⟩ := theorem19_shape_hypotheses (d := d) hd
  exact ⟨U, D, G, s, A, hSD, hG, hshape, hs, hA, hfull, hX⟩

/-- **The hypotheses of Theorem 1.14, shape branch, are satisfiable with `X_n ≠ ∅`**, for every `d ≥ 2` (`μ = λ|_D`, `u_C ≡ 0`). -/
theorem theorem114_shape_hypotheses (hd : 2 ≤ d) :
    ∃ (U D : Set (Euc d)) (G : ℕ → OrthogonalTiling d) (μ : Measure (Euc d)) (δ C : ℝ) (uC : Euc d → ℝ),
      StandingDomains d U D ∧ IsTilingSequenceFor G D ∧ 0 < δ ∧ μ Dᶜ = 0 ∧ DecayCondition D μ δ C ∧
      IsC1HolderOn uC D (1 - δ).toNNReal ∧ IsWeakSolution D μ 0 0 uC ∧ ShapeCondition G ∧
      ∀ n, (singularSet (G n)).Nonempty ∧ singularSet (G n) ⊆ U ∧ Infinite (G n).V := by
  obtain ⟨G, -, hG, hshape, hX, -⟩ := exists_shape_walk_witness (d := d) hd
  have hdec : DecayCondition (Metric.ball (0 : Euc d) 2) (volume.restrict (Metric.ball (0 : Euc d) 2)) (1 / 2)
      (volume (Metric.ball (0 : Euc d) 1)).toReal :=
    (decayCondition_volume_restrict _).mono_delta (by norm_num) (by norm_num)
  have hzero := (isAdmissible_volume_restrict (d := d) (D := Metric.ball 0 2) Metric.isOpen_ball).1
  refine ⟨_, _, G, _, 1 / 2, _, fun _ => 0, standingDomains_ball hd, hG, by norm_num, hzero, hdec,
    isC1HolderOn_const _ _ _, ?_, hshape, fun n => ?_⟩
  · intro φ _ _ _
    simp [gradient_const']
  · obtain ⟨h1, -, h3, h4⟩ := singularSet_properties_of_eq (hX n)
    exact ⟨h1, h3, h4⟩

/-- **Theorem 1.9 applies through its shape branch**, with `X_n = {0}`. -/
theorem theorem19_shape_applies (hd : 2 ≤ d) (h : Theorem19Statement) :
    ∃ (G : ℕ → OrthogonalTiling d) (hG : IsTilingSequenceFor G (Metric.ball (0 : Euc d) 2))
      (s : (n : ℕ) → Euc d → closedCellsMeeting (G n) (Metric.ball (0 : Euc d) 1)),
      (∀ n, singularSet (G n) = {0}) ∧
      UniformWalkConvergence G hG.locallyFinite (volume.restrict (Metric.ball (0 : Euc d) 2))
        (Metric.ball (0 : Euc d) 1) (Metric.ball (0 : Euc d) 2)
        (lebesguePCAF (Metric.ball (0 : Euc d) 2)) s := by
  obtain ⟨G, s, hG, hshape, hX, hs⟩ := exists_shape_walk_witness (d := d) hd
  exact ⟨G, hG, s, hX, h d _ _ (standingDomains_ball hd) G hG
    (Or.inr ⟨hshape, fun n => (singularSet_properties_of_eq (hX n)).2.1⟩) s hs _
    (isRevuzPCAF_lebesguePCAF Metric.isOpen_ball) (hasFullSupport_lebesguePCAF Metric.isOpen_ball)⟩

/-- **Theorem 1.10 applies**, with `X_n = {0}`. -/
theorem theorem110_shape_applies (hd : 2 ≤ d) (h : Theorem110Statement) :
    ∃ (G : ℕ → OrthogonalTiling d) (hG : IsTilingSequenceFor G (Metric.ball (0 : Euc d) 2))
      (𝓧 : (n : ℕ) → ProcessFamily (closedCellsMeeting (G n) (Metric.ball (0 : Euc d) 1))),
      (∀ n, singularSet (G n) = {0}) ∧
      ∀ᶠ n in atTop, IsParamWalk (G n) (hG.locallyFinite n) (Metric.ball (0 : Euc d) 1)
        (volume.restrict (Metric.ball (0 : Euc d) 2)) (𝓧 n) := by
  obtain ⟨G, s, hG, hshape, hX, hs⟩ := exists_shape_walk_witness (d := d) hd
  obtain ⟨𝓧, -, hwalk, -⟩ := h d _ _ (standingDomains_ball hd) G hG hshape s hs _
    (isRevuzPCAF_lebesguePCAF Metric.isOpen_ball) (hasFullSupport_lebesguePCAF Metric.isOpen_ball)
  exact ⟨G, hG, 𝓧, hX, hwalk⟩

/-- **Theorem 1.14 applies through its shape branch**, with `X_n = {0}`. -/
theorem theorem114_shape_applies (hd : 2 ≤ d) (h : Theorem114Statement) :
    ∃ G : ℕ → OrthogonalTiling d, (∀ n, singularSet (G n) = {0}) ∧ ∀ᶠ n in atTop, ∃ u,
      IsDiscreteEnergyMinimizer (G n) (Metric.ball (0 : Euc d) 1) (volume.restrict (Metric.ball (0 : Euc d) 2))
        (fun _ => 0) u := by
  obtain ⟨G, -, hG, hshape, hX, -⟩ := exists_shape_walk_witness (d := d) hd
  have hdec : DecayCondition (Metric.ball (0 : Euc d) 2) (volume.restrict (Metric.ball (0 : Euc d) 2)) (1 / 2)
      (volume (Metric.ball (0 : Euc d) 1)).toReal :=
    (decayCondition_volume_restrict _).mono_delta (by norm_num) (by norm_num)
  have hzero := (isAdmissible_volume_restrict (d := d) (D := Metric.ball 0 2) Metric.isOpen_ball).1
  refine ⟨G, hX, (h d _ _ (standingDomains_ball hd) G hG _ (1 / 2) _ (by norm_num) hzero hdec (fun _ => 0)
    (isC1HolderOn_const _ _ _) ?_ (Or.inr hshape)).1⟩
  intro φ _ _ _
  simp [gradient_const']

end ParameterizedWalk
