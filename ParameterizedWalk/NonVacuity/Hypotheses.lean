import ParameterizedWalk.Frozen.Theorem18Statement
import ParameterizedWalk.Frozen.Theorem19Statement
import ParameterizedWalk.Frozen.Theorem110Statement
import ParameterizedWalk.Frozen.Theorem113Statement
import ParameterizedWalk.Frozen.Theorem114Statement
import ParameterizedWalk.NonVacuity.LebesguePCAF
import ParameterizedWalk.NonVacuity.CubeGrid
import ParameterizedWalk.NonVacuity.LipschitzBall
import ParameterizedWalk.Tiling.Boundary

/-!
# Non-vacuity: every hypothesis set of the five frozen statements is satisfiable

For every `d ≥ 2`: `U` the unit ball, `D` the ball of radius `2`, `G` the finite cube grids of `D`
(`ParameterizedWalk/NonVacuity/CubeGrid.lean`), `μ = λ|_D` with its PCAF `t ∧ τ_D`
(`ParameterizedWalk/NonVacuity/LebesguePCAF.lean`), `s` a start selection (PW-WP1A's `exists_isStartSelection`); for the
PDE theorems `μ = ν₁ = λ|_D`, `ν₂ = 0`, `u_C ≡ 1` (Theorem 1.13) and `μ = λ|_D`, `u_C ≡ 0` (Theorem 1.14).

The `*_applies` theorems apply each frozen statement to these witnesses: since the applications typecheck, no hypothesis
of a statement can be contradictory. They are not results about the walks: they assume the statement.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk

variable {d : ℕ}

/-- Paper Remark 1.4: (1.14) for `δ` implies (1.14) for each larger `δ' < 1`. -/
theorem DecayCondition.mono_delta {D : Set (Euc d)} {μ : Measure (Euc d)} {δ δ' C : ℝ}
    (h : DecayCondition D μ δ C) (hδ : δ ≤ δ') (hδ' : δ' < 1) : DecayCondition D μ δ' C := by
  obtain ⟨h0, _, hC, hμ⟩ := h
  refine ⟨h0.trans hδ, hδ', hC, fun z hz r hr hr1 => ?_⟩
  rcases hr.eq_or_lt with rfl | hr0
  · simp
  refine (hμ z hz r hr hr1).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le (by linarith)) hC.le

/-- The zero measure satisfies the decay condition. -/
theorem decayCondition_zero (D : Set (Euc d)) {δ C : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1) (hC : 0 < C) :
    DecayCondition D (0 : Measure (Euc d)) δ C :=
  ⟨hδ, hδ1, hC, fun _ _ _ _ _ => by simp⟩

/-- The standing setting holds for concentric balls. -/
theorem standingDomains_ball (hd : 2 ≤ d) :
    StandingDomains d (Metric.ball (0 : Euc d) 1) (Metric.ball (0 : Euc d) 2) where
  two_le := hd
  lipschitz := isLipschitzDomain_ball (by omega) 0 one_pos
  bounded := Metric.isBounded_ball
  isOpen_D := Metric.isOpen_ball
  bounded_D := Metric.isBounded_ball
  closure_subset := by
    rw [closure_ball _ one_ne_zero]
    exact Metric.closedBall_subset_ball one_lt_two

/-- All hypotheses of the walk theorems, for the balls, the cube grids and Lebesgue measure. -/
theorem exists_walk_witness (hd : 2 ≤ d) :
    ∃ (G : ℕ → OrthogonalTiling d) (s : (n : ℕ) → Euc d →
        closedCellsMeeting (G n) (Metric.ball (0 : Euc d) 1)),
      IsTilingSequenceFor G (Metric.ball (0 : Euc d) 2) ∧ (∀ n, Finite (G n).V) ∧ ShapeCondition G ∧
      VolumeCondition G ∧ (∀ n, IsTotallyDisconnected (singularSet (G n))) ∧
      IsStartSelection G (Metric.ball (0 : Euc d) 1) s := by
  obtain ⟨G, hG, hfin, hshape, hvol, htd⟩ :=
    exists_cubeGrid_sequence (d := d) (by omega) (Metric.isBounded_ball (x := (0 : Euc d)) (r := 2))
  obtain ⟨s, hs⟩ := exists_isStartSelection hG hd Metric.isOpen_ball
    ⟨0, Metric.mem_ball_self one_pos⟩ (Metric.ball_subset_ball one_le_two)
  exact ⟨G, s, hG, hfin, hshape, hvol, htd, hs⟩

/-- **Theorem 1.8 applies** (each of its three cases is met when `d = 2`, the last two for all `d ≥ 2`). -/
theorem theorem18_applies (hd : 2 ≤ d) (h : Theorem18Statement) :
    ∃ (G : ℕ → OrthogonalTiling d) (hG : IsTilingSequenceFor G (Metric.ball (0 : Euc d) 2))
      (s : (n : ℕ) → Euc d → closedCellsMeeting (G n) (Metric.ball (0 : Euc d) 1)),
      UniformWalkConvergence G hG.locallyFinite (volume.restrict (Metric.ball (0 : Euc d) 2))
        (Metric.ball (0 : Euc d) 1) (Metric.ball (0 : Euc d) 2)
        (lebesguePCAF (Metric.ball (0 : Euc d) 2)) s := by
  obtain ⟨G, s, hG, hfin, -, hvol, -, hs⟩ := exists_walk_witness (d := d) hd
  exact ⟨G, hG, s, h d _ _ (standingDomains_ball hd) _ (isAdmissible_volume_restrict Metric.isOpen_ball) G hG
    hfin (Or.inr (Or.inl ⟨hvol, rfl⟩)) s hs _ (isRevuzPCAF_lebesguePCAF Metric.isOpen_ball)
    (hasFullSupport_lebesguePCAF Metric.isOpen_ball)⟩

/-- **Theorem 1.9 applies.** -/
theorem theorem19_applies (hd : 2 ≤ d) (h : Theorem19Statement) :
    ∃ (G : ℕ → OrthogonalTiling d) (hG : IsTilingSequenceFor G (Metric.ball (0 : Euc d) 2))
      (s : (n : ℕ) → Euc d → closedCellsMeeting (G n) (Metric.ball (0 : Euc d) 1)),
      UniformWalkConvergence G hG.locallyFinite (volume.restrict (Metric.ball (0 : Euc d) 2))
        (Metric.ball (0 : Euc d) 1) (Metric.ball (0 : Euc d) 2)
        (lebesguePCAF (Metric.ball (0 : Euc d) 2)) s := by
  obtain ⟨G, s, hG, -, hshape, -, htd, hs⟩ := exists_walk_witness (d := d) hd
  exact ⟨G, hG, s, h d _ _ (standingDomains_ball hd) G hG (Or.inr ⟨hshape, htd⟩) s hs _
    (isRevuzPCAF_lebesguePCAF Metric.isOpen_ball) (hasFullSupport_lebesguePCAF Metric.isOpen_ball)⟩

/-- **Theorem 1.10 applies.** -/
theorem theorem110_applies (hd : 2 ≤ d) (h : Theorem110Statement) :
    ∃ (G : ℕ → OrthogonalTiling d) (hG : IsTilingSequenceFor G (Metric.ball (0 : Euc d) 2))
      (𝓧 : (n : ℕ) → ProcessFamily (closedCellsMeeting (G n) (Metric.ball (0 : Euc d) 1))),
      ∀ᶠ n in atTop, IsParamWalk (G n) (hG.locallyFinite n) (Metric.ball (0 : Euc d) 1)
        (volume.restrict (Metric.ball (0 : Euc d) 2)) (𝓧 n) := by
  obtain ⟨G, s, hG, -, hshape, -, -, hs⟩ := exists_walk_witness (d := d) hd
  obtain ⟨𝓧, -, hwalk, -⟩ := h d _ _ (standingDomains_ball hd) G hG hshape s hs _
    (isRevuzPCAF_lebesguePCAF Metric.isOpen_ball) (hasFullSupport_lebesguePCAF Metric.isOpen_ball)
  exact ⟨G, hG, 𝓧, hwalk⟩

/-- Constants are `C^{1,α}`. -/
theorem isC1HolderOn_const (c : ℝ) (D : Set (Euc d)) (α : ℝ≥0) : IsC1HolderOn (fun _ => c) D α := by
  refine ⟨contDiffOn_const, fun K _ _ => ⟨0, fun x _ y _ => ?_⟩⟩
  simp

/-- `∇c = 0`. -/
lemma gradient_const' (c : ℝ) (x : Euc d) : gradient (fun _ : Euc d => c) x = 0 := by
  simp [gradient]

/-- Lebesgue measure has a bounded density. -/
theorem hasBoundedDensity_volume_restrict (D : Set (Euc d)) :
    HasBoundedDensity D (volume.restrict D) :=
  ⟨fun _ => 1, measurable_const, fun _ => zero_le_one, ⟨1, fun _ => le_rfl⟩, by simp⟩

/-- `ν = λ|_D` has a bounded density. -/
theorem hasBoundedSignedDensity_volume_restrict (D : Set (Euc d)) :
    HasBoundedSignedDensity D (volume.restrict D) 0 := by
  refine ⟨fun _ => 1, measurable_const, ⟨1, fun _ => by simp⟩, fun s hs _ => ?_⟩
  rw [Measure.restrict_apply hs]
  simp [Measure.real]

/-- **Theorem 1.13 applies**: `-Δ1 + 1·λ = λ` on the cube grids. -/
theorem theorem113_applies (hd : 2 ≤ d) (h : Theorem113Statement) :
    ∃ G : ℕ → OrthogonalTiling d, ∀ᶠ n in atTop, ∃ u,
      SolvesDiscretePDE (G n) (Metric.ball (0 : Euc d) 1) (volume.restrict (Metric.ball (0 : Euc d) 2))
        (volume.restrict (Metric.ball (0 : Euc d) 2)) 0 (fun _ => 1) u := by
  obtain ⟨G, -, hG, hfin, -, hvol, -, -⟩ := exists_walk_witness (d := d) hd
  have hdec : DecayCondition (Metric.ball (0 : Euc d) 2) (volume.restrict (Metric.ball (0 : Euc d) 2)) (1 / 2)
      (volume (Metric.ball (0 : Euc d) 1)).toReal :=
    (decayCondition_volume_restrict _).mono_delta (by norm_num) (by norm_num)
  have hzero := (isAdmissible_volume_restrict (d := d) (D := Metric.ball 0 2) Metric.isOpen_ball).1
  refine ⟨G, (h d _ _ (standingDomains_ball hd) G hG hfin _ _ 0 (1 / 2) _ (by norm_num) hzero hzero (by simp)
    hdec hdec (decayCondition_zero _ (by norm_num) (by norm_num) hdec.2.2.1) (fun _ => 1)
    (isC1HolderOn_const _ _ _) ?_ (Or.inr (Or.inl ⟨hvol, hasBoundedDensity_volume_restrict _,
      hasBoundedSignedDensity_volume_restrict _⟩))).1⟩
  intro φ _ _ _
  simp [gradient_const']

/-- **Theorem 1.14 applies**: `-Δ0 + 0·λ = 0` on the cube grids. -/
theorem theorem114_applies (hd : 2 ≤ d) (h : Theorem114Statement) :
    ∃ G : ℕ → OrthogonalTiling d, ∀ᶠ n in atTop, ∃ u,
      IsDiscreteEnergyMinimizer (G n) (Metric.ball (0 : Euc d) 1) (volume.restrict (Metric.ball (0 : Euc d) 2))
        (fun _ => 0) u := by
  obtain ⟨G, -, hG, -, hshape, -, -, -⟩ := exists_walk_witness (d := d) hd
  have hdec : DecayCondition (Metric.ball (0 : Euc d) 2) (volume.restrict (Metric.ball (0 : Euc d) 2)) (1 / 2)
      (volume (Metric.ball (0 : Euc d) 1)).toReal :=
    (decayCondition_volume_restrict _).mono_delta (by norm_num) (by norm_num)
  have hzero := (isAdmissible_volume_restrict (d := d) (D := Metric.ball 0 2) Metric.isOpen_ball).1
  refine ⟨G, (h d _ _ (standingDomains_ball hd) G hG _ (1 / 2) _ (by norm_num) hzero hdec (fun _ => 0)
    (isC1HolderOn_const _ _ _) ?_ (Or.inr hshape)).1⟩
  intro φ _ _ _
  simp [gradient_const']

end ParameterizedWalk
