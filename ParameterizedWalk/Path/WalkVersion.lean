import ParameterizedWalk.Path.TilingCrossings
import ParameterizedWalk.Path.WalkPathLaw
import ParameterizedWalk.Tiling.Boundary
import ParameterizedWalk.Tiling.ZeroPerimeter

/-!
# Continuous versions of the parameterized walk: existence, measurability, law transfer (PW-WP4B)

The path-layer facts behind the "every version" form of (1.16)/(1.17) (ruling W16; anchors
`IsInterpolatedWalkVersion`, `walkPath`, `walkLaw`), for every family satisfying `IsParamWalk`:

* `IsParamWalk.ae_isWalkTrajectory`: almost surely the trajectory is regular — every vertex time in a complete
  holding interval (request Q61), finite sets avoided near `∞`-times, holding intervals chained ([GS25, Lemma
  3.13]), separating sets visited ([GS25, Lemma 3.12]), jumps along edges of the reference graph;
* `IsParamWalk.exists_isInterpolatedWalkVersion` (**W2 Proposition 3.15**, blueprint W1 Setup 1.4(f)): if the
  singular set is totally disconnected and the tiling bounded, the interpolated walk with the end positions at the
  `∞`-times (W2 Proposition 3.14) is almost surely continuous, so a continuous version exists;
  `eventually_exists_isInterpolatedWalkVersion` is the existence clause of `UniformWalkConvergence`;
* `IsInterpolatedWalkVersion.aemeasurable_walkPath_of_connected` and `IsInterpolatedWalkVersion.walkLaw_eq`: the
  measurability clause and the law transfer between versions of different walk families, without a regularity
  hypothesis (PW-WP4A's `aemeasurable_walkPath`, `walkLaw_eq_of_law_eq` with their hypotheses discharged).

The only hypotheses beyond the anchors are the connectedness of the reference graph (W1 Remark 1.4.A, proved for
tiling sequences by `IsTilingSequenceFor.connected_refGraph`) and, for existence, boundedness and total
disconnectedness of the singular set (Theorem 1.8: finite tilings, `isTotallyDisconnected_singularSet_of_finite`;
Theorem 1.9: `d = 2`, `isTotallyDisconnected_singularSet`, or by hypothesis). Positivity of the rates and of the
cell masses, and the existence of two vertices, follow from `IsParamWalk` itself.
-/

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk

variable {d : ℕ} {T : OrthogonalTiling d} {hfin : GraphLocallyFinite T} {U : Set (Euc d)}
  {μ : Measure (Euc d)} {𝓧 : ProcessFamily (closedCellsMeeting T U)}

/-! ## Consequences of `IsParamWalk` -/

/-- The rate `π_H/μ(P_v)` of a parameterized walk is positive. -/
theorem IsParamWalk.refRate_pos (h : IsParamWalk T hfin U μ 𝓧) (v : closedCellsMeeting T U) :
    0 < refRate T hfin U μ v :=
  let ⟨_, h'⟩ := h
  rate_pos_of_isReflectedWalk h' v

/-- The cell masses of a parameterized walk are positive (Lemma 1.5(iv) is forced by the walk's existence). -/
theorem IsParamWalk.cellMass_pos (h : IsParamWalk T hfin U μ 𝓧) (v : closedCellsMeeting T U) :
    0 < cellMass T μ v := by
  have hr := h.refRate_pos v
  rw [refRate] at hr
  have hnn : 0 ≤ cellMass T μ v := ENNReal.toReal_nonneg
  rcases hnn.eq_or_lt with h0 | h0
  · rw [← h0, div_zero] at hr
    exact absurd hr (lt_irrefl 0)
  · exact h0

/-- The stationary measure `π_H` of a parameterized walk is positive. -/
theorem IsParamWalk.pi_pos (h : IsParamWalk T hfin U μ 𝓧) (v : closedCellsMeeting T U) :
    0 < (refGraph T hfin U).pi v := by
  have hr := h.refRate_pos v
  rw [refRate] at hr
  rcases ((refGraph T hfin U).pi_nonneg v).eq_or_lt with h0 | h0
  · rw [← h0, zero_div] at hr
    exact absurd hr (lt_irrefl 0)
  · exact h0

/-- A parameterized walk lives on a reference graph with at least two vertices. -/
theorem IsParamWalk.nontrivial (h : IsParamWalk T hfin U μ 𝓧) (v : closedCellsMeeting T U) :
    Nontrivial (closedCellsMeeting T U) := by
  by_contra hnt
  rw [not_nontrivial_iff_subsingleton] at hnt
  have hc : ∀ w, (refGraph T hfin U).c v w = 0 := fun w => by
    rw [Subsingleton.elim w v]
    exact (refGraph T hfin U).c_self v
  have := h.pi_pos v
  simp [ConductanceGraph.pi, hc] at this

/-- **Almost every trajectory of a parameterized walk is regular** (requests Q61, Q62): complete holding
intervals, finite sets avoided near `∞`-times, chained holding intervals ([GS25, Lemma 3.13]), separating sets
visited ([GS25, Lemma 3.12]), jumps along edges of the reference graph. -/
theorem IsParamWalk.ae_isWalkTrajectory (h : IsParamWalk T hfin U μ 𝓧)
    (hconn : (refGraph T hfin U).toSimpleGraph.Connected) (z : closedCellsMeeting T U) :
    ∀ᵐ ω ∂𝓧.P z, IsWalkTrajectory (refGraph T hfin U) (𝓧.trajectory ω) := by
  have := h.nontrivial z
  obtain ⟨_, h'⟩ := h
  exact ParameterizedWalk.ae_isWalkTrajectory h' hconn (refGraph_neighbors_finite hfin U) z

/-- **Request Q61**: almost surely every vertex time of a parameterized walk lies in a complete holding
interval. -/
theorem IsParamWalk.ae_hasCompleteHoldingIntervals (h : IsParamWalk T hfin U μ 𝓧)
    (hconn : (refGraph T hfin U).toSimpleGraph.Connected) (z : closedCellsMeeting T U) :
    ∀ᵐ ω ∂𝓧.P z, HasCompleteHoldingIntervals (𝓧.trajectory ω) :=
  (h.ae_isWalkTrajectory hconn z).mono fun _ hω => hω.regular.hold

/-- Almost surely the trajectory of a parameterized walk is regular (`IsRegularTrajectory`). -/
theorem IsParamWalk.ae_isRegularTrajectory (h : IsParamWalk T hfin U μ 𝓧)
    (hconn : (refGraph T hfin U).toSimpleGraph.Connected) (z : closedCellsMeeting T U) :
    ∀ᵐ ω ∂𝓧.P z, IsRegularTrajectory (𝓧.trajectory ω) :=
  (h.ae_isWalkTrajectory hconn z).mono fun _ hω => hω.regular

/-- **[GS25, Lemma 3.13]** (blueprint W2 (G3)): almost surely the holding intervals of a parameterized walk form
chains. -/
theorem IsParamWalk.ae_holdingIntervalsChain (h : IsParamWalk T hfin U μ 𝓧)
    (hconn : (refGraph T hfin U).toSimpleGraph.Connected) (z : closedCellsMeeting T U) :
    ∀ᵐ ω ∂𝓧.P z, HoldingIntervalsChain (𝓧.trajectory ω) :=
  (h.ae_isWalkTrajectory hconn z).mono fun _ hω => hω.chain

/-! ## Existence of continuous versions (W2 Proposition 3.15) -/

/-- **The ball condition at the `∞`-times** of a parameterized walk on a tiling with totally disconnected
singular set, for the end positions (W2 Propositions 3.14, 3.15). -/
theorem IsParamWalk.ae_ballConditionAt (h : IsParamWalk T hfin U μ 𝓧)
    (hconn : (refGraph T hfin U).toSimpleGraph.Connected)
    (hb : Bornology.IsBounded (⋃ v, (T.cell v).carrier)) (hX : IsTotallyDisconnected (singularSet T))
    (z : closedCellsMeeting T U) :
    ∀ᵐ ω ∂𝓧.P z, ∀ t, 𝓧.trajectory ω t = none →
      BallConditionAt (fun v : closedCellsMeeting T U => T.pos v) (𝓧.trajectory ω)
        (endPosition (fun v : closedCellsMeeting T U => T.pos v) (𝓧.trajectory ω)) t :=
  (h.ae_isWalkTrajectory hconn z).mono fun _ hω _ ht =>
    ballConditionAt_endPosition hω (hasFiniteCrossings_refGraph hfin U hX) (isBounded_range_pos U hb) ht

/-- **W2 Proposition 3.15**: on a bounded tiling with totally disconnected singular set, every parameterized walk
has a continuous version of its interpolation (the end positions at the `∞`-times). -/
theorem IsParamWalk.exists_isInterpolatedWalkVersion (h : IsParamWalk T hfin U μ 𝓧)
    (hconn : (refGraph T hfin U).toSimpleGraph.Connected)
    (hb : Bornology.IsBounded (⋃ v, (T.cell v).carrier)) (hX : IsTotallyDisconnected (singularSet T))
    (v₀ : closedCellsMeeting T U) :
    ∃ Y : 𝓧.Ω → C(ℝ≥0, Euc d), IsInterpolatedWalkVersion T hfin U μ v₀ 𝓧 Y := by
  set pos : closedCellsMeeting T U → Euc d := fun v => T.pos v with hpos
  have hcont : ∀ᵐ ω ∂𝓧.P v₀, Continuous (interpolation pos (fun t => 𝓧.X t ω)
      ((fun ω => endPosition pos (𝓧.trajectory ω)) ω)) :=
    (h.ae_isWalkTrajectory hconn v₀).mono fun _ hω => continuous_interpolation_endPosition hω
      (hasFiniteCrossings_refGraph hfin U hX) (isBounded_range_pos U hb)
  obtain ⟨Y, hY⟩ := exists_interpolatesOn_of_ae_continuous (𝓧.P v₀) pos 𝓧.X
    (fun ω => endPosition pos (𝓧.trajectory ω)) hcont
  exact ⟨Y, h, hY.mono fun _ hω => hω.2⟩

/-- **Existence of a continuous version** of the interpolated parameterized walk, once a walk family exists
(blueprint W1 Setup 1.4(f)). -/
theorem exists_isInterpolatedWalkVersion
    (hex : ∃ 𝓧 : ProcessFamily (closedCellsMeeting T U), IsParamWalk T hfin U μ 𝓧)
    (hconn : (refGraph T hfin U).toSimpleGraph.Connected)
    (hb : Bornology.IsBounded (⋃ v, (T.cell v).carrier)) (hX : IsTotallyDisconnected (singularSet T))
    (v₀ : closedCellsMeeting T U) :
    ∃ (𝓧 : ProcessFamily (closedCellsMeeting T U)) (Y : 𝓧.Ω → C(ℝ≥0, Euc d)),
      IsInterpolatedWalkVersion T hfin U μ v₀ 𝓧 Y :=
  let ⟨𝓧, h⟩ := hex
  ⟨𝓧, h.exists_isInterpolatedWalkVersion hconn hb hX v₀⟩

/-- A tiling with finitely many cells has a totally disconnected (empty) singular set. -/
theorem isTotallyDisconnected_singularSet_of_finite [Finite T.V] :
    IsTotallyDisconnected (singularSet T) := by
  rw [singularSet_eq_empty_of_finite T]
  exact isTotallyDisconnected_empty

/-- In dimension two the singular sets of a tiling sequence are totally disconnected (W1 Lemma 1.2.A, PW-WP1A
`isTotallyDisconnected_singularSet`; W2 Lemma 3.L), so Propositions 3.14, 3.15 always apply. -/
theorem IsTilingSequenceFor.isTotallyDisconnected_singularSet_of_dim_two {G : ℕ → OrthogonalTiling d}
    {D : Set (Euc d)} (hG : IsTilingSequenceFor G D) (hd : d = 2) (n : ℕ) :
    IsTotallyDisconnected (singularSet (G n)) := by
  subst hd
  exact isTotallyDisconnected_singularSet (G n) (hG.covers n).2

/-- **The existence clause of `UniformWalkConvergence`** (the "every version" form, ruling W16): for a tiling
sequence with totally disconnected singular sets, eventually every start point has a continuous version of the
interpolated walk, as soon as the walk itself exists (blueprint Proposition 2.17, packet WP3a). -/
theorem eventually_exists_isInterpolatedWalkVersion {G : ℕ → OrthogonalTiling d} {D : Set (Euc d)}
    (hG : IsTilingSequenceFor G D) (hd : 2 ≤ d) (hUo : IsOpen U) (hUc : IsConnected U) (hUD : U ⊆ D)
    (hX : ∀ n, IsTotallyDisconnected (singularSet (G n)))
    (hwalk : ∀ᶠ n in atTop, ∃ 𝓧 : ProcessFamily (closedCellsMeeting (G n) U),
      IsParamWalk (G n) (hG.locallyFinite n) U μ 𝓧)
    (s : (n : ℕ) → Euc d → closedCellsMeeting (G n) U) :
    ∀ᶠ n in atTop, ∀ z ∈ U, ∃ (𝓧 : ProcessFamily (closedCellsMeeting (G n) U))
      (Y : 𝓧.Ω → C(ℝ≥0, Euc d)), IsInterpolatedWalkVersion (G n) (hG.locallyFinite n) U μ (s n z) 𝓧 Y := by
  filter_upwards [hwalk] with n hn z _
  exact exists_isInterpolatedWalkVersion hn (hG.connected_refGraph hd hUo hUc hUD n) (hG.bounded n) (hX n)
    (s n z)

/-- **The walk exists eventually** (PW-WP3A `exists_isParamWalk_of_frontier_null` with its graph hypotheses
discharged: the reference graph is connected and, eventually, has two vertices since `∂V_n[U] ≠ ∅`): the inputs
are the measure facts of blueprint Lemma 1.5 — positive cell masses on `\overline{V_n[U]}` (Lemma 1.5(iv)), null
cell frontiers (Lemma 1.5(i)), `μ(Dᶜ) = 0` and `μ(D) < ∞`. -/
theorem eventually_exists_isParamWalk {G : ℕ → OrthogonalTiling d} {D : Set (Euc d)}
    (hG : IsTilingSequenceFor G D) (hd : 2 ≤ d) (hDo : IsOpen D) (hUo : IsOpen U) (hUc : IsConnected U)
    (hUb : Bornology.IsBounded U) (hUD : closure U ⊆ D)
    (hmass : ∀ᶠ n in atTop, ∀ v : closedCellsMeeting (G n) U, 0 < cellMass (G n) μ v)
    (hfr : ∀ n v, μ (frontier ((G n).cell v).carrier) = 0) (hD : μ Dᶜ = 0) (hDfin : μ D ≠ ⊤) :
    ∀ᶠ n in atTop, ∃ 𝓧 : ProcessFamily (closedCellsMeeting (G n) U),
      IsParamWalk (G n) (hG.locallyFinite n) U μ 𝓧 := by
  filter_upwards [hmass, hG.eventually_boundaryCellsMeeting_nonempty hd hDo hUo hUc.nonempty hUb hUD]
    with n hn hbd
  obtain ⟨w, -, v, hv, hvw⟩ := hbd
  have := nontrivial_closedCellsMeeting (G n) hv hvw
  exact exists_isParamWalk_of_frontier_null
    (hG.connected_refGraph hd hUo hUc (subset_closure.trans hUD) n) hn (hfr n) hD hDfin

/-! ## Measurability and law transfer without regularity hypotheses -/

/-- **The measurability clause of the "every version" form**: for every continuous version of the interpolated
parameterized walk, the stopped path `walkPath` is a.e. measurable. -/
theorem IsInterpolatedWalkVersion.aemeasurable_walkPath_of_connected (hU : IsOpen U)
    (hconn : (refGraph T hfin U).toSimpleGraph.Connected) {v₀ : closedCellsMeeting T U}
    {Y : 𝓧.Ω → C(ℝ≥0, Euc d)} (hv : IsInterpolatedWalkVersion T hfin U μ v₀ 𝓧 Y) :
    AEMeasurable (walkPath U 𝓧 Y) (𝓧.P v₀) :=
  hv.aemeasurable_walkPath hU (hv.walk.ae_isRegularTrajectory hconn v₀)

/-- **Law transfer between versions** (ruling W16): any two continuous versions of interpolated parameterized
walks from the same start have the same law `μ^{n,z}` (uniqueness in law of the walk, PW-WP3A
`IsParamWalk.identDistrib`, and the stopped law transfer of PW-WP4A `walkLaw_eq_of_law_eq`). -/
theorem IsInterpolatedWalkVersion.walkLaw_eq (hU : IsOpen U)
    (hconn : (refGraph T hfin U).toSimpleGraph.Connected) {v₀ : closedCellsMeeting T U}
    {𝓧' : ProcessFamily (closedCellsMeeting T U)} {Y : 𝓧.Ω → C(ℝ≥0, Euc d)}
    {Y' : 𝓧'.Ω → C(ℝ≥0, Euc d)} (hv : IsInterpolatedWalkVersion T hfin U μ v₀ 𝓧 Y)
    (hv' : IsInterpolatedWalkVersion T hfin U μ v₀ 𝓧' Y') :
    walkLaw U v₀ 𝓧 Y = walkLaw U v₀ 𝓧' Y' := by
  have := hv.walk.nontrivial v₀
  have hlaw : 𝓧.law v₀ = 𝓧'.law v₀ :=
    (IsParamWalk.identDistrib hconn hv.walk.cellMass_pos hv.walk hv'.walk v₀).map_eq.symm
  exact walkLaw_eq_of_law_eq hU hlaw
    ((hv.walk.ae_isRegularTrajectory hconn v₀).and hv.interpolates)
    ((hv'.walk.ae_isRegularTrajectory hconn v₀).and hv'.interpolates)

end ParameterizedWalk

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk

variable {d : ℕ} {U : Set (Euc d)} {μ : Measure (Euc d)}

/-- The measurability clause of `UniformWalkConvergence` for a tiling sequence, at every level `n`. -/
theorem IsTilingSequenceFor.aemeasurable_walkPath {G : ℕ → OrthogonalTiling d} {D : Set (Euc d)}
    (hG : IsTilingSequenceFor G D) (hd : 2 ≤ d) (hUo : IsOpen U) (hUc : IsConnected U) (hUD : U ⊆ D)
    (n : ℕ) {v₀ : closedCellsMeeting (G n) U} {𝓧 : ProcessFamily (closedCellsMeeting (G n) U)}
    {Y : 𝓧.Ω → C(ℝ≥0, Euc d)} (hv : IsInterpolatedWalkVersion (G n) (hG.locallyFinite n) U μ v₀ 𝓧 Y) :
    AEMeasurable (walkPath U 𝓧 Y) (𝓧.P v₀) :=
  hv.aemeasurable_walkPath_of_connected hUo (hG.connected_refGraph hd hUo hUc hUD n)

/-- Law transfer between versions for a tiling sequence, at every level `n`: all continuous versions of the
interpolated walk from `v₀` have the same law `μ^{n,z}`. -/
theorem IsTilingSequenceFor.walkLaw_eq {G : ℕ → OrthogonalTiling d} {D : Set (Euc d)}
    (hG : IsTilingSequenceFor G D) (hd : 2 ≤ d) (hUo : IsOpen U) (hUc : IsConnected U) (hUD : U ⊆ D)
    (n : ℕ) {v₀ : closedCellsMeeting (G n) U} {𝓧 𝓧' : ProcessFamily (closedCellsMeeting (G n) U)}
    {Y : 𝓧.Ω → C(ℝ≥0, Euc d)} {Y' : 𝓧'.Ω → C(ℝ≥0, Euc d)}
    (hv : IsInterpolatedWalkVersion (G n) (hG.locallyFinite n) U μ v₀ 𝓧 Y)
    (hv' : IsInterpolatedWalkVersion (G n) (hG.locallyFinite n) U μ v₀ 𝓧' Y') :
    walkLaw U v₀ 𝓧 Y = walkLaw U v₀ 𝓧' Y' :=
  hv.walkLaw_eq hUo (hG.connected_refGraph hd hUo hUc hUD n) hv'

end ParameterizedWalk
