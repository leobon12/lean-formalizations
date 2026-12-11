import ParameterizedWalk.Ends.ExitTime
import ParameterizedWalk.Ends.TilingEnds

/-!
# §§3.4–3.5 of the revised paper: Proposition 3.10, Definition 3.11, Lemma 3.12, Proposition 3.14, Remark 3.15 (packet PW2-E)

Revised paper (L. Bonanno, 7 Dec 2026, `source/parameterized-walk-2026-12-07.pdf`), §3.4 "Exit time bound" (PDF pp. 22–23) and
§3.5 "Totally Disconnected Singularity Sets" (PDF pp. 24–25). One declaration per entry (ruling W31), named
`ParameterizedWalk.Paper.<kind>_3_<n>`. Lemma 3.13 is `Paper.lemma_3_13` (packet PW2-S35).

Encodings shared by the entries:
* the setup of §3 (PDF p. 16) is `Revised.S35.Setting3 T U D` (as in `Paper/S3.lean`); the weighted graph `G` of a tiling, with
  the conductances (1.11), is `toConductanceGraph T hfin`, whose underlying simple graph is the tiling graph `(V, E)`
  (`proposition_3_14_graph`); vertices are the elements of `T.V` with positions `T.pos v ∈ ℝ^d`;
* "the continuous-time random walk reflected off of `∞` on `G` with rate function `m`" (§2.4, Proposition 2.17, [GS25, Thm 1.6]) is
  every process family with the properties (i)–(vi) of [GS25, Theorem 1.6] for the rate `m` (`IsReflectedWalk`, with any
  energy-minimiser bundle; its trajectories take values in `V ∪ {∞}` = `Option V`); the statements hold for every such family;
* in §3.5 a graph is a `ReflectedWalk.ConductanceGraph` (a weighted graph); its rays, ends (Definition 3.11), components
  `C_n(ω)` and sets `E^n_ω` are those of the underlying simple graph (`GraphEnds.Ends`, `GraphEnds.endComponent`,
  `GraphEnds.endFiber`); (3.52) is `GraphEnds.EndLimitCondition` (suprema in `[0, ∞]`, `V_n` a sequence of finite sets
  increasing to `V`, `GraphEnds.IsExhaustion`); the end of the walk at an `∞`-time ([GS25, Proposition 5.3]) is
  `GraphEnds.walkEnd`, characterised by (G2) (`GraphEnds.IsWalkEndAt`); the modification `X̃` of Lemma 3.12 is
  `GraphEnds.endModification` (`pos` at vertex times, `i` of the end at `∞`-times).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology Set MeasureTheory
open scoped ENNReal NNReal

open BouRabeeGwynne ReflectedWalk

namespace ParameterizedWalk.Paper

open ParameterizedWalk.Revised.S35 ParameterizedWalk.GraphEnds ParameterizedWalk.ExitBound

variable {d : ℕ}

/-! ## §3.4 Exit time bound -/

/-- **Proposition 3.10** (Exit Time Bound). Revised paper, PDF p. 22.
Printed: let `(X_t)` be the continuous-time random walk reflected off of `∞` on `G` with rate function `π(v)/Vol_d(P_v)`. Let
`A ⊆ V[U]` be a non-empty subset whose induced subgraph is connected and `T := inf{t : X_t ∈ V \ A}`. Then
`sup_{v ∈ A} E_v[T] ≤ diam(Q_A)²/d` (3.44).
Lean: correction (ruling W42: "`𝒢` connected" made explicit; `proposition_3_10_refGraph` without it), in the setup of §3
(`Setting3`): `G` is the weighted tiling graph `toConductanceGraph T _` and `π` its conductance sums; the walk is every process
family with the properties of [GS25, Theorem 1.6] for the rate `π(v)/Vol_d(P_v)` (`IsReflectedWalk`). That walk exists only
on a *connected* graph (§2.4, Proposition 2.17), which the setting of §3 does not guarantee (AUTHOR-NOTES 3.10), so the
printed statement presupposes it: by ruling W42 (the smallest correct version of an ill-posed statement, W32) the hypothesis
`hG` ("`𝒢` connected") states this presupposition explicitly, and `proposition_3_10_refGraph` proves the same bound with no
connectivity assumption, for the walk on the reference graph `(V̄[U], Ē[U])`. `T` is `hitT Aᶜ` (the
infimum of the hitting set, `∞` if empty), `E_v[T]` the expectation in `[0, ∞]` (`∫⁻`; `T` is a.e. measurable,
`proposition_3_10_aemeasurable`), the supremum in `[0, ∞]`; `Q_A` is `starRegion T A`. Proof: the paper's (Laplace transform and barrier):
`ExitBound.lintegral_hitT_le_of_setting3` = Lemma 2.18 (`eq_integral_laplaceTop_hitT_of_killing`) + the barrier (3.A4) on `G`
(`ExitBound.IsKilledMinimizer.one_sub_div_le_quadraticBarrier`, from (3.A6) `CellGeometry.tsum_pairing_normSq_eq` and
`IsKilledMinimizer.one_sub_div_le_barrier`) + Fatou as `λ ↓ 0` (`ExitBound.lintegral_le_of_laplace`). -/
theorem proposition_3_10 {T : OrthogonalTiling d} {U D : Set (Euc d)} (S : Setting3 T U D)
    (hG : (toConductanceGraph T S.locallyFinite).toSimpleGraph.Connected)
    {hmin : (toConductanceGraph T S.locallyFinite).EnergyMinimizer} {𝓧 : ProcessFamily T.V}
    (h𝓧 : IsReflectedWalk (toConductanceGraph T S.locallyFinite)
      (fun v => (toConductanceGraph T S.locallyFinite).pi v / (volume (T.cell v).carrier).toReal) hmin 𝓧)
    {A : Set T.V} (hA : A ⊆ cellsMeeting T U) (_hAne : A.Nonempty)
    (hconn : (CellGeometry.inducedGraph T A).Connected) :
    ⨆ v ∈ A, ∫⁻ ω, (hitT Aᶜ (𝓧.trajectory ω) : ℝ≥0∞) ∂𝓧.P v ≤
      ENNReal.ofReal (Metric.diam (starRegion T A) ^ 2 / d) :=
  lintegral_hitT_le_of_setting3 S hG hA hconn h𝓧

/-- Proposition 3.10: the exit time `T = inf{t : X_t ∈ V \ A}` is a random variable (a.e. measurable, in `[0, ∞]`), so `E_v[T]`
is its expectation. -/
theorem proposition_3_10_aemeasurable {T : OrthogonalTiling d} {U D : Set (Euc d)} (S : Setting3 T U D)
    {hmin : (toConductanceGraph T S.locallyFinite).EnergyMinimizer} {𝓧 : ProcessFamily T.V}
    (h𝓧 : IsReflectedWalk (toConductanceGraph T S.locallyFinite)
      (fun v => (toConductanceGraph T S.locallyFinite).pi v / (volume (T.cell v).carrier).toReal) hmin 𝓧)
    {A : Set T.V} (hAc : Aᶜ.Nonempty) (v : T.V) :
    AEMeasurable (β := ℝ≥0∞) (fun ω => hitT Aᶜ (𝓧.trajectory ω)) (𝓧.P v) :=
  aemeasurable_hitT h𝓧 hAc v

/-- Proposition 3.10 for the walk on the reference graph `(V̄[U], Ē[U])` (the graph of the walks of §1.4, ruling W15), which
contains every edge of `G` with an endpoint in `A` and is connected (Proposition 3.1) without any assumption on `G`: the same
bound, with `π'` the conductance sums of the reference graph (`refRate T _ U volume = π'(v)/Vol_d(P_v)`) and
`T = inf{t : X_t ∈ V̄[U] \ A}`. This is the smallest correct version of the printed statement when `G` is not connected
(blueprint W2 Proposition 3.10(a) with `G' = (V̄[U], Ē[U])`). Proof: `ExitBound.lintegral_hitT_le_refGraph_of_setting3`
(Lemma 3.H on the reference graph: `IsKilledMinimizer.one_sub_div_le_normSqBarrier`). -/
theorem proposition_3_10_refGraph {T : OrthogonalTiling d} {U D : Set (Euc d)} (S : Setting3 T U D)
    {hmin : (refGraph T S.locallyFinite U).EnergyMinimizer} {𝓧 : ProcessFamily (closedCellsMeeting T U)}
    (h𝓧 : IsReflectedWalk (refGraph T S.locallyFinite U) (refRate T S.locallyFinite U volume) hmin 𝓧)
    {A : Set T.V} (hA : A ⊆ cellsMeeting T U) (_hAne : A.Nonempty)
    (hconn : (CellGeometry.inducedGraph T A).Connected) :
    ⨆ (v : closedCellsMeeting T U) (_ : (v : T.V) ∈ A),
        ∫⁻ ω, (hitT (Subtype.val ⁻¹' A)ᶜ (𝓧.trajectory ω) : ℝ≥0∞) ∂𝓧.P v ≤
      ENNReal.ofReal (Metric.diam (starRegion T A) ^ 2 / d) :=
  lintegral_hitT_le_refGraph_of_setting3 S hA hconn h𝓧

/-! ## §3.5 Ends -/

/-- **Definition 3.11** (ends of a graph). Revised paper, PDF p. 24.
Printed: let `𝒫` be the set of rays in `G`. We define an equivalence relation on `𝒫` by saying `P ∼ Q` if there exists another
ray `R` such that `R` contains infinitely many vertices from both `P` and `Q`. An equivalence class of `𝒫` under this relation is
called an end of `G`.
Lean: literal: a ray is an injective `P : ℕ → V` with `P n ∼ P (n + 1)` (`GraphEnds.IsRay`), the relation is
`GraphEnds.ThirdRay` (`range R ∩ range P` and `range R ∩ range Q` infinite), the ends are the quotient `GraphEnds.Ends G` by it,
for any graph (`SimpleGraph V`; for the weighted graph of §3.5, its edges). That the relation is an equivalence relation (the
claim implicit in the definition) is `definition_3_11_equivalence`; it agrees with [GS25, Definition 5.1]
(`definition_3_11_iff`). Proof of the claim: transitivity through the tail relation and the ray construction of blueprint W2
Remark 3.J (`GraphEnds.IsRay.thirdRay_of_sameTail`). -/
def definition_3_11 {V : Type*} (G : SimpleGraph V) : Type _ := Ends G

/-- Definition 3.11: the relation `P ∼ Q` ("some ray contains infinitely many vertices from both `P` and `Q`") is an equivalence
relation on the rays. -/
theorem definition_3_11_equivalence {V : Type*} (G : SimpleGraph V) :
    Equivalence fun P Q : Ray G => ThirdRay G P.1 Q.1 :=
  thirdRay_equivalence

/-- Definition 3.11 agrees with [GS25, Definition 5.1]: `P ∼ Q` iff for every finite `K` tails of `P` and `Q` lie in one connected
component of `G - K` (blueprint W2 Remark 3.J). -/
theorem definition_3_11_iff {V : Type*} {G : SimpleGraph V} {P Q : ℕ → V} (hP : IsRay G P) (hQ : IsRay G Q) :
    ThirdRay G P Q ↔ ∀ K : Set V, K.Finite → SameTail G K P Q :=
  hP.thirdRay_iff_sameTail hQ

/-- The component `C_n(ω)` of PDF p. 24 ("the connected component of `V \ V_n` which contains infinitely many vertices of `P`",
`ω` represented by the ray `P`) is `GraphEnds.endComponent G V_n ω`: it is a connected component of the subgraph induced on
`V \ V_n`, the only one containing infinitely many vertices of `P`. -/
theorem definition_3_11_endComponent {V : Type*} {G : SimpleGraph V} {P : ℕ → V} (hP : IsRay G P) {K : Set V}
    (hK : K.Finite) :
    ∃ C : (G.induce Kᶜ).ConnectedComponent,
      endComponent G K (Ends.mk P hP) = Subtype.val '' {x | (G.induce Kᶜ).connectedComponentMk x = C} ∧
      {n | ∃ h : P n ∉ K, (G.induce Kᶜ).connectedComponentMk ⟨P n, h⟩ = C}.Infinite ∧
      ∀ C' : (G.induce Kᶜ).ConnectedComponent,
        {n | ∃ h : P n ∉ K, (G.induce Kᶜ).connectedComponentMk ⟨P n, h⟩ = C'}.Infinite → C' = C := by
  rw [endComponent_mk hK]
  exact hP.rayComponent_eq_supp hK

/-- **Lemma 3.12**. Revised paper, PDF p. 24.
Printed: (setting of §3.5: `G = (V, E)` a connected, locally finite weighted graph with `V ⊂ ℝ^d`, `(X_t)` the continuous-time
random walk reflected off of `∞` on `G` with any rate function for which the reflected walk exists) suppose `i : {Ends of G} → ℝ^d`
is such that for every end `ω` there is a sequence of finite subsets of `V` increasing to `V` with (3.52)
`lim_n max(sup_{x ∈ C_n(ω)} |i(ω) - x|, sup_{ω' ∈ E^n_ω} |i(ω) - i(ω')|) = 0`. Let `T_∞` be the set of times where `(X_t)`
takes value in the set of ends of `G`, and `X̃_t = X_t` off `T_∞`, `X̃_t = i(X_t)` on `T_∞`. Then `(X̃_t)` is almost surely
continuous on `T_∞`.
Lean: encoding: the walk is any process family with the properties of [GS25, Theorem 1.6] for any rate `w`
(`IsReflectedWalk G w`); `V ⊂ ℝ^d` is an injective `pos : V → ℝ^d`; `T_∞` is the set of times with `X_t = ∞` (`none`), where the
walk's value in the ends is the end `walkEnd` of [GS25, Proposition 5.3]: the first conjunct says that almost surely, at every
`t ∈ T_∞`, exactly one end `e` has the property (G2), and `walkEnd` picks it (it is the value `X_t`); "continuous on `T_∞`" is
continuity of `X̃` at every
point of `T_∞` (the meaning used in the proof and in Remark 3.15; it implies `ContinuousOn`, `lemma_3_12_continuousOn`). `X̃` is
`endModification`; for each fixed `t`, `X̃_t = X_t` almost surely (`lemma_3_12_modification`). Countability of `V` follows
from connectedness and local finiteness. Proof: `GraphEnds.ae_continuousAt_endModification` (on the almost sure event
`IsWalkTrajectory` of PW-WP4B, which is uniform in the exhaustion and the end: blueprint W2 (G2), W2#20; [GS25, Prop 5.3] is
`GraphEnds.existsUnique_isWalkEndAt`, from [GS25, Lemma 5.2] `GraphEnds.IsDirection.exists_end`). -/
theorem lemma_3_12 {V : Type*} {G : ConductanceGraph V} (hG : G.toSimpleGraph.Connected)
    (hlf : ∀ v, {u | G.toSimpleGraph.Adj v u}.Finite) (pos : V → Euc d) (_hpos : Function.Injective pos)
    {w : V → ℝ} {hmin : G.EnergyMinimizer} {𝓧 : ProcessFamily V} (h𝓧 : IsReflectedWalk G w hmin 𝓧)
    (i : Ends G.toSimpleGraph → Euc d) (hi : ∀ ω, EndLimitCondition G.toSimpleGraph pos i ω) (z : V) :
    ∀ᵐ ω ∂𝓧.P z, ∀ t, 𝓧.X t ω = none →
      (∃ e, walkEnd G.toSimpleGraph (𝓧.trajectory ω) t = some e ∧ IsWalkEndAt G.toSimpleGraph (𝓧.trajectory ω) t e ∧
        ∀ e', IsWalkEndAt G.toSimpleGraph (𝓧.trajectory ω) t e' → e' = e) ∧
        ContinuousAt (endModification G.toSimpleGraph pos i (𝓧.trajectory ω)) t := by
  have := countable_of_connected_of_locallyFinite hG hlf
  exact ae_continuousAt_endModification h𝓧 hG hlf pos i hi z

/-- Lemma 3.12, with "continuous on `T_∞`" read as continuity of the restriction of `X̃` to `T_∞`. -/
theorem lemma_3_12_continuousOn {V : Type*} {G : ConductanceGraph V} (hG : G.toSimpleGraph.Connected)
    (hlf : ∀ v, {u | G.toSimpleGraph.Adj v u}.Finite) (pos : V → Euc d) (hpos : Function.Injective pos)
    {w : V → ℝ} {hmin : G.EnergyMinimizer} {𝓧 : ProcessFamily V} (h𝓧 : IsReflectedWalk G w hmin 𝓧)
    (i : Ends G.toSimpleGraph → Euc d) (hi : ∀ ω, EndLimitCondition G.toSimpleGraph pos i ω) (z : V) :
    ∀ᵐ ω ∂𝓧.P z, ContinuousOn (endModification G.toSimpleGraph pos i (𝓧.trajectory ω)) {t | 𝓧.X t ω = none} := by
  filter_upwards [lemma_3_12 hG hlf pos hpos h𝓧 i hi z] with ω hω t ht
  exact (hω t ht).2.continuousWithinAt

/-- Lemma 3.12: `X̃` is a modification of `X`: for each fixed time `t`, almost surely `X_t` is a vertex and `X̃_t` is its
position (property (i) of [GS25, Theorem 1.6]). -/
theorem lemma_3_12_modification {V : Type*} {G : ConductanceGraph V} (pos : V → Euc d) {w : V → ℝ}
    {hmin : G.EnergyMinimizer} {𝓧 : ProcessFamily V} (h𝓧 : IsReflectedWalk G w hmin 𝓧)
    (i : Ends G.toSimpleGraph → Euc d) (z : V) (t : ℝ≥0) :
    ∀ᵐ ω ∂𝓧.P z, ∃ v, 𝓧.X t ω = some v ∧ endModification G.toSimpleGraph pos i (𝓧.trajectory ω) t = pos v := by
  filter_upwards [(h𝓧 z).2.1 t] with ω hω
  obtain ⟨v, hv⟩ := hω.1
  refine ⟨v, hv, ?_⟩
  simp only [endModification, ProcessFamily.trajectory, hv, Option.elim]

/-! ## §3.5 The point of an end of a tiling graph -/

/-- The weighted graph `toConductanceGraph T hfin` has the edges of the tiling graph `(V, E)` (§1.2). -/
theorem proposition_3_14_graph {T : OrthogonalTiling d} (hfin : GraphLocallyFinite T) :
    (toConductanceGraph T hfin).toSimpleGraph = tilingGraph T := by
  ext v w
  exact T.conductanceReal_pos_iff

/-- **Proposition 3.14**. Revised paper, PDF p. 25.
Printed: let `G = (V, E)` be a bounded orthogonal tiling graph whose singular set is totally disconnected. Then there exists a map
`i : {Ends of G} → ℝ^d` which satisfies (3.52).
Lean: literal: an orthogonal tiling graph is locally finite (§1.2, `hfin`), bounded is `⋃_v P_v` bounded, the singular set (1.9)
is `singularSet T`; the ends are those of the tiling graph (`proposition_3_14_graph`); (3.52) at every end, each with its own
exhaustion (`EndLimitCondition`, positions `T.pos`). No connectedness is needed. The map is `GraphEnds.endPoint`, the common limit
of the positions along the rays of the end (`proposition_3_14_tendsto`). Proof (the paper's, corrected as in blueprint W2
Prop 3.14): finite crossings (`GraphEnds.finiteCrossings_toConductanceGraph`, from Lemma 3.13 `exists_isOpen_frontier_disjoint`
and `finite_cellsMeeting_of_isCompact`), rays converge (`GraphEnds.IsRay.exists_tendsto`), equivalent rays have equal limits
(`GraphEnds.IsRay.eq_of_thirdRay`), and (3.52) with `V_n` = the first `n + 1` vertices of an enumeration and the crossing vertices
of `O_0, …, O_n` (`GraphEnds.endLimitCondition_endPoint`). -/
theorem proposition_3_14 (T : OrthogonalTiling d) (hfin : GraphLocallyFinite T)
    (hb : Bornology.IsBounded (⋃ v, (T.cell v).carrier)) (hX : IsTotallyDisconnected (singularSet T)) :
    ∃ i : Ends (toConductanceGraph T hfin).toSimpleGraph → Euc d,
      ∀ ω, EndLimitCondition (toConductanceGraph T hfin).toSimpleGraph T.pos i ω :=
  ⟨endPoint _ T.pos, endLimitCondition_endPoint (finiteCrossings_toConductanceGraph hfin hX)
    (isBounded_range_tiling_pos hb)⟩

/-- Proposition 3.14 (proof): every ray of a bounded orthogonal tiling graph with totally disconnected singular set converges, to
the point `endPoint` of its end (so equivalent rays have the same limit). -/
theorem proposition_3_14_tendsto (T : OrthogonalTiling d) (hfin : GraphLocallyFinite T)
    (hb : Bornology.IsBounded (⋃ v, (T.cell v).carrier)) (hX : IsTotallyDisconnected (singularSet T)) {P : ℕ → T.V}
    (hP : IsRay (toConductanceGraph T hfin).toSimpleGraph P) :
    Tendsto (fun n => T.pos (P n)) atTop (𝓝 (endPoint _ T.pos (Ends.mk P hP))) :=
  tendsto_endPoint (finiteCrossings_toConductanceGraph hfin hX) (isBounded_range_tiling_pos hb) hP

/-- **Remark 3.15**. Revised paper, PDF p. 25.
Printed: together Lemma 3.12 and Proposition 3.14 imply that if the singular set of an orthogonal tiling graph is totally
disconnected, there is a modification of the continuous-time random walk reflected off of `∞` on the graph which is continuous at
the infinite times. On such a graph the variant that linearly interpolates between states becomes a genuinely continuous function
after redefining the value of the walk at the infinite times.
Lean: encoding: the tiling graph is bounded (the standing assumption of §3, needed by Proposition 3.14; for an unbounded tiling
graph rays may leave to Euclidean infinity) and connected (the standing assumption of §3.5, under which the walk is defined); the
walk is every reflected walk on it with any rate `w`. The map `i` is that of Proposition 3.14 (it satisfies (3.52)) and does not
depend on the walk; the modification is `X̃ = endModification` (first claim: `X̃_t = X_t` a.s. for each `t`, and a.s. `X̃` is
continuous at every `∞`-time); the linear interpolation is PW-WP4A's `interpolation` (affine on each holding interval from the
position of the vertex to that of the next one) with the values of `X̃` at the `∞`-times, and it is a.s. continuous on `[0, ∞)`.
Proof: Proposition 3.14 (`GraphEnds.endLimitCondition_endPoint`), Lemma 3.12 (`GraphEnds.continuousAt_endModification`), and
`GraphEnds.continuous_interpolation_endModification` (PW-WP4B's `continuous_interpolation_endPosition`; at every `∞`-time `X̃`
equals the limit of the positions, `GraphEnds.endModification_eq_endPosition`). -/
theorem remark_3_15 (T : OrthogonalTiling d) (hfin : GraphLocallyFinite T)
    (hb : Bornology.IsBounded (⋃ v, (T.cell v).carrier)) (hG : (toConductanceGraph T hfin).toSimpleGraph.Connected)
    (hX : IsTotallyDisconnected (singularSet T)) :
    ∃ i : Ends (toConductanceGraph T hfin).toSimpleGraph → Euc d,
      (∀ ω, EndLimitCondition (toConductanceGraph T hfin).toSimpleGraph T.pos i ω) ∧
      ∀ {w : T.V → ℝ} {hmin : (toConductanceGraph T hfin).EnergyMinimizer} {𝓧 : ProcessFamily T.V},
        IsReflectedWalk (toConductanceGraph T hfin) w hmin 𝓧 → ∀ z : T.V,
          (∀ t, ∀ᵐ ω ∂𝓧.P z, ∃ v, 𝓧.X t ω = some v ∧
            endModification (toConductanceGraph T hfin).toSimpleGraph T.pos i (𝓧.trajectory ω) t = T.pos v) ∧
          ∀ᵐ ω ∂𝓧.P z,
            (∀ t, 𝓧.X t ω = none →
              ContinuousAt (endModification (toConductanceGraph T hfin).toSimpleGraph T.pos i (𝓧.trajectory ω)) t) ∧
            Continuous (interpolation T.pos (𝓧.trajectory ω)
              (endModification (toConductanceGraph T hfin).toSimpleGraph T.pos i (𝓧.trajectory ω))) := by
  set G := toConductanceGraph T hfin with hGdef
  have hcross : FiniteCrossings G.toSimpleGraph T.pos := finiteCrossings_toConductanceGraph hfin hX
  have hbdd := isBounded_range_tiling_pos hb
  have hi : ∀ ω, EndLimitCondition G.toSimpleGraph T.pos (endPoint G.toSimpleGraph T.pos) ω :=
    endLimitCondition_endPoint hcross hbdd
  have hlf : ∀ v, {u | G.toSimpleGraph.Adj v u}.Finite := fun v =>
    (hfin v).subset fun u hu => T.conductanceReal_pos_iff.1 hu
  refine ⟨endPoint G.toSimpleGraph T.pos, hi, fun {w hmin 𝓧} h𝓧 z => ⟨fun t => ?_, ?_⟩⟩
  · exact lemma_3_12_modification T.pos h𝓧 _ z t
  · rcases subsingleton_or_nontrivial T.V with hV | hV
    · filter_upwards [ae_forall_ne_none_of_subsingleton h𝓧 z] with ω hω
      refine ⟨fun t ht => absurd ht (hω t), ?_⟩
      have hZ : endModification G.toSimpleGraph T.pos (endPoint G.toSimpleGraph T.pos) (𝓧.trajectory ω) =
          fun _ => T.pos z := by
        funext r
        rcases hr : 𝓧.trajectory ω r with _ | v
        · exact absurd hr (hω r)
        · simp only [endModification, hr, Option.elim, Subsingleton.elim v z]
      have hI : interpolation T.pos (𝓧.trajectory ω)
          (endModification G.toSimpleGraph T.pos (endPoint G.toSimpleGraph T.pos) (𝓧.trajectory ω)) =
          fun _ => T.pos z := by
        funext r
        rw [interpolation_eq_of_forall_not_mem fun v w s t hI _ => hI.ne (Subsingleton.elim w v), hZ]
      rw [hI]
      exact continuous_const
    · filter_upwards [ae_isWalkTrajectory h𝓧 hG hlf z] with ω hx
      have hc : ∀ t, 𝓧.trajectory ω t = none →
          ContinuousAt (endModification G.toSimpleGraph T.pos (endPoint G.toSimpleGraph T.pos) (𝓧.trajectory ω)) t :=
        fun t ht => continuousAt_endModification hx T.pos _ hi ht
      exact ⟨hc, continuous_interpolation_endModification hx ((finiteCrossings_iff G T.pos).1 hcross) hbdd hc⟩

end ParameterizedWalk.Paper
