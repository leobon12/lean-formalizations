import ParameterizedWalk.Walk.LocalPath
import ParameterizedWalk.Path.WalkVersion
import ParameterizedWalk.Frozen.UniformWalkConvergence
import ParameterizedWalk.Frozen.ParamRate

/-!
# Paper Lemma 2.22: the stopped law does not depend on the reference graph (PW-WP3C)

Blueprint W1 Setup 1.4(b), Lemma 2.22, rulings W10, W15.

* `LocalWalks.map_stoppedVersionPath_eq`: **Paper Lemma 2.22 for two graphs agreeing around `W`**: the laws of the stopped
  interpolated paths in `PathSpace` agree;
* `IsReferenceGraph`: a reference graph of Setup 1.4(b), with a rate function; `IsReferenceGraph.map_stoppedPath_eq`:
  **the stopped law is the same for two reference graphs**;
* `isReferenceGraph_refGraph`, `isReferenceGraph_toConductanceGraph`: the minimal reference graph and the paper's `G_n` under
  `LiteralHypotheses` ("`G_n` connected and `μ(P_v) > 0` for all `v`", with `∑ μ(P_v) < ∞`);
* `literalWalkLaw_eq_walkLaw`: **the transfer to the literal `G_n`**: the law of the stopped walk on `G_n` is `walkLaw`;
* `UniformWalkConvergence.literal`: the conclusion (1.16)/(1.17) for the walks on the literal `G_n` (`LiteralWalkConvergence`). Once
  Theorem 1.8 or 1.9 is sealed, its literal form is one application of this theorem.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

universe u

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk Theorem16

variable {d : ℕ}

/-- The path `t ↦ Y_{t ∧ τ}` of a process with values in a graph with positions `pos`, `τ` the exit time from `U` of the unmodified
interpolation: `walkPath` for an arbitrary graph. -/
noncomputable def stoppedVersionPath {V : Type*} {Ω : Type*} (pos : V → Euc d) (U : Set (Euc d)) (X : ℝ≥0 → Ω → Option V)
    (Y : Ω → C(ℝ≥0, Euc d)) (ω : Ω) : PathSpace d :=
  ⟨stopAt (Y ω) (interpolatedExitTime pos U (fun t => X t ω))⟩

/-! ## Two graphs agreeing around `W` -/

section Abstract

variable {L V V' : Type u} [Countable V] [Nontrivial V] [Countable V'] [Nontrivial V']
  {G : ConductanceGraph V} {G' : ConductanceGraph V'} {w : V → ℝ} {w' : V' → ℝ}
  {hmin : G.EnergyMinimizer} {hmin' : G'.EnergyMinimizer} {𝓧 : ProcessFamily V} {𝓧' : ProcessFamily V'}
  {e : L → V} {e' : L → V'} {W : Set L}

omit [Countable V] [Nontrivial V] [Countable V'] [Nontrivial V'] in
/-- A jump out of `e '' W` ends at a local vertex. -/
lemma LocalIso.jump_mem_range (h : LocalIso G G' e e' W) {l : L} (hl : l ∈ W) {v : V} (hadj : G.toSimpleGraph.Adj (e l) v) :
    v ∈ range e := by
  by_contra hv
  have hpos : 0 < G.c (e l) v := hadj
  rw [h.c_out l hl v hv] at hpos
  exact lt_irrefl _ hpos

variable (D : LocalWalks G G' w w' hmin hmin' 𝓧 𝓧' e e' W)

include D

omit [Countable V'] [Nontrivial V'] in
/-- The pathwise inputs of `stopAt_eq_stoppedPathOf` hold almost surely under the first walk. -/
lemma LocalWalks.ae_localTrajectory {pos : V → Euc d} {U : Set (Euc d)} (hoff : ∀ v, v ∉ e '' W → pos v ∉ U)
    (hlf : ∀ v, {u | G.toSimpleGraph.Adj v u}.Finite) (z : L) {Y : 𝓧.Ω → C(ℝ≥0, Euc d)}
    (hint : ∀ᵐ ω ∂𝓧.P (e z), InterpolatesOn pos (𝓧.trajectory ω) (Y ω)) :
    ∀ᵐ ω ∂𝓧.P (e z), LocalTrajectory pos U W e (𝓧.trajectory ω) (Y ω) := by
  obtain ⟨hstart, -⟩ := D.walk (e z)
  filter_upwards [ae_isWalkTrajectory D.walk D.conn hlf (e z), hint, hstart, ae_forall_dyadic_exists_some D.walk (e z)]
    with ω hw hi hs hdy
  refine ⟨D.iso.inj, hw.regular, (Y ω).continuous, hi, hw.chain, ?_, hoff, fun n k => hdy n k, ⟨z, hs⟩⟩
  rintro v u s t hI ⟨l, hl, rfl⟩
  exact D.iso.jump_mem_range hl (hw.adj _ _ _ _ hI)

/-- **Paper Lemma 2.22**: for two reflected walks on graphs agreeing around `W`, with the same rates on `W`, positions compatible on
the local vertices and off `U` outside `W`, and continuous versions of the interpolations, the stopped interpolated paths have the
same law. -/
theorem LocalWalks.map_stoppedVersionPath_eq {pos : V → Euc d} {pos' : V' → Euc d} {U : Set (Euc d)} (hU : IsOpen U)
    (hpos : ∀ l, pos (e l) = pos' (e' l)) (hoff : ∀ v, v ∉ e '' W → pos v ∉ U) (hoff' : ∀ v, v ∉ e' '' W → pos' v ∉ U)
    (hlf : ∀ v, {u | G.toSimpleGraph.Adj v u}.Finite) (hlf' : ∀ v, {u | G'.toSimpleGraph.Adj v u}.Finite) (z : L)
    {Y : 𝓧.Ω → C(ℝ≥0, Euc d)} {Y' : 𝓧'.Ω → C(ℝ≥0, Euc d)}
    (hint : ∀ᵐ ω ∂𝓧.P (e z), InterpolatesOn pos (𝓧.trajectory ω) (Y ω))
    (hint' : ∀ᵐ ω ∂𝓧'.P (e' z), InterpolatesOn pos' (𝓧'.trajectory ω) (Y' ω)) :
    (𝓧.P (e z)).map (stoppedVersionPath pos U 𝓧.X Y) = (𝓧'.P (e' z)).map (stoppedVersionPath pos' U 𝓧'.X Y') := by
  have hinj := D.iso.inj
  have hinj' := D.iso.inj'
  have : Countable L := hinj.countable
  have hposL : pos' ∘ e' = pos ∘ e := funext fun l => (hpos l).symm
  -- the functional
  let Φ : Trajectory L → ℝ≥0 → Euc d := fun ξ r => stoppedPathOf (pos ∘ e) U W ξ r
  have hΦ : Measurable Φ := measurable_pi_iff.2 fun r => measurable_stoppedPathOf (pos ∘ e) hU W r
  have hev : Measurable fun f : PathSpace d => ⇑f.path := measurable_coeFn.comp PathSpace.measurable_path
  -- one side
  have side : ∀ {V₁ : Type u} [Countable V₁] {e₁ : L → V₁} {𝓧₁ : ProcessFamily V₁} {pos₁ : V₁ → Euc d}
      {Y₁ : 𝓧₁.Ω → C(ℝ≥0, Euc d)} (_ : pos₁ ∘ e₁ = pos ∘ e) (z₁ : V₁)
      (_ : ∀ᵐ ω ∂𝓧₁.P z₁, LocalTrajectory pos₁ U W e₁ (𝓧₁.trajectory ω) (Y₁ ω)),
      ((𝓧₁.P z₁).map (stoppedVersionPath pos₁ U 𝓧₁.X Y₁)).map (fun f : PathSpace d => ⇑f.path) =
        ((𝓧₁.law z₁).map (stoppedLocal (e₁ '' W) e₁)).map Φ := by
    intro V₁ _ e₁ 𝓧₁ pos₁ Y₁ hp z₁ hae
    have hm : AEMeasurable (stoppedVersionPath pos₁ U 𝓧₁.X Y₁) (𝓧₁.P z₁) :=
      aemeasurable_stoppedVersion hU 𝓧₁.measurable_X (hae.mono fun _ hω => ⟨hω.regular, hω.interp⟩)
    rw [AEMeasurable.map_map_of_aemeasurable hev.aemeasurable hm, ProcessFamily.law,
      Measure.map_map (measurable_stoppedLocal _ _) (measurable_trajectory _),
      Measure.map_map hΦ ((measurable_stoppedLocal _ _).comp (measurable_trajectory _))]
    refine Measure.map_congr ?_
    filter_upwards [hae] with ω hω
    funext r
    have := hω.stopAt_eq_stoppedPathOf hU r
    rw [hp] at this
    exact this
  refine PathSpace.measure_eq_of_map_eval_eq ?_
  rw [side rfl (e z) (D.ae_localTrajectory hoff hlf z hint),
    side hposL (e' z) (LocalWalks.ae_localTrajectory (D := ⟨D.iso.symm, D.conn', D.conn, D.pos', D.pos, D.summable',
      D.summable, fun l hl => (D.rate_eq l hl).symm, D.walk', D.walk⟩) hoff' hlf' z hint'),
    D.map_stoppedLocal_eq z]

end Abstract

/-! ## Reference graphs -/

section Reference

variable (T : OrthogonalTiling d) (hfin : GraphLocallyFinite T) (U : Set (Euc d)) (μ : Measure (Euc d))

/-- **A reference graph with a rate function** (blueprint Setup 1.4(b)): a connected subgraph `H` of `G_n` containing every edge of
`G_n` with an endpoint in `V[U]`, with the conductances `a`, and a rate `m > 0` with `m = π_H/μ(P_v)` on `V[U]` and `∑ π_H/m < ∞`. Its
vertices are given by an injection `ι` into the cells. -/
structure IsReferenceGraph {V : Type} (H : ConductanceGraph V) (ι : V → T.V) (m : V → ℝ) : Prop where
  inj : Function.Injective ι
  covers : ∀ v ∈ closedCellsMeeting T U, v ∈ range ι
  conn : H.toSimpleGraph.Connected
  c_touch : ∀ a b, ι a ∈ cellsMeeting T U ∨ ι b ∈ cellsMeeting T U → H.c a b = T.conductanceReal (ι a) (ι b)
  c_sub : ∀ a b, H.Adj a b → T.adj (ι a) (ι b)
  rate_pos : ∀ a, 0 < m a
  rate_eq : ∀ a, ι a ∈ cellsMeeting T U → m a = H.pi a / cellMass T μ (ι a)
  summable : Summable fun a => H.pi a / m a

variable {T hfin U μ}

/-- The vertex of a reference graph over a vertex of `\overline{V[U]}`. -/
noncomputable def IsReferenceGraph.vertex {V : Type} {H : ConductanceGraph V} {ι : V → T.V} {m : V → ℝ}
    (h : IsReferenceGraph T U μ H ι m) (l : closedCellsMeeting T U) : V :=
  (h.covers l l.2).choose

lemma IsReferenceGraph.iota_vertex {V : Type} {H : ConductanceGraph V} {ι : V → T.V} {m : V → ℝ}
    (h : IsReferenceGraph T U μ H ι m) (l : closedCellsMeeting T U) : ι (h.vertex l) = l :=
  (h.covers l l.2).choose_spec

lemma IsReferenceGraph.vertex_injective {V : Type} {H : ConductanceGraph V} {ι : V → T.V} {m : V → ℝ}
    (h : IsReferenceGraph T U μ H ι m) : Function.Injective h.vertex := fun l l' hll => by
  have := congrArg ι hll
  rw [h.iota_vertex, h.iota_vertex] at this
  exact Subtype.ext this

/-- The local vertices of `V[U]`. -/
def localCells (T : OrthogonalTiling d) (U : Set (Euc d)) : Set (closedCellsMeeting T U) :=
  {l | (l : T.V) ∈ cellsMeeting T U}

lemma IsReferenceGraph.vertex_eq {V : Type} {H : ConductanceGraph V} {ι : V → T.V} {m : V → ℝ}
    (h : IsReferenceGraph T U μ H ι m) {a : V} (ha : ι a ∈ closedCellsMeeting T U) :
    h.vertex ⟨ι a, ha⟩ = a :=
  h.inj (h.iota_vertex _)

/-- Off `V[U]`, the marked point of a cell is off `U`. -/
lemma pos_notMem_of_notMem_cellsMeeting {v : T.V} (hv : v ∉ cellsMeeting T U) : T.pos v ∉ U := fun hU =>
  hv ⟨T.pos v, interior_subset (T.pos_mem_interior v), hU⟩

lemma IsReferenceGraph.pos_off {V : Type} {H : ConductanceGraph V} {ι : V → T.V} {m : V → ℝ}
    (h : IsReferenceGraph T U μ H ι m) (a : V) (ha : a ∉ h.vertex '' localCells T U) : T.pos (ι a) ∉ U := by
  refine pos_notMem_of_notMem_cellsMeeting fun hc => ha ?_
  have hcl : ι a ∈ closedCellsMeeting T U := Or.inl hc
  exact ⟨⟨ι a, hcl⟩, hc, h.vertex_eq hcl⟩

lemma IsReferenceGraph.adj_finite {V : Type} {H : ConductanceGraph V} {ι : V → T.V} {m : V → ℝ}
    (h : IsReferenceGraph T U μ H ι m) (hfin : GraphLocallyFinite T) (a : V) :
    {b | H.toSimpleGraph.Adj a b}.Finite :=
  ((hfin (ι a)).preimage h.inj.injOn).subset fun _ hb => h.c_sub _ _ hb

/-- Two reference graphs agree around `V[U]`. -/
theorem IsReferenceGraph.localIso {V V' : Type} {H : ConductanceGraph V} {ι : V → T.V} {m : V → ℝ}
    {H' : ConductanceGraph V'} {ι' : V' → T.V} {m' : V' → ℝ} (h : IsReferenceGraph T U μ H ι m)
    (h' : IsReferenceGraph T U μ H' ι' m') : LocalIso H H' h.vertex h'.vertex (localCells T U) := by
  have hout : ∀ {V₁ : Type} {H₁ : ConductanceGraph V₁} {ι₁ : V₁ → T.V} {m₁ : V₁ → ℝ}
      (h₁ : IsReferenceGraph T U μ H₁ ι₁ m₁) (l : closedCellsMeeting T U), l ∈ localCells T U → ∀ v, v ∉ range h₁.vertex →
      H₁.c (h₁.vertex l) v = 0 := by
    intro V₁ H₁ ι₁ m₁ h₁ l hl v hv
    have hl' : ι₁ (h₁.vertex l) ∈ cellsMeeting T U := by rw [h₁.iota_vertex]; exact hl
    rw [h₁.c_touch _ _ (Or.inl hl')]
    refine conductanceReal_of_not_adj T fun hadj => hv ?_
    have hcl : ι₁ v ∈ closedCellsMeeting T U := mem_closedCellsMeeting_of_adj T hl' hadj
    exact ⟨⟨ι₁ v, hcl⟩, h₁.vertex_eq hcl⟩
  refine ⟨h.vertex_injective, h'.vertex_injective, fun l hl k => ?_, hout h, hout h'⟩
  have hl1 : ι (h.vertex l) ∈ cellsMeeting T U := by rw [h.iota_vertex]; exact hl
  have hl2 : ι' (h'.vertex l) ∈ cellsMeeting T U := by rw [h'.iota_vertex]; exact hl
  rw [h.c_touch _ _ (Or.inl hl1), h'.c_touch _ _ (Or.inl hl2), h.iota_vertex, h.iota_vertex, h'.iota_vertex,
    h'.iota_vertex]

/-- Two reference graphs of a tiling with their walks form the data of Paper Lemma 2.22. -/
theorem IsReferenceGraph.localWalks {V V' : Type} {H : ConductanceGraph V} {ι : V → T.V} {m : V → ℝ}
    {H' : ConductanceGraph V'} {ι' : V' → T.V} {m' : V' → ℝ} (h : IsReferenceGraph T U μ H ι m)
    (h' : IsReferenceGraph T U μ H' ι' m') {hmin : H.EnergyMinimizer} {hmin' : H'.EnergyMinimizer} {𝓧 : ProcessFamily V}
    {𝓧' : ProcessFamily V'} (hw : IsReflectedWalk H m hmin 𝓧) (hw' : IsReflectedWalk H' m' hmin' 𝓧') :
    LocalWalks H H' m m' hmin hmin' 𝓧 𝓧' h.vertex h'.vertex (localCells T U) := by
  have hloc := h.localIso h'
  refine ⟨hloc, h.conn, h'.conn, h.rate_pos, h'.rate_pos, h.summable, h'.summable, fun l hl => ?_, hw, hw'⟩
  have hl1 : ι (h.vertex l) ∈ cellsMeeting T U := by rw [h.iota_vertex]; exact hl
  have hl2 : ι' (h'.vertex l) ∈ cellsMeeting T U := by rw [h'.iota_vertex]; exact hl
  rw [h.rate_eq _ hl1, h'.rate_eq _ hl2, hloc.pi_eq hl, h.iota_vertex, h'.iota_vertex]

/-- **Paper Lemma 2.22, on the cylinder σ-algebra of the trajectories**: for two reference graphs, the walks stopped at the first visit
to the complement of `V[U]`, relabelled by `\overline{V[U]}`, have the same law. No continuous version is needed. -/
theorem IsReferenceGraph.map_stoppedLocal_eq {V V' : Type} [Nontrivial V] [Nontrivial V'] {H : ConductanceGraph V} {ι : V → T.V}
    {m : V → ℝ} {H' : ConductanceGraph V'} {ι' : V' → T.V} {m' : V' → ℝ} (h : IsReferenceGraph T U μ H ι m)
    (h' : IsReferenceGraph T U μ H' ι' m') {hmin : H.EnergyMinimizer} {hmin' : H'.EnergyMinimizer} {𝓧 : ProcessFamily V}
    {𝓧' : ProcessFamily V'} (hw : IsReflectedWalk H m hmin 𝓧) (hw' : IsReflectedWalk H' m' hmin' 𝓧')
    (z : closedCellsMeeting T U) :
    (𝓧.law (h.vertex z)).map (stoppedLocal (h.vertex '' localCells T U) h.vertex) =
      (𝓧'.law (h'.vertex z)).map (stoppedLocal (h'.vertex '' localCells T U) h'.vertex) := by
  have hc : Countable V := h.inj.countable
  have hc' : Countable V' := h'.inj.countable
  exact (h.localWalks h' hw hw').map_stoppedLocal_eq z

/-- **Paper Lemma 2.22, for two reference graphs of a tiling**: for all starting points in `\overline{V[U]}`, the stopped interpolated
paths of the two walks have the same law in `PathSpace`. -/
theorem IsReferenceGraph.map_stoppedPath_eq {V V' : Type} [Nontrivial V] [Nontrivial V'] {H : ConductanceGraph V} {ι : V → T.V}
    {m : V → ℝ} {H' : ConductanceGraph V'} {ι' : V' → T.V} {m' : V' → ℝ} (h : IsReferenceGraph T U μ H ι m)
    (h' : IsReferenceGraph T U μ H' ι' m') (hfin : GraphLocallyFinite T) (hU : IsOpen U) {hmin : H.EnergyMinimizer}
    {hmin' : H'.EnergyMinimizer} {𝓧 : ProcessFamily V} {𝓧' : ProcessFamily V'} (hw : IsReflectedWalk H m hmin 𝓧)
    (hw' : IsReflectedWalk H' m' hmin' 𝓧') {x : V} {x' : V'} (hx : ι x = ι' x') (hxc : ι x ∈ closedCellsMeeting T U)
    {Y : 𝓧.Ω → C(ℝ≥0, Euc d)} {Y' : 𝓧'.Ω → C(ℝ≥0, Euc d)}
    (hint : ∀ᵐ ω ∂𝓧.P x, InterpolatesOn (fun a => T.pos (ι a)) (𝓧.trajectory ω) (Y ω))
    (hint' : ∀ᵐ ω ∂𝓧'.P x', InterpolatesOn (fun a => T.pos (ι' a)) (𝓧'.trajectory ω) (Y' ω)) :
    (𝓧.P x).map (stoppedVersionPath (fun a => T.pos (ι a)) U 𝓧.X Y) =
      (𝓧'.P x').map (stoppedVersionPath (fun a => T.pos (ι' a)) U 𝓧'.X Y') := by
  have hc : Countable V := h.inj.countable
  have hc' : Countable V' := h'.inj.countable
  have D := h.localWalks h' hw hw'
  set z : closedCellsMeeting T U := ⟨ι x, hxc⟩ with hz
  have hez : h.vertex z = x := h.vertex_eq hxc
  have hez' : h'.vertex z = x' := h'.inj (by rw [h'.iota_vertex]; exact hx)
  have key := D.map_stoppedVersionPath_eq (pos := fun a => T.pos (ι a)) (pos' := fun a => T.pos (ι' a)) hU
    (fun l => by simp only [h.iota_vertex, h'.iota_vertex]) h.pos_off h'.pos_off (h.adj_finite hfin) (h'.adj_finite hfin) z
    (Y := Y) (Y' := Y') (by rw [hez]; exact hint) (by rw [hez']; exact hint')
  rwa [hez, hez'] at key

end Reference

/-- **The minimal reference graph** `(\overline{V[U]}, \overline{E[U]})` with the rate `π_H/μ(P_v)` is a reference graph. -/
theorem isReferenceGraph_refGraph {T : OrthogonalTiling d} {hfin : GraphLocallyFinite T} {U : Set (Euc d)} {μ : Measure (Euc d)}
    [Nontrivial (closedCellsMeeting T U)] (hconn : (refGraph T hfin U).toSimpleGraph.Connected)
    (hmass : ∀ v : closedCellsMeeting T U, 0 < cellMass T μ v)
    (hs : Summable fun v : closedCellsMeeting T U => cellMass T μ v) :
    IsReferenceGraph T U μ (refGraph T hfin U) Subtype.val (refRate T hfin U μ) where
  inj := Subtype.val_injective
  covers := fun v hv => ⟨⟨v, hv⟩, rfl⟩
  conn := hconn
  c_touch := fun a b hab => by
    classical
    rw [refGraph_c_apply]
    exact ite_eq_left_iff.2 fun hc => absurd hab hc
  c_sub := fun a b hab => ((refGraph_adj_iff T hfin U a b).1 hab).2
  rate_pos := refRate_pos hconn hmass
  rate_eq := fun _ _ => rfl
  summable := summable_pi_div_refRate hconn hs

/-- The hypotheses under which the paper's literal walk on `G_n` makes sense (ruling W15): `G_n` connected, with at least two
vertices, `μ(P_v) > 0` for all `v`, and `∑_v μ(P_v) < ∞`. -/
structure LiteralHypotheses (T : OrthogonalTiling d) (hfin : GraphLocallyFinite T) (μ : Measure (Euc d)) : Prop where
  conn : (toConductanceGraph T hfin).toSimpleGraph.Connected
  nontrivial : Nontrivial T.V
  mass_pos : ∀ v, 0 < cellMass T μ v
  summable : Summable fun v => cellMass T μ v

/-- **The paper's graph** `G_n` with the rate `π/μ(P_v)` is a reference graph. -/
theorem LiteralHypotheses.isReferenceGraph {T : OrthogonalTiling d} {hfin : GraphLocallyFinite T} {μ : Measure (Euc d)}
    (hL : LiteralHypotheses T hfin μ) (U : Set (Euc d)) :
    IsReferenceGraph T U μ (toConductanceGraph T hfin) id (paramRate T hfin μ) := by
  have := hL.nontrivial
  have hpi := (toConductanceGraph T hfin).pi_pos_of_connected hL.conn
  refine ⟨Function.injective_id, fun v _ => ⟨v, rfl⟩, hL.conn, fun _ _ _ => rfl, fun a b hab => ?_,
    fun a => div_pos (hpi a) (hL.mass_pos a), fun _ _ => rfl, hL.summable.congr fun v => ?_⟩
  · by_contra hc
    have hpos : 0 < T.conductanceReal a b := hab
    have hz : T.conductanceReal a b = 0 := conductanceReal_of_not_adj T hc
    rw [hz] at hpos
    exact lt_irrefl _ hpos
  · rw [paramRate, div_div_cancel₀ (hpi v).ne']

/-! ## The walk on the literal `G_n` -/

section Literal

variable {T : OrthogonalTiling d} {hfin : GraphLocallyFinite T} {U : Set (Euc d)} {μ : Measure (Euc d)}

/-- A continuous version of the interpolated walk on the paper's literal `G_n` with the rate `π/μ(P_v)`, started at `v₀`
(blueprint Setup 1.4(b)--(f) for `H_n = G_n`). -/
structure IsLiteralWalkVersion (T : OrthogonalTiling d) (hfin : GraphLocallyFinite T) (μ : Measure (Euc d)) (v₀ : T.V)
    (𝓧 : ProcessFamily T.V) (Y : 𝓧.Ω → C(ℝ≥0, Euc d)) : Prop where
  walk : ∃ hmin : (toConductanceGraph T hfin).EnergyMinimizer,
    IsReflectedWalk (toConductanceGraph T hfin) (paramRate T hfin μ) hmin 𝓧
  interpolates : ∀ᵐ ω ∂𝓧.P v₀, InterpolatesOn T.pos (𝓧.trajectory ω) (Y ω)

/-- The stopped path on the literal `G_n`. -/
noncomputable def literalWalkPath (T : OrthogonalTiling d) (U : Set (Euc d)) (𝓧 : ProcessFamily T.V)
    (Y : 𝓧.Ω → C(ℝ≥0, Euc d)) (ω : 𝓧.Ω) : PathSpace d :=
  stoppedVersionPath T.pos U 𝓧.X Y ω

/-- The law of the stopped path on the literal `G_n`, from `v₀`. -/
noncomputable def literalWalkLaw (T : OrthogonalTiling d) (U : Set (Euc d)) (v₀ : T.V) (𝓧 : ProcessFamily T.V)
    (Y : 𝓧.Ω → C(ℝ≥0, Euc d)) : Measure (PathSpace d) :=
  (𝓧.P v₀).map (literalWalkPath T U 𝓧 Y)

/-- The stopped path on the literal `G_n` is a.e. measurable. -/
theorem IsLiteralWalkVersion.aemeasurable_literalWalkPath (hL : LiteralHypotheses T hfin μ) (hU : IsOpen U) {v₀ : T.V}
    {𝓧 : ProcessFamily T.V} {Y : 𝓧.Ω → C(ℝ≥0, Euc d)} (hv : IsLiteralWalkVersion T hfin μ v₀ 𝓧 Y) :
    AEMeasurable (literalWalkPath T U 𝓧 Y) (𝓧.P v₀) := by
  have := hL.nontrivial
  obtain ⟨hmin, hw⟩ := hv.walk
  have hin : ∀ᵐ ω ∂𝓧.P v₀, IsRegularTrajectory (𝓧.trajectory ω) ∧ InterpolatesOn T.pos (𝓧.trajectory ω) (Y ω) := by
    filter_upwards [ae_isWalkTrajectory hw hL.conn ((hL.isReferenceGraph U).adj_finite hfin) v₀, hv.interpolates]
      with ω h1 h2
    exact ⟨h1.regular, h2⟩
  exact aemeasurable_stoppedVersion hU 𝓧.measurable_X hin

/-- **The transfer to the literal `G_n`** (Paper Lemma 2.22, rulings W10, W15): under `LiteralHypotheses`, the law of the stopped walk on
the literal `G_n` started at `v₀ ∈ \overline{V[U]}` is the law `walkLaw` of the walk on the minimal reference graph. -/
theorem literalWalkLaw_eq_walkLaw (hU : IsOpen U) (hL : LiteralHypotheses T hfin μ)
    (hconn : (refGraph T hfin U).toSimpleGraph.Connected) {v₀ : closedCellsMeeting T U}
    {𝓧 : ProcessFamily (closedCellsMeeting T U)} {Y : 𝓧.Ω → C(ℝ≥0, Euc d)}
    (hv : IsInterpolatedWalkVersion T hfin U μ v₀ 𝓧 Y) {𝓧' : ProcessFamily T.V} {Y' : 𝓧'.Ω → C(ℝ≥0, Euc d)}
    (hv' : IsLiteralWalkVersion T hfin μ (v₀ : T.V) 𝓧' Y') :
    literalWalkLaw T U (v₀ : T.V) 𝓧' Y' = walkLaw U v₀ 𝓧 Y := by
  have := hL.nontrivial
  have hnt : Nontrivial (closedCellsMeeting T U) := hv.walk.nontrivial v₀
  obtain ⟨hmin, hw⟩ := hv.walk
  obtain ⟨hmin', hw'⟩ := hv'.walk
  have href : IsReferenceGraph T U μ (refGraph T hfin U) Subtype.val (refRate T hfin U μ) :=
    isReferenceGraph_refGraph hconn (fun v => hL.mass_pos v) (hL.summable.subtype _)
  exact ((hL.isReferenceGraph U).map_stoppedPath_eq href hfin hU hw' hw (x := (v₀ : T.V)) (x' := v₀) rfl v₀.2
    hv'.interpolates hv.interpolates)

/-- Finite crossings for the literal `G_n` (as for the reference graph, `hasFiniteCrossings_refGraph`). -/
theorem hasFiniteCrossings_toConductanceGraph (hfin : GraphLocallyFinite T) (hX : IsTotallyDisconnected (singularSet T)) :
    HasFiniteCrossings (toConductanceGraph T hfin) T.pos := by
  classical
  intro p ε hε
  obtain ⟨O, hOo, hpO, hOb, hOX⟩ := exists_isOpen_frontier_disjoint (isClosed_singularSet T) hX p hε
  refine ⟨O, hOo, hpO, hOb, ?_⟩
  have hFc : IsCompact (frontier O) :=
    (Metric.isBounded_ball.subset hOb).isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hF : (cellsMeeting T (frontier O)).Finite := finite_cellsMeeting_of_isCompact T hFc hOX
  have hN : (⋃ f ∈ cellsMeeting T (frontier O), T.neighbors f).Finite := hF.biUnion fun f _ => hfin f
  refine (hF.union hN).subset ?_
  rintro a ⟨haO, b, hab, hbO⟩
  have hadj : T.adj a b := by
    by_contra hc
    have hpos : 0 < T.conductanceReal a b := hab
    rw [conductanceReal_of_not_adj T hc] at hpos
    exact lt_irrefl _ hpos
  rcases cellsMeeting_frontier_of_adj T hOo hadj haO hbO with h | h
  · exact Or.inl h
  · exact Or.inr (mem_iUnion₂.2 ⟨b, h, T.toTilingData.adj_symm hadj⟩)

/-- **Existence of a continuous version on the literal `G_n`** (blueprint Setup 1.4(f)). -/
theorem LiteralHypotheses.exists_isLiteralWalkVersion (hL : LiteralHypotheses T hfin μ) (U : Set (Euc d))
    (hb : Bornology.IsBounded (⋃ v, (T.cell v).carrier)) (hX : IsTotallyDisconnected (singularSet T)) (v₀ : T.V) :
    ∃ (𝓧 : ProcessFamily T.V) (Y : 𝓧.Ω → C(ℝ≥0, Euc d)), IsLiteralWalkVersion T hfin μ v₀ 𝓧 Y := by
  have := hL.nontrivial
  have href := hL.isReferenceGraph U
  let hmin := energyMinimizerOf (toConductanceGraph T hfin) hL.conn
  obtain ⟨𝓧, hw⟩ := exists_isReflectedWalk_of_summable hL.conn hmin href.rate_pos href.summable
  have hbdd : Bornology.IsBounded (range T.pos) := by
    refine hb.subset ?_
    rintro _ ⟨v, rfl⟩
    exact mem_iUnion.2 ⟨v, interior_subset (T.pos_mem_interior v)⟩
  have hcont : ∀ᵐ ω ∂𝓧.P v₀, Continuous (interpolation T.pos (fun t => 𝓧.X t ω)
      ((fun ω => endPosition T.pos (𝓧.trajectory ω)) ω)) :=
    (ae_isWalkTrajectory hw hL.conn (href.adj_finite hfin) v₀).mono fun _ hω =>
      continuous_interpolation_endPosition hω (hasFiniteCrossings_toConductanceGraph hfin hX) hbdd
  obtain ⟨Y, hY⟩ := exists_interpolatesOn_of_ae_continuous (𝓧.P v₀) T.pos 𝓧.X
    (fun ω => endPosition T.pos (𝓧.trajectory ω)) hcont
  exact ⟨𝓧, Y, ⟨hmin, hw⟩, hY.mono fun _ hω => hω.2⟩

variable {G : ℕ → OrthogonalTiling d} {hfin' : ∀ n, GraphLocallyFinite (G n)} {D : Set (Euc d)}
  {A : BrownianPath d → ℝ≥0 → ℝ≥0} {s : (n : ℕ) → Euc d → closedCellsMeeting (G n) U}

/-- The conclusion (1.16)/(1.17) of `UniformWalkConvergence`, for the walks on the paper's literal `G_n`. -/
def LiteralWalkConvergence (G : ℕ → OrthogonalTiling d) (hfin : ∀ n, GraphLocallyFinite (G n)) (μ : Measure (Euc d))
    (U D : Set (Euc d)) (A : BrownianPath d → ℝ≥0 → ℝ≥0) (s : (n : ℕ) → Euc d → closedCellsMeeting (G n) U) : Prop :=
  (∀ z ∈ U, AEMeasurable (targetPath U D A z) (euclideanWienerLaw d)) ∧
  (∀ᶠ n in atTop, ∀ z ∈ U, ∃ (𝓧 : ProcessFamily (G n).V) (Y : 𝓧.Ω → C(ℝ≥0, Euc d)),
      IsLiteralWalkVersion (G n) (hfin n) μ (s n z) 𝓧 Y) ∧
  ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ z ∈ U,
    ∀ (𝓧 : ProcessFamily (G n).V) (Y : 𝓧.Ω → C(ℝ≥0, Euc d)), IsLiteralWalkVersion (G n) (hfin n) μ (s n z) 𝓧 Y →
      AEMeasurable (literalWalkPath (G n) U 𝓧 Y) (𝓧.P (s n z)) ∧
      PathSpace.prokhorovDist (literalWalkLaw (G n) U (s n z) 𝓧 Y) (targetLaw U D A z) ≤ ENNReal.ofReal η

/-- **The transfer lemma**: the conclusion of Theorems 1.8, 1.9 for the reference-graph walk gives the same conclusion for the walks
on the paper's literal `G_n`, as soon as eventually `G_n` is connected with `μ(P_v) > 0` and `∑ μ(P_v) < ∞` (`LiteralHypotheses`).
`hconn` is `IsTilingSequenceFor.connected_refGraph`; `hb`, `hX` are the boundedness and singular-set hypotheses of the existence
clause (for instance `hG.bounded`, and `isTotallyDisconnected_singularSet_of_finite` for finite tilings). -/
theorem UniformWalkConvergence.literal (h : UniformWalkConvergence G hfin' μ U D A s) (hU : IsOpen U)
    (hL : ∀ᶠ n in atTop, LiteralHypotheses (G n) (hfin' n) μ)
    (hconn : ∀ᶠ n in atTop, (refGraph (G n) (hfin' n) U).toSimpleGraph.Connected)
    (hb : ∀ n, Bornology.IsBounded (⋃ v, ((G n).cell v).carrier))
    (hX : ∀ᶠ n in atTop, IsTotallyDisconnected (singularSet (G n))) :
    LiteralWalkConvergence G hfin' μ U D A s := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, ?_, fun η hη => ?_⟩
  · filter_upwards [hL, hX] with n hLn hXn z _
    exact hLn.exists_isLiteralWalkVersion U (hb n) hXn _
  · filter_upwards [h2, h3 η hη, hL, hconn] with n hex hbd hLn hc z hz 𝓧' Y' hv'
    obtain ⟨𝓧, Y, hv⟩ := hex z hz
    obtain ⟨-, hd⟩ := hbd z hz 𝓧 Y hv
    refine ⟨hv'.aemeasurable_literalWalkPath hLn hU, ?_⟩
    rw [literalWalkLaw_eq_walkLaw hU hLn hc hv hv']
    exact hd

end Literal

end ParameterizedWalk
