import ParameterizedWalk.Revised.S35Setting
import ParameterizedWalk.Revised.S35Geometry
import ParameterizedWalk.Path.TilingCrossings
import ParameterizedWalk.Tiling.FacetShear

/-!
# §3 of the revised paper: the numbered entries of §§3.1–3.3, 3.4 (Prop 3.9) and Lemma 3.13 (packet PW2-S35)

Revised paper (L. Bonanno, 7 Dec 2026, `source/parameterized-walk-2026-12-07.pdf`), §3 "Discrete Geometry Preliminaries",
PDF pp. 16–25. One declaration per entry (ruling W31), named `ParameterizedWalk.Paper.<kind>_3_<n>`. Proposition 3.10,
Definition 3.11, Lemma 3.12, Proposition 3.14 and Remark 3.15 are in packet PW2-E.

The standing setup of §3 (PDF p. 16) is `Revised.S35.Setting3 T U D`: `U` a bounded connected domain, `D` an open
neighbourhood of `Ū`, `T` a bounded (locally finite) orthogonal tiling graph covering `D` with zero perimeter at `∞`, and the
mesh assumption (3.1). Encodings shared by the entries: vertices are the elements of `T.V` (positions `T.pos v`), the edge
sets `E[A]`, `Ē[A]` of (1.3) are `Revised.S35.innerEdges`, `Revised.S35.touchingEdges` (unordered pairs), `D(u, F)` of
(1.12) is `Revised.S35.dirichletEnergyOn` (in `ℝ≥0∞`), `Vol_d` is `volume`, `Vol_{d-1}` is `μHE[d-1]` (the `(d-1)`-dimensional
Hausdorff measure normalised to agree with Lebesgue measure on hyperplanes), a function on `B₁A` is a function on the
subtype `T.closedVertexSet A`, extended by `0` (`Revised.S35.extendZero`) where a sum over the edges needs a function on all of
`T.V`; "`u` minimises `F` among all functions equal to `φ` on `B`" is `Revised.S2.IsMinimizerOn` (as in Prop 2.1).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology Set MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

open BouRabeeGwynne

namespace ParameterizedWalk.Paper

open ParameterizedWalk.Revised.S35

variable {d : ℕ}

/-! ## §3.1 Connectedness -/

/-- **Proposition 3.1**. Revised paper, PDF p. 16.
Printed: in the setup of §3, the graph `(V[U], E[U])` is connected.
Lean: literal: `(V[U], E[U])` is the subgraph of the tiling graph induced on `V[U]` (`cellsMeetingGraph`, `E[U] = E[V[U]]`),
in the setup `Setting3`. Proof: `connected_cellsMeetingGraph` (which needs only that `T` covers `U` with zero perimeter at
`∞`, `U` open and connected, `d ≥ 2`). -/
theorem proposition_3_1 {T : OrthogonalTiling d} {U D : Set (Euc d)} (S : Setting3 T U D) :
    (cellsMeetingGraph T U).Connected :=
  connected_cellsMeetingGraph T S.two_le (S.covers.mono S.U_subset_D) S.isOpen_U S.isConnected_U

/-! ## §3.2 Zero perimeter at `∞` -/

/-- The cut-area sum of (3.11): `∑_{v ∈ V_n} ∑_{w ∼_H v, w ∉ V_n} Vol_{d-1}(P_w ∩ P_v)`, in `ℝ≥0∞`. -/
noncomputable def proposition_3_2_cutSum (T : OrthogonalTiling d) (H : (tilingGraph T).Subgraph) (W : Set T.V) :
    ℝ≥0∞ :=
  ∑' v : W, ∑' w : T.V, {w : T.V | H.Adj v w ∧ w ∉ W}.indicator (fun w => T.facetVolume w v) w

/-- **Proposition 3.2**. Revised paper, PDF p. 17.
Printed: let `H = (V_H, E_H)` be a connected subgraph of `G`. Then there exists an increasing sequence of finite connected
subgraphs `G_n = (V_n, E_n)` of `H` which increases to `H` such that
`lim_n ∑_{v ∈ V_n} ∑_{w ∼_H v, w ∉ V_n} Vol_{d-1}(P_w ∩ P_v) = 0` (3.11).
Lean: literal, in the setup of §3 (`Setting3`): subgraphs are Mathlib subgraphs of the tiling graph `tilingGraph T`;
"increases to `H`" is `Monotone G` with `⨆ n, G n = H`; the sum (3.11) is `proposition_3_2_cutSum` (in `ℝ≥0∞`, with
`Vol_{d-1} = μHE[d-1]`, `T.facetVolume w v = μHE[d-1](P_w ∩ P_v)`). The `G_n` constructed are induced subgraphs of `H`.
Proof: `CellGeometry.exists_exhaustion_perimeter_tendsto_zero` (for the vertex set of `H` and its coercion `H.coe`). -/
theorem proposition_3_2 {T : OrthogonalTiling d} {U D : Set (Euc d)} (S : Setting3 T U D)
    (H : (tilingGraph T).Subgraph) (hH : H.Connected) :
    ∃ G : ℕ → (tilingGraph T).Subgraph, Monotone G ∧ (∀ n, G n ≤ H) ∧ (∀ n, (G n).verts.Finite) ∧
      (∀ n, (G n).Connected) ∧ ⨆ n, G n = H ∧
      Tendsto (fun n => proposition_3_2_cutSum T H (G n).verts) atTop (𝓝 0) := by
  classical
  obtain ⟨W, hWmono, hWcov, hWconn, hlim⟩ := CellGeometry.exists_exhaustion_perimeter_tendsto_zero S.two_le
    S.isBounded_cells S.covers.2 H.coe (fun a b h => h.adj_sub) hH.coe
  let s : ℕ → Set T.V := fun n => Subtype.val '' ((W n : Finset H.verts) : Set H.verts)
  have hsH : ∀ n, s n ⊆ H.verts := fun n => by
    rintro _ ⟨a, -, rfl⟩
    exact a.2
  have hsmono : Monotone s := fun m n hmn => Set.image_mono (by exact_mod_cast hWmono hmn)
  refine ⟨fun n => H.induce (s n), fun m n hmn => SimpleGraph.Subgraph.induce_mono_right (hsmono hmn),
    fun n => ?_, fun n => ?_, fun n => ?_, ?_, ?_⟩
  · -- `G n ≤ H`
    calc H.induce (s n) ≤ H.induce H.verts := SimpleGraph.Subgraph.induce_mono_right (hsH n)
      _ = H := SimpleGraph.Subgraph.induce_self_verts
  · exact (W n).finite_toSet.image _
  · -- connectedness, from that of the subgraph of `H.coe` induced on `W n`
    have hc := hWconn n
    obtain ⟨⟨a₀, ha₀⟩⟩ := hc.nonempty
    refine (SimpleGraph.Subgraph.connected_iff' (H := H.induce (s n))).2 ?_
    have hne : Nonempty (H.induce (s n)).verts := ⟨⟨a₀.1, a₀, ha₀, rfl⟩⟩
    refine SimpleGraph.connected_iff_exists_forall_reachable _ |>.2 ⟨⟨a₀.1, a₀, ha₀, rfl⟩, ?_⟩
    rintro ⟨_, b, hb, rfl⟩
    let f : (H.coe.induce ((W n : Finset H.verts) : Set H.verts)) →g (H.induce (s n)).coe :=
      { toFun := fun x => ⟨x.1.1, x.1, x.2, rfl⟩
        map_rel' := fun {x y} hxy => ⟨⟨x.1, x.2, rfl⟩, ⟨y.1, y.2, rfl⟩, hxy⟩ }
    exact (hc.preconnected ⟨a₀, ha₀⟩ ⟨b, hb⟩).map f
  · -- `⨆ n, G n = H`
    refine le_antisymm (iSup_le fun n => ?_) ⟨fun v hv => ?_, fun v w hvw => ?_⟩
    · calc H.induce (s n) ≤ H.induce H.verts := SimpleGraph.Subgraph.induce_mono_right (hsH n)
        _ = H := SimpleGraph.Subgraph.induce_self_verts
    · obtain ⟨m, hm⟩ := hWcov ⟨v, hv⟩
      rw [SimpleGraph.Subgraph.verts_iSup, Set.mem_iUnion]
      exact ⟨m, ⟨v, hv⟩, hm, rfl⟩
    · obtain ⟨m₁, hm₁⟩ := hWcov ⟨v, H.edge_vert hvw⟩
      obtain ⟨m₂, hm₂⟩ := hWcov ⟨w, H.edge_vert hvw.symm⟩
      rw [SimpleGraph.Subgraph.iSup_adj]
      refine ⟨max m₁ m₂, ⟨_, hWmono (le_max_left m₁ m₂) hm₁, rfl⟩, ⟨_, hWmono (le_max_right m₁ m₂) hm₂, rfl⟩, hvw⟩
  · -- the cut sums agree with the library's
    refine hlim.congr fun n => ?_
    simp only [proposition_3_2_cutSum, SimpleGraph.Subgraph.induce_verts]
    symm
    have hinj : Set.InjOn (Subtype.val : H.verts → T.V) ((W n : Finset H.verts) : Set H.verts) :=
      Subtype.val_injective.injOn
    rw [← Finset.tsum_subtype (W n) (fun a => ∑' b : H.verts, {b : H.verts | H.coe.Adj a b ∧ b ∉ W n}.indicator
      (fun b : H.verts => T.facetVolume a b) b)]
    refine ((Equiv.Set.imageOfInjOn _ _ hinj).tsum_eq (fun v : s n => ∑' w : T.V,
      {w : T.V | H.Adj v w ∧ w ∉ s n}.indicator (fun w => T.facetVolume w v) w)).symm.trans ?_
    refine tsum_congr fun a => ?_
    show ∑' w : T.V, {w : T.V | H.Adj a.1.1 w ∧ w ∉ s n}.indicator (fun w => T.facetVolume w a.1.1) w = _
    -- the inner sum: over `T.V`, or over the vertices of `H`
    rw [← tsum_subtype_eq_of_support_subset (s := H.verts) (f := fun w : T.V =>
      {w : T.V | H.Adj a.1.1 w ∧ w ∉ s n}.indicator (fun w => T.facetVolume w a.1.1) w) (fun w hw => by
        by_contra hwH
        exact hw (Set.indicator_of_notMem (fun h => hwH (H.edge_vert h.1.symm)) _))]
    refine tsum_congr fun b => ?_
    have hiff : (b : T.V) ∉ s n ↔ b ∉ W n := by
      constructor
      · exact fun h hb => h ⟨b, hb, rfl⟩
      · rintro h ⟨b', hb', hbb'⟩
        exact h (by rwa [Subtype.ext hbb'] at hb')
    by_cases hb : H.coe.Adj a.1 b ∧ b ∉ W n
    · rw [Set.indicator_of_mem (show (b : T.V) ∈ {w : T.V | H.Adj a.1.1 w ∧ w ∉ s n} from
        ⟨hb.1, hiff.2 hb.2⟩), Set.indicator_of_mem (show b ∈ {b : H.verts | H.coe.Adj a.1 b ∧ b ∉ W n} from hb)]
      exact T.toTilingData.facetVolume_symm _ _
    · rw [Set.indicator_of_notMem (show (b : T.V) ∉ {w : T.V | H.Adj a.1.1 w ∧ w ∉ s n} from
        fun h => hb ⟨h.1, hiff.1 h.2⟩), Set.indicator_of_notMem
        (show b ∉ {b : H.verts | H.coe.Adj a.1 b ∧ b ∉ W n} from hb)]

/-! ## §3.3 Discrete Poincaré inequality: the two geometric lemmas -/

/-- **Lemma 3.3**. Revised paper, PDF p. 19.
Printed: for any edge `e = {v, w} ∈ E` in an orthogonal tiling in `ℝ^d`, any unit vector `n ∈ S^{d-1}` and `A > 0`,
`Vol_d({x + t n : x ∈ P_v ∩ P_w, t ∈ [0, A]}) = A Vol_{d-1}(P_v ∩ P_w) |⟨n, (v - w)/‖v - w‖⟩|` (3.23).
Lean: literal (`d ≥ 2` standing, §1.2; `Vol_{d-1} = μHE[d-1]`). Proof: `CellGeometry.volume_sheared_facet` (for every `n`
and every `A`), with BRG's `unitEdgeDirection v w = (w - v)/‖w - v‖`. -/
theorem lemma_3_3 (hd : 2 ≤ d) (T : OrthogonalTiling d) {v w : T.V} (hvw : T.adj v w) {n : Euc d} (_hn : ‖n‖ = 1)
    {A : ℝ} (hA : 0 < A) :
    volume {y : Euc d | ∃ x ∈ (T.cell v).carrier ∩ (T.cell w).carrier, ∃ t ∈ Icc (0 : ℝ) A, y = x + t • n} =
      ENNReal.ofReal A * μHE[d - 1] ((T.cell v).carrier ∩ (T.cell w).carrier) *
        ENNReal.ofReal |⟪n, ‖T.pos v - T.pos w‖⁻¹ • (T.pos v - T.pos w)⟫| := by
  have hset : {y : Euc d | ∃ x ∈ (T.cell v).carrier ∩ (T.cell w).carrier, ∃ t ∈ Icc (0 : ℝ) A, y = x + t • n} =
      (fun q : Euc d × ℝ => q.1 + q.2 • n) '' (T.facet v w ×ˢ Set.Icc 0 A) := by
    ext y
    constructor
    · rintro ⟨x, hx, t, ht, rfl⟩
      exact ⟨(x, t), ⟨hx, ht⟩, rfl⟩
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      exact ⟨x, hx, t, ht, rfl⟩
  have hdir : |⟪n, ‖T.pos v - T.pos w‖⁻¹ • (T.pos v - T.pos w)⟫| = |⟪n, T.unitEdgeDirection v w⟫| := by
    rw [OrthogonalTiling.unitEdgeDirection, norm_sub_rev (T.pos w) (T.pos v), ← neg_sub (T.pos v) (T.pos w),
      smul_neg, inner_neg_right, abs_neg]
  rw [hset, CellGeometry.volume_sheared_facet (by omega) hvw n A, hdir, ENNReal.ofReal_mul hA.le, mul_right_comm]
  rfl

/-- **Lemma 3.4**. Revised paper, PDF p. 19.
Printed: let `X ⊆ ℝ^d` with `H^{d-1}(X) = 0` and `v ∈ ℝ^d \ {0}`. Then `Vol_d({x + t v : x ∈ X, t ∈ ℝ}) = 0` (3.24).
Lean: literal (`H^{d-1} = μH[d-1]`, the Hausdorff measure; `Vol_d` is Lebesgue outer measure, `X` is arbitrary).
Proof: `Revised.S35.volume_sweep_eq_zero` (the set lies in countably many cylinders over a measurable null hull of the
projection of `X` to `v^⊥`, each null by BRG's `orthogonalCylinder_volume`). -/
theorem lemma_3_4 {X : Set (Euc d)} (hX : μH[((d - 1 : ℕ) : ℝ)] X = 0) {v : Euc d} (hv : v ≠ 0) :
    volume {y : Euc d | ∃ x ∈ X, ∃ t : ℝ, y = x + t • v} = 0 :=
  volume_sweep_eq_zero hX hv

/-- **Notation 3.5**. Revised paper, PDF p. 20.
Printed: for any set `A ⊆ V` and function `g : A → ℝ`, `g` is also considered, by abuse of notation, as a function
`g : P_A → ℝ`, `g(x) = g(v)` for the first `v ∈ A` in a fixed enumeration with `x ∈ P_v`.
Lean: literal: `P_A = ⋃_{v ∈ A} P_v` is `Revised.S35.cellUnion` (1.4); the fixed enumeration of the countable vertex set is
a map `e : T.V → ℕ` (injective, for an enumeration; the definition does not need it); the first such `v` is
`Revised.S35.firstCell` (`Nat.find` over the indices). `notation_3_5_spec` states that it is the first; `notation_3_5_lintegral`
is the value of `‖g‖²_{L²(P_A)}` used by Corollaries 3.7, 3.8 (`∑_{v ∈ A} g(v)² Vol_d(P_v)`, for every enumeration). -/
noncomputable def notation_3_5 (T : OrthogonalTiling d) (e : T.V → ℕ) (A : Set T.V) (g : A → ℝ) :
    cellUnion T A → ℝ :=
  cellFunction e A g

/-- Notation 3.5: `g(x) = g(v)` where `v ∈ A`, `x ∈ P_v`, and `v` is first in the enumeration among such vertices. -/
theorem notation_3_5_spec (T : OrthogonalTiling d) (e : T.V → ℕ) (A : Set T.V) (g : A → ℝ) (x : cellUnion T A) :
    ∃ v : A, notation_3_5 T e A g x = g v ∧ (x : Euc d) ∈ (T.cell v).carrier ∧
      ∀ w ∈ A, (x : Euc d) ∈ (T.cell w).carrier → e v ≤ e w :=
  ⟨firstCell e A x, rfl, firstCell_mem e A x, fun _ hw hx => firstCell_le e A x hw hx⟩

/-- Notation 3.5: `‖g‖²_{L²(P_A)} = ∫_{P_A} g(x)² dx = ∑_{v ∈ A} g(v)² Vol_d(P_v)` (Lebesgue measure on `P_A`), for every
enumeration (the cells have disjoint interiors and null boundaries). -/
theorem notation_3_5_lintegral (T : OrthogonalTiling d) (e : T.V → ℕ) (A : Set T.V) (g : A → ℝ) :
    ∫⁻ x : cellUnion T A, ENNReal.ofReal (notation_3_5 T e A g x ^ 2) ∂(volume.comap Subtype.val) =
      ∑' v : A, ENNReal.ofReal (g v ^ 2) * volume (T.cell v).carrier :=
  lintegral_cellFunction e A g

/-- **Proposition 3.6**. Revised paper, PDF p. 20.
Printed: fix `A ⊆ V[U]` whose induced subgraph is connected and `g : B₁A → ℝ` with `g = 0` on `∂A`. Writing
`V_x = {v ∈ A : P_v ∩ L_x ≠ ∅}`, `L_x = π_j^{-1}(x)`, for each `j ∈ {1, …, d}`,
`∫_{π_j(P_A)} sup(|g(v)| : v ∈ V_x)² dx ≤ diam(Q_A) D(g, Ē[A])` (3.27), where `π_j : ℝ^d → ℝ^{d-1}` removes the `j`-th
coordinate.
Lean: literal, in the setup `Setting3`, with `d = n + 1` (`d ≥ 2`): `π_j` is BRG's `coordinateProjection j`, `dx` is
Lebesgue measure on `ℝ^{d-1}`, the supremum is in `ℝ≥0∞` (`0` for `V_x = ∅`), `diam` is the diameter of the bounded set
`Q_A`, `D(g, Ē[A])` is `dirichletEnergyOn` (in `ℝ≥0∞`). Proof: `CellGeometry.lintegral_columnSup_le` (the same integral
over the hyperplane `e_j^⊥` with `μHE[d-1]`, for any set of essentially covered cells), transported by
`Revised.S35.map_coordinateEmbedding_le` and `mem_hyperplaneProjection_image_iff`. -/
theorem proposition_3_6 {n : ℕ} {T : OrthogonalTiling (n + 1)} {U D : Set (Euc (n + 1))} (S : Setting3 T U D)
    {A : Set T.V} (hA : A ⊆ cellsMeeting T U) (_hconn : (CellGeometry.inducedGraph T A).Connected)
    (g : T.closedVertexSet A → ℝ) (hg : ∀ v (hv : v ∈ T.vertexBoundary A), g ⟨v, Or.inr hv⟩ = 0)
    (j : Fin (n + 1)) :
    ∫⁻ x in coordinateProjection j '' cellUnion T A,
        (⨆ v : {v : A // ((T.cell v).carrier ∩ coordinateProjection j ⁻¹' {x}).Nonempty},
          ENNReal.ofReal |g ⟨v.1, Or.inl v.1.2⟩|) ^ 2 ≤
      ENNReal.ofReal (Metric.diam (starRegion T A)) * dirichletEnergyOn T (extendZero _ g) (touchingEdges T A) := by
  set G : T.V → ℝ := extendZero (T.closedVertexSet A) g with hG
  have hcov : ∀ v ∈ A, CellGeometry.EssentiallyCovered (withDomain T D S.covers.1) v := fun v hv =>
    S.essentiallyCovered (subset_closedCellsMeeting T U (hA hv))
  have hzero : ∀ u ∈ T.vertexBoundary A, G u = 0 := fun u hu => by
    rw [hG, extendZero_of_mem _ (Or.inr hu), hg u hu]
  have hlib : ∫⁻ y, CellGeometry.columnSup T A G j y ∂μHE[n] ≤
      Metric.ediam (starRegion T A) * CellGeometry.edgeEnergy T A G :=
    CellGeometry.lintegral_columnSup_le (T := withDomain T D S.covers.1) S.two_le S.isBounded_cells S.covers.2 hcov
      hzero j
  -- the integrand is `columnSup` at the embedded point
  have hint : ∀ x : Euc n, (⨆ v : {v : A // ((T.cell v).carrier ∩ coordinateProjection j ⁻¹' {x}).Nonempty},
      ENNReal.ofReal |g ⟨v.1, Or.inl v.1.2⟩|) ^ 2 = CellGeometry.columnSup T A G j (coordinateEmbedding j x) := by
    intro x
    rw [CellGeometry.columnSup]
    rcases isEmpty_or_nonempty {v : A // ((T.cell v).carrier ∩ coordinateProjection j ⁻¹' {x}).Nonempty} with hE | hE
    · rw [iSup_of_empty, ENNReal.bot_eq_zero, zero_pow two_ne_zero]
      symm
      refine ENNReal.iSup_eq_zero.2 fun v => Set.indicator_of_notMem (fun hv => hE.false ⟨v, ?_⟩) _
      rw [(T.cell v).projectedBase_eq_image] at hv
      exact (mem_hyperplaneProjection_image_iff j _ x).1 hv
    · rw [ENNReal.iSup_pow]
      refine le_antisymm (iSup_le fun v => ?_) (iSup_le fun v => ?_)
      · have hv : coordinateEmbedding j x ∈ (T.cell (v.1 : T.V)).projectedBase (coordinateAxis j)
            (coordinateAxis_ne_zero j) := by
          rw [(T.cell _).projectedBase_eq_image]
          exact (mem_hyperplaneProjection_image_iff j _ x).2 v.2
        refine le_trans (le_of_eq ?_) (le_iSup _ v.1)
        rw [Set.indicator_of_mem hv, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, hG, extendZero_of_mem _ (Or.inl v.1.2)]
      · by_cases hv : coordinateEmbedding j x ∈ (T.cell (v : T.V)).projectedBase (coordinateAxis j)
            (coordinateAxis_ne_zero j)
        · have hv' := hv
          rw [(T.cell _).projectedBase_eq_image] at hv'
          refine le_trans (le_of_eq ?_) (le_iSup _ ⟨v, (mem_hyperplaneProjection_image_iff j _ x).1 hv'⟩)
          rw [Set.indicator_of_mem hv, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, hG, extendZero_of_mem _ (Or.inl v.2)]
        · rw [Set.indicator_of_notMem hv]
          exact zero_le
  calc ∫⁻ x in coordinateProjection j '' cellUnion T A,
        (⨆ v : {v : A // ((T.cell v).carrier ∩ coordinateProjection j ⁻¹' {x}).Nonempty},
          ENNReal.ofReal |g ⟨v.1, Or.inl v.1.2⟩|) ^ 2
      ≤ ∫⁻ x, (⨆ v : {v : A // ((T.cell v).carrier ∩ coordinateProjection j ⁻¹' {x}).Nonempty},
          ENNReal.ofReal |g ⟨v.1, Or.inl v.1.2⟩|) ^ 2 := setLIntegral_le_lintegral _ _
    _ = ∫⁻ x, CellGeometry.columnSup T A G j (coordinateEmbedding j x) := lintegral_congr hint
    _ = ∫⁻ y, CellGeometry.columnSup T A G j y ∂((volume : Measure (Euc n)).map (coordinateEmbedding j)) :=
        (lintegral_map (CellGeometry.measurable_columnSup A G j)
          (continuous_coordinateEmbedding j).measurable).symm
    _ ≤ ∫⁻ y, CellGeometry.columnSup T A G j y ∂μHE[n] := lintegral_mono' (map_coordinateEmbedding_le j) le_rfl
    _ ≤ Metric.ediam (starRegion T A) * CellGeometry.edgeEnergy T A G := hlib
    _ = _ := by rw [ofReal_diam_starRegion S.isBounded_cells, dirichletEnergyOn_touchingEdges]

/-- **Corollary 3.7** (Discrete Poincaré Inequality). Revised paper, PDF p. 21.
Printed: let `A` be a collection of vertices in `V[U]` whose induced subgraph is connected and `g : B₁A → ℝ` with `g ≡ 0` on
`∂A = B₁A \ A`. Then `‖g‖²_{L²(P_A)} ≤ diam(Q_A)² D(g, A)` (3.36).
Lean: literal, in the setup `Setting3`: `‖g‖²_{L²(P_A)} = ∫_{P_A} g(x)² dx` for `g|_A` read on `P_A` by Notation 3.5
(`notation_3_5`, for any fixed enumeration `e`), Lebesgue measure on the subtype `P_A`; `D(g, A) = D(g, Ē[A])` (1.13) is
`dirichletEnergyOn`; both sides in `ℝ≥0∞`. Proof: `notation_3_5_lintegral` and `CellGeometry.tsum_sq_mul_volume_le` (for any
set of essentially covered cells; no connectedness needed). -/
theorem corollary_3_7 {T : OrthogonalTiling d} {U D : Set (Euc d)} (S : Setting3 T U D) {A : Set T.V}
    (hA : A ⊆ cellsMeeting T U) (_hconn : (CellGeometry.inducedGraph T A).Connected) (g : T.closedVertexSet A → ℝ)
    (hg : ∀ v (hv : v ∈ T.vertexBoundary A), g ⟨v, Or.inr hv⟩ = 0) (e : T.V → ℕ) (_he : Function.Injective e) :
    ∫⁻ x : cellUnion T A, ENNReal.ofReal (notation_3_5 T e A (fun v => g ⟨v, Or.inl v.2⟩) x ^ 2)
        ∂(volume.comap Subtype.val) ≤
      ENNReal.ofReal (Metric.diam (starRegion T A)) ^ 2 * dirichletEnergyOn T (extendZero _ g) (touchingEdges T A) := by
  set G : T.V → ℝ := extendZero (T.closedVertexSet A) g with hG
  have hcov : ∀ v ∈ A, CellGeometry.EssentiallyCovered (withDomain T D S.covers.1) v := fun v hv =>
    S.essentiallyCovered (subset_closedCellsMeeting T U (hA hv))
  have hzero : ∀ u ∈ T.vertexBoundary A, G u = 0 := fun u hu => by
    rw [hG, extendZero_of_mem _ (Or.inr hu), hg u hu]
  have hlib : ∑' v, A.indicator (fun v => ENNReal.ofReal (G v ^ 2) * volume (T.cell v).carrier) v ≤
      Metric.ediam (starRegion T A) ^ 2 * CellGeometry.edgeEnergy T A G :=
    CellGeometry.tsum_sq_mul_volume_le (T := withDomain T D S.covers.1) S.two_le S.isBounded_cells S.covers.2 hcov
      hzero
  rw [notation_3_5_lintegral, ofReal_diam_starRegion S.isBounded_cells, dirichletEnergyOn_touchingEdges]
  calc ∑' v : A, ENNReal.ofReal (g ⟨v, Or.inl v.2⟩ ^ 2) * volume (T.cell v).carrier
      = ∑' v, A.indicator (fun v => ENNReal.ofReal (G v ^ 2) * volume (T.cell v).carrier) v := by
        rw [← tsum_subtype A (fun v => ENNReal.ofReal (G v ^ 2) * volume (T.cell v).carrier)]
        refine tsum_congr fun v => ?_
        rw [hG, extendZero_of_mem _ (Or.inl v.2)]
    _ ≤ _ := hlib

/-- `D_A = sup{diam(Q_L) : L a connected component of A}` (3.37), the components of the subgraph induced by `A`
(`sup ∅ = 0`). -/
noncomputable def corollary_3_8_DA (T : OrthogonalTiling d) (A : Set T.V) : ℝ :=
  ⨆ C : (CellGeometry.inducedGraph T A).ConnectedComponent, Metric.diam (starRegion T (CellGeometry.componentSet C))

/-- **Corollary 3.8**. Revised paper, PDF p. 21.
Printed: let `A ⊆ V[U]` be an arbitrary collection of vertices and `g : V̄[U] → ℝ` zero on `V̄[U] \ A`. With
`D_A = sup{diam(Q_L) : L a connected component of A}` (3.37), `‖g‖²_{L²(P_A)} ≤ D_A² D(g, Ē[A])` (3.38).
Lean: literal, in the setup `Setting3`: `D_A` is `corollary_3_8_DA` (components of the subgraph induced by `A`, real
supremum); `‖g‖²_{L²(P_A)}` as in Corollary 3.7 (Notation 3.5 for `g|_A`, any enumeration `e`); `D(g, Ē[A])` is
`dirichletEnergyOn` of `g` extended by `0` off `V̄[U]`. Proof: `notation_3_5_lintegral`,
`CellGeometry.tsum_sq_mul_volume_le_componentDiam`. -/
theorem corollary_3_8 {T : OrthogonalTiling d} {U D : Set (Euc d)} (S : Setting3 T U D) {A : Set T.V}
    (hA : A ⊆ cellsMeeting T U) (g : closedCellsMeeting T U → ℝ) (hg : ∀ v : closedCellsMeeting T U, (v : T.V) ∉ A → g v = 0)
    (e : T.V → ℕ) (_he : Function.Injective e) :
    ∫⁻ x : cellUnion T A, ENNReal.ofReal
        (notation_3_5 T e A (fun v => g ⟨v, subset_closedCellsMeeting T U (hA v.2)⟩) x ^ 2) ∂(volume.comap Subtype.val) ≤
      ENNReal.ofReal (corollary_3_8_DA T A) ^ 2 * dirichletEnergyOn T (extendZero _ g) (touchingEdges T A) := by
  set G : T.V → ℝ := extendZero (closedCellsMeeting T U) g with hG
  have hcov : ∀ v ∈ A, CellGeometry.EssentiallyCovered (withDomain T D S.covers.1) v := fun v hv =>
    S.essentiallyCovered (subset_closedCellsMeeting T U (hA hv))
  have hzero : ∀ u ∈ T.vertexBoundary A, G u = 0 := fun u hu => by
    have huc : u ∈ closedCellsMeeting T U := closedVertexSet_mono hA (Or.inr hu)
    rw [hG, extendZero_of_mem _ huc, hg ⟨u, huc⟩ hu.1]
  have hlib : ∑' v, A.indicator (fun v => ENNReal.ofReal (G v ^ 2) * volume (T.cell v).carrier) v ≤
      CellGeometry.componentDiam T A ^ 2 * CellGeometry.edgeEnergy T A G :=
    CellGeometry.tsum_sq_mul_volume_le_componentDiam (T := withDomain T D S.covers.1) S.two_le S.isBounded_cells
      S.covers.2 hcov hzero
  have hbdd : BddAbove (Set.range fun C : (CellGeometry.inducedGraph T A).ConnectedComponent =>
      Metric.diam (starRegion T (CellGeometry.componentSet C))) :=
    ⟨Metric.diam (⋃ v, (T.cell v).carrier), by
      rintro _ ⟨C, rfl⟩
      exact Metric.diam_mono (starRegion_subset_iUnion _) S.isBounded_cells⟩
  have hDA : CellGeometry.componentDiam T A ≤ ENNReal.ofReal (corollary_3_8_DA T A) := by
    refine iSup_le fun C => ?_
    rw [← ofReal_diam_starRegion S.isBounded_cells]
    exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd C)
  rw [notation_3_5_lintegral, dirichletEnergyOn_touchingEdges]
  calc ∑' v : A, ENNReal.ofReal (g ⟨v, subset_closedCellsMeeting T U (hA v.2)⟩ ^ 2) * volume (T.cell v).carrier
      = ∑' v, A.indicator (fun v => ENNReal.ofReal (G v ^ 2) * volume (T.cell v).carrier) v := by
        rw [← tsum_subtype A (fun v => ENNReal.ofReal (G v ^ 2) * volume (T.cell v).carrier)]
        refine tsum_congr fun v => ?_
        rw [hG, extendZero_of_mem _ (subset_closedCellsMeeting T U (hA v.2))]
    _ ≤ CellGeometry.componentDiam T A ^ 2 * CellGeometry.edgeEnergy T A G := hlib
    _ ≤ _ := by gcongr

/-! ## §3.4 Linear functions minimize energy -/

/-- **Proposition 3.9** (Linear Functions Minimize Energy). Revised paper, PDF p. 22.
Printed: let `A ⊆ V[U]` be a set of vertices whose induced subgraph is connected and let `x_i : B₁A → ℝ` be the projection
to the `i`-th coordinate. Then the function which minimizes `E_A(f) = ∑_{e ∈ Ē[A]} a(e) |∇f(e)|²` among all
`f : B₁A → ℝ` with `f = x_i` on `∂A` is exactly `x_i`.
Lean: literal, in the setup `Setting3`: `E_A(f) = D(f, Ē[A])` (`dirichletEnergyOn`, `f` extended by `0` off `B₁A`, which
`E_A` does not read); "the minimizer is exactly `x_i`": `x_i` minimizes (`IsMinimizerOn`, so also `E_A(x_i) < ∞`), and every
minimizer (`IsMinimizerAmong`, no finiteness assumed) equals `x_i`. Proof: `CellGeometry.affine_edgeEnergy_le` (for every affine function, with uniqueness), for the
tiling `withDomain T D _` (cells of `A` essentially covered: `Setting3.essentiallyCovered`). -/
theorem proposition_3_9 {T : OrthogonalTiling d} {U D : Set (Euc d)} (S : Setting3 T U D) {A : Set T.V}
    (hA : A ⊆ cellsMeeting T U) (hconn : (CellGeometry.inducedGraph T A).Connected) (i : Fin d) :
    Revised.S2.IsMinimizerOn (fun f => dirichletEnergyOn T (extendZero (T.closedVertexSet A) f) (touchingEdges T A))
        {v | (v : T.V) ∈ T.vertexBoundary A} (fun v : T.closedVertexSet A => T.pos v i)
        (fun v : T.closedVertexSet A => T.pos v i) ∧
      ∀ u : T.closedVertexSet A → ℝ,
        IsMinimizerAmong (fun f => dirichletEnergyOn T (extendZero (T.closedVertexSet A) f) (touchingEdges T A))
          {v | (v : T.V) ∈ T.vertexBoundary A} (fun v : T.closedVertexSet A => T.pos v i) u →
          u = fun v : T.closedVertexSet A => T.pos v i := by
  have hcov : ∀ v ∈ A, CellGeometry.EssentiallyCovered (withDomain T D S.covers.1) v := fun v hv =>
    S.essentiallyCovered (subset_closedCellsMeeting T U (hA hv))
  set ℓ : T.V → ℝ := CellGeometry.affineOnVertices T (EuclideanSpace.single i 1) 0 with hℓdef
  have hℓ : ∀ v : T.V, ℓ v = T.pos v i := fun v => by
    simp [hℓdef, CellGeometry.affineOnVertices, EuclideanSpace.inner_single_left]
  have key : CellGeometry.edgeEnergy T A ℓ ≠ ⊤ ∧ ∀ f : T.V → ℝ, (∀ u ∈ T.vertexBoundary A, f u = ℓ u) →
      CellGeometry.edgeEnergy T A ℓ ≤ CellGeometry.edgeEnergy T A f ∧
        (CellGeometry.edgeEnergy T A f = CellGeometry.edgeEnergy T A ℓ → ∀ v ∈ T.closedVertexSet A, f v = ℓ v) :=
    CellGeometry.affine_edgeEnergy_le (T := withDomain T D S.covers.1) S.two_le S.isBounded_cells S.covers.2 hconn
      (fun v _ => S.locallyFinite v) hcov _ 0
  obtain ⟨hfin, hmin⟩ := key
  set E : (T.closedVertexSet A → ℝ) → ℝ≥0∞ :=
    fun f => dirichletEnergyOn T (extendZero (T.closedVertexSet A) f) (touchingEdges T A) with hE
  have hEeq : ∀ f, E f = CellGeometry.edgeEnergy T A (extendZero (T.closedVertexSet A) f) := fun f =>
    dirichletEnergyOn_touchingEdges A _
  set xi : T.closedVertexSet A → ℝ := fun v => T.pos v i with hxi
  -- `x_i` extended agrees with the affine function on `B₁A`
  have hext : EqOn (extendZero (T.closedVertexSet A) xi) ℓ (T.closedVertexSet A) :=
    fun v hv => by rw [extendZero_of_mem _ hv, hℓ]
  have hExi : E xi = CellGeometry.edgeEnergy T A ℓ := by
    rw [hE]
    dsimp only
    rw [dirichletEnergyOn_touchingEdges_congr hext, dirichletEnergyOn_touchingEdges]
  have hbdry : ∀ f : T.closedVertexSet A → ℝ, EqOn f xi {v | (v : T.V) ∈ T.vertexBoundary A} →
      ∀ u ∈ T.vertexBoundary A, extendZero (T.closedVertexSet A) f u = ℓ u := by
    intro f hf u hu
    rw [extendZero_of_mem _ (Or.inr hu), hf (show (⟨u, Or.inr hu⟩ : T.closedVertexSet A) ∈
      ({v | (v : T.V) ∈ T.vertexBoundary A} : Set (T.closedVertexSet A)) from hu), hℓ]
  have hle : ∀ f : T.closedVertexSet A → ℝ, EqOn f xi {v | (v : T.V) ∈ T.vertexBoundary A} → E xi ≤ E f := by
    intro f hf
    rw [hExi, hEeq]
    exact (hmin _ (hbdry f hf)).1
  refine ⟨⟨fun _ _ => rfl, hExi ▸ lt_top_iff_ne_top.2 hfin, hle⟩, fun u hu => ?_⟩
  have heq : CellGeometry.edgeEnergy T A (extendZero (T.closedVertexSet A) u) = CellGeometry.edgeEnergy T A ℓ := by
    rw [← hExi, ← hEeq]
    exact le_antisymm (hu.2 xi fun _ _ => rfl) (hle u hu.1)
  have h := (hmin _ (hbdry u hu.1)).2 heq
  funext v
  rw [← extendZero_coe u v, h v v.2, hℓ]

/-! ## §3.5 Lemma 3.13 -/

/-- **Lemma 3.13**. Revised paper, PDF p. 25.
Printed: let `X ⊆ ℝ^d` be a closed and totally disconnected set. Then for any `x ∈ ℝ^d` and `ε > 0` we can find an open set
`U` such that `x ∈ U ⊆ B_ε(x)` and `∂U ∩ X = ∅`.
Lean: literal (`∂U = frontier U`). Proof: `exists_isOpen_frontier_disjoint` (in every proper metric space; the paper cites
[Eng78, Thm 1.4.5, Prop 1.12]; the Lean proof is self-contained). -/
theorem lemma_3_13 {X : Set (Euc d)} (hXc : IsClosed X) (hXt : IsTotallyDisconnected X) (x : Euc d) {ε : ℝ}
    (hε : 0 < ε) : ∃ U : Set (Euc d), IsOpen U ∧ x ∈ U ∧ U ⊆ Metric.ball x ε ∧ frontier U ∩ X = ∅ := by
  obtain ⟨O, hO, hxO, hOε, hdisj⟩ := exists_isOpen_frontier_disjoint hXc hXt x hε
  exact ⟨O, hO, hxO, hOε, Set.disjoint_iff_inter_eq_empty.1 hdisj⟩

end ParameterizedWalk.Paper
