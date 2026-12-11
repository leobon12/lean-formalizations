import ParameterizedWalk.Revised.S2Setting
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Subgraphs and the energy (2.9): Prop 2.5 of the revised paper in the printed form (packet PW2-S2)

Prop 2.5 (PDF p. 8) uses connected subgraphs `(V_n, E_n)` of `G` increasing to `G`, and the energy (2.9)
`∑_{e ∈ E_n} a(e) |∇f(e)|² + ∑_{v ∈ W_n} b(v) f(v)²` of functions `f : V_n → ℝ`. Here the subgraphs are Mathlib subgraphs
`H n : G.toSimpleGraph.Subgraph` (`verts = V_n`, edge set `E_n`), and the library's `IsKilledMinimizer.tendsto_of_subgraphs`
is reached through the conductance graph `subgraphCG G H` on `V_n` (conductance `a` on `E_n`, `0` elsewhere).

* `subgraphCG`, `toSimpleGraph_subgraphCG`: `(V_n, E_n)` with the conductances of `G`;
* `subgraphEdgeEquiv`: the edges of `subgraphCG G H` are the edges `E_n ⊆ Sym2 V` of the subgraph;
* `subgraphEnergy`, `subgraphEnergy_eq`: the energy (2.9), summed over `E_n` with the conductance of `G`, and its binding to
  `killedEnergy`;
* `isMinimizerOn_subgraphEnergy_iff`, `existsUnique_subgraphEnergy`: the minimisers of (2.9) exist, are unique, and are the
  library's;
* `tendsto_of_subgraphs_printed`: Prop 2.5 with the printed hypotheses.
-/

open Filter Topology Set
open scoped ENNReal NNReal

namespace ParameterizedWalk.Revised.S2

open ReflectedWalk ParameterizedWalk

variable {V : Type*} (G : ConductanceGraph V)

open Classical in
/-- The subgraph `H = (V_n, E_n)` of `G` with the conductances of `G` on `E_n`, as a conductance graph on `V_n`. -/
noncomputable def subgraphCG (H : G.toSimpleGraph.Subgraph) : ConductanceGraph H.verts where
  c x y := if H.Adj x y then G.c x y else 0
  c_symm x y := by
    by_cases h : H.Adj x y
    · rw [ite_eq_left h, ite_eq_left h.symm, G.c_symm]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm)]
  c_nonneg x y := by
    split_ifs
    · exact G.c_nonneg _ _
    · exact le_rfl
  c_self x := ite_eq_right fun h => (H.adj_sub h).ne rfl
  summable_c x := by
    refine Summable.of_nonneg_of_le (fun y => ?_) (fun y => ?_)
      ((G.summable_c x).comp_injective Subtype.val_injective)
    · split_ifs
      · exact G.c_nonneg _ _
      · exact le_rfl
    · split_ifs
      · exact le_rfl
      · exact G.c_nonneg _ _

variable {G}

lemma subgraphCG_c_of_adj {H : G.toSimpleGraph.Subgraph} {x y : H.verts} (h : H.Adj x y) :
    (subgraphCG G H).c x y = G.c x y := by
  classical
  exact ite_eq_left h

lemma subgraphCG_c_of_not_adj {H : G.toSimpleGraph.Subgraph} {x y : H.verts} (h : ¬ H.Adj x y) :
    (subgraphCG G H).c x y = 0 := by
  classical
  exact ite_eq_right h

/-- The edges of `subgraphCG G H` are the edges `E_n` of the subgraph. -/
theorem toSimpleGraph_subgraphCG (H : G.toSimpleGraph.Subgraph) : (subgraphCG G H).toSimpleGraph = H.coe := by
  ext x y
  rw [ConductanceGraph.toSimpleGraph_adj, SimpleGraph.Subgraph.coe_adj]
  by_cases h : H.Adj x y
  · rw [subgraphCG_c_of_adj h]
    exact ⟨fun _ => h, fun _ => H.adj_sub h⟩
  · rw [subgraphCG_c_of_not_adj h]
    exact ⟨fun h' => absurd h' (lt_irrefl 0), fun h' => absurd h' h⟩

/-- The edges `E_n` of the subgraph, as edges of `G` (in `Sym2 V`), are the images of the edges of `subgraphCG G H`. -/
noncomputable def subgraphEdgeEquiv (H : G.toSimpleGraph.Subgraph) :
    (subgraphCG G H).toSimpleGraph.edgeSet ≃ H.edgeSet :=
  Equiv.ofBijective (fun e => ⟨Sym2.map Subtype.val e.1, by
      obtain ⟨e, he⟩ := e
      induction e using Sym2.ind with
      | _ x y =>
        rw [toSimpleGraph_subgraphCG] at he
        exact (SimpleGraph.Subgraph.mem_edgeSet).2 he⟩)
    ⟨fun e₁ e₂ h => Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h)), by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : H.Adj x y := (SimpleGraph.Subgraph.mem_edgeSet).1 he
        refine ⟨⟨s(⟨x, H.edge_vert hxy⟩, ⟨y, H.edge_vert hxy.symm⟩), ?_⟩, rfl⟩
        rw [toSimpleGraph_subgraphCG]
        exact hxy⟩

/-- **The energy (2.9)** on a subgraph `H = (V_n, E_n)` with killing on `W ⊆ V_n`:
`∑_{e ∈ E_n} a(e) |∇f(e)|² + ∑_{v ∈ W} b(v) f(v)²`, for `f : V_n → ℝ`. The sum runs over the edge set `E_n = H.edgeSet` of the
subgraph (edges of `G`), with the conductance `a` of `G` (`edgeSq G`); `f` is read on `V_n` (through `zeroExtend`, whose value
off `V_n` is never used: edges of `H` and the points of `W` lie in `V_n`). -/
noncomputable def subgraphEnergy (H : G.toSimpleGraph.Subgraph) (b : V → ℝ≥0) (W : Set V) (f : H.verts → ℝ) : ℝ≥0∞ :=
  ∑' e : H.edgeSet, ENNReal.ofReal (edgeSq G (zeroExtend f) e) +
    ∑' v : W, ENNReal.ofReal ((b v : ℝ) * zeroExtend f v ^ 2)

/-- The energy (2.9) is the library's `killedEnergy` of `subgraphCG` with killing `b 𝟏_W` and empty boundary. -/
theorem subgraphEnergy_eq (H : G.toSimpleGraph.Subgraph) (b : V → ℝ≥0) {W : Set V} (hW : W ⊆ H.verts)
    (f : H.verts → ℝ) :
    subgraphEnergy H b W f = killedEnergy (subgraphCG G H) (fun v : H.verts => W.indicator b v) ∅ f := by
  classical
  rw [subgraphEnergy, killedEnergy, ← edgeEnergy_eq_dirichletEnergy, killingEnergy, compl_empty, edgeEnergy]
  congr 1
  · rw [← (subgraphEdgeEquiv H).tsum_eq]
    refine tsum_congr fun e => ?_
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : H.Adj x y := by
        rw [toSimpleGraph_subgraphCG] at he
        exact he
      show ENNReal.ofReal (edgeSq G (zeroExtend f) s((x : V), (y : V))) =
        ENNReal.ofReal (edgeSq (subgraphCG G H) f s(x, y))
      rw [edgeSq_mk, edgeSq_mk, zeroExtend_coe, zeroExtend_coe, subgraphCG_c_of_adj hxy]
  · simp only [indicator_univ]
    rw [tsum_subtype W (fun v => ENNReal.ofReal ((b v : ℝ) * zeroExtend f v ^ 2))]
    have hsupp : Function.support (W.indicator fun v => ENNReal.ofReal ((b v : ℝ) * zeroExtend f v ^ 2)) ⊆
        Set.range (Subtype.val : H.verts → V) := by
      intro v hv
      by_contra hr
      exact hv (indicator_of_notMem (fun h => hr ⟨⟨v, hW h⟩, rfl⟩) _)
    rw [← Function.Injective.tsum_eq Subtype.val_injective hsupp]
    refine tsum_congr fun v => ?_
    by_cases hv : (v : V) ∈ W
    · rw [indicator_of_mem hv, indicator_of_mem hv, zeroExtend_coe]
    · rw [indicator_of_notMem hv, indicator_of_notMem hv]
      simp

/-- Minimising (2.9) is the library's `IsKilledMinimizer` on `subgraphCG` (boundary `A`, killing `b 𝟏_W`), when the
boundary term `∑_{A ∩ W} b φ²` is finite. -/
theorem isMinimizerOn_subgraphEnergy_iff {H : G.toSimpleGraph.Subgraph} {b : V → ℝ≥0} {W : Set V} (hW : W ⊆ H.verts)
    {A : Set V} {φ : V → ℝ} {U : H.verts → ℝ}
    (hbd : ∑' v : H.verts, (Subtype.val ⁻¹' A).indicator
        (fun v : H.verts => ENNReal.ofReal (((W.indicator b v : ℝ≥0) : ℝ) * φ v ^ 2)) v < ⊤) :
    IsMinimizerOn (subgraphEnergy H b W) (Subtype.val ⁻¹' A) (fun v => φ v) U ↔
      IsKilledMinimizer (subgraphCG G H) (fun v : H.verts => W.indicator b v) (Subtype.val ⁻¹' A)
        (fun v : H.verts => φ v) U := by
  rw [isKilledMinimizer_iff_empty_boundary (G := subgraphCG G H) (u := U) hbd]
  have hF : subgraphEnergy H b W = killedEnergy (subgraphCG G H) (fun v : H.verts => W.indicator b v) ∅ :=
    funext (subgraphEnergy_eq H b hW)
  rw [hF]
  exact ⟨fun h => ⟨h.eqOn, h.lt_top, h.le⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- The boundary term of (2.9) is finite when `∑_{B} b φ² < ∞` and `A ⊆ B`. -/
lemma subgraph_boundary_lt_top {H : G.toSimpleGraph.Subgraph} {b : V → ℝ≥0} {W : Set V} {A B : Set V} (hAB : A ⊆ B)
    {φ : V → ℝ} (hφ : ∑' v, B.indicator (fun v => ENNReal.ofReal ((b v : ℝ) * φ v ^ 2)) v < ⊤) :
    ∑' v : H.verts, (Subtype.val ⁻¹' A).indicator
      (fun v : H.verts => ENNReal.ofReal (((W.indicator b v : ℝ≥0) : ℝ) * φ v ^ 2)) v < ⊤ := by
  refine lt_of_le_of_lt ?_ hφ
  have hle : ∀ v : H.verts, (Subtype.val ⁻¹' A).indicator
      (fun v : H.verts => ENNReal.ofReal (((W.indicator b v : ℝ≥0) : ℝ) * φ v ^ 2)) v ≤
      B.indicator (fun v => ENNReal.ofReal ((b v : ℝ) * φ v ^ 2)) v := by
    intro v
    by_cases hv : (v : V) ∈ A
    · rw [indicator_of_mem (show v ∈ Subtype.val ⁻¹' A from hv), indicator_of_mem (hAB hv)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      exact NNReal.coe_le_coe.2 (indicator_le_self _ b v)
    · rw [indicator_of_notMem (show v ∉ Subtype.val ⁻¹' A from hv)]
      exact zero_le
  exact (ENNReal.tsum_le_tsum hle).trans (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _)

/-- The minimisers `u_n` of Prop 2.5 exist and are unique: for a connected subgraph `H`, a non-empty `A ⊆ V(H) ∩ B` and
`W ⊆ V(H)`, (2.9) has exactly one minimiser with `u = φ` on `A`, if `u` is the minimiser on `G` and `∑_B b φ² < ∞`. -/
theorem existsUnique_subgraphEnergy {b : V → ℝ≥0} {B : Set V} {φ u : V → ℝ}
    (hu : IsKilledMinimizer G b B φ u) (hφ : ∑' v, B.indicator (fun v => ENNReal.ofReal ((b v : ℝ) * φ v ^ 2)) v < ⊤)
    {H : G.toSimpleGraph.Subgraph} (hH : H.Connected) {A : Set V} (hAne : A.Nonempty) (hAH : A ⊆ H.verts ∩ B)
    {W : Set V} (hWH : W ⊆ H.verts) :
    ∃! U : H.verts → ℝ, IsMinimizerOn (subgraphEnergy H b W) (Subtype.val ⁻¹' A) (fun v => φ v) U := by
  have hAB : A ⊆ B := hAH.trans inter_subset_right
  have h := hu.existsUnique_subgraph (W := univ) (subset_univ _) hφ (H := subgraphCG G H)
    (by rw [toSimpleGraph_subgraphCG]; exact hH.coe) (fun x y => ?_) (hAH.trans inter_subset_left) hAB hAne hWH
    (subset_univ _)
  · obtain ⟨U, hU, huniq⟩ := h
    have hbd := subgraph_boundary_lt_top (H := H) (W := W) hAB hφ
    exact ⟨U, (isMinimizerOn_subgraphEnergy_iff hWH hbd).2 hU,
      fun U' hU' => huniq U' ((isMinimizerOn_subgraphEnergy_iff hWH hbd).1 hU')⟩
  · by_cases hxy : H.Adj x y
    · exact Or.inr (subgraphCG_c_of_adj hxy)
    · exact Or.inl (subgraphCG_c_of_not_adj hxy)

/-- **Prop 2.5 with the printed hypotheses.** `A_n` non-empty subsets of `∂V` increasing to `∂V`; `H n = (V_n, E_n)`
connected subgraphs of `G` increasing to `G` with `A_n ⊆ V_n ∩ ∂V`; `W_n ⊆ V_n` increasing to `V`; `u_n` minimises (2.9)
among `f : V_n → ℝ` with `f = φ` on `A_n`. If `|φ| ≤ M` on `∂V` and `∑_{∂V} b < ∞`, then `u_n → u` pointwise (`u_n`
extended by `0` off `V_n`; each `x` lies in `V_n` for large `n`). -/
theorem tendsto_of_subgraphs_printed (hG : G.toSimpleGraph.Connected) {b : V → ℝ≥0} {B : Set V} (hB : B.Nonempty)
    (hbB : Summable fun v : B => (b v : ℝ)) {φ u : V → ℝ} (hu : IsKilledMinimizer G b B φ u) {M : ℝ}
    (hφM : ∀ x ∈ B, |φ x| ≤ M) {A : ℕ → Set V} (hAne : ∀ n, (A n).Nonempty) (hAmono : Monotone A)
    (hAcov : ⋃ n, A n = B) {H : ℕ → G.toSimpleGraph.Subgraph} (hHconn : ∀ n, (H n).Connected)
    (hHmono : Monotone H) (hHcov : ⨆ n, H n = ⊤) (hAH : ∀ n, A n ⊆ (H n).verts ∩ B) {W : ℕ → Set V}
    (hWH : ∀ n, W n ⊆ (H n).verts) (hWmono : Monotone W) (hWcov : ⋃ n, W n = univ) {U : ∀ n, (H n).verts → ℝ}
    (hU : ∀ n, IsMinimizerOn (subgraphEnergy (H n) b (W n)) (Subtype.val ⁻¹' A n) (fun v => φ v) (U n)) (x : V) :
    Tendsto (fun n => zeroExtend (U n) x) atTop (𝓝 (u x)) := by
  classical
  have hφ : ∑' v, B.indicator (fun v => ENNReal.ofReal ((b v : ℝ) * φ v ^ 2)) v < ⊤ :=
    tsum_indicator_lt_top_of_bdd hbB hφM
  have hAB : ∀ n, A n ⊆ B := fun n => (hAH n).trans inter_subset_right
  have hAV : ∀ n, A n ⊆ (H n).verts := fun n => (hAH n).trans inter_subset_left
  -- the minimisers of (2.9) are the library's minimisers on `subgraphCG`
  have hU' : ∀ n, IsKilledMinimizer (subgraphCG G (H n)) (fun v : (H n).verts => (W n).indicator b v)
      (Subtype.val ⁻¹' A n) (fun v : (H n).verts => φ v) (U n) := fun n =>
    (isMinimizerOn_subgraphEnergy_iff (hWH n) (subgraph_boundary_lt_top (hAB n) hφ)).1 (hU n)
  refine hu.tendsto_of_subgraphs hG hB (W := univ) (subset_univ _) hφM hφ (fun n => subgraphCG G (H n))
    (fun n => by rw [toSimpleGraph_subgraphCG]; exact (hHconn n).coe) (fun n x y => ?_) (fun x y hxy => ?_) hAV hAB hAne
    (fun x hx => ?_) hWH (fun _ => subset_univ _) (fun x _ => ?_) hU' x
  · by_cases h : (H n).Adj x y
    · exact Or.inr (subgraphCG_c_of_adj h)
    · exact Or.inl (subgraphCG_c_of_not_adj h)
  · have hadj : (⨆ n, H n).Adj x y := by
      rw [hHcov]
      exact hxy
    rw [SimpleGraph.Subgraph.iSup_adj] at hadj
    obtain ⟨n₀, hn₀⟩ := hadj
    filter_upwards [eventually_ge_atTop n₀] with n hn
    have hle := hHmono hn
    have hadjn : (H n).Adj x y := hle.2 hn₀
    exact ⟨(H n).edge_vert hadjn, (H n).edge_vert hadjn.symm, subgraphCG_c_of_adj hadjn⟩
  · have hx' : x ∈ ⋃ n, A n := by rw [hAcov]; exact hx
    obtain ⟨n₀, hn₀⟩ := mem_iUnion.1 hx'
    filter_upwards [eventually_ge_atTop n₀] with n hn
    exact hAmono hn hn₀
  · have hx' : x ∈ ⋃ n, W n := by rw [hWcov]; exact mem_univ x
    obtain ⟨n₀, hn₀⟩ := mem_iUnion.1 hx'
    filter_upwards [eventually_ge_atTop n₀] with n hn
    exact hWmono hn hn₀

end ParameterizedWalk.Revised.S2
