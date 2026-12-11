import PositiveQMetric.Interfaces.I07Inputs

/-!
# I07 from the capped common core

The only section input is the refined finite-core conclusion of SV-10.14.
Routing, path finiteness and the physical-cutoff/event adapters are proved here.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.Interfaces

open Assembly

/-- The existing simple graph route bound applies to the literal constrained
LFPP infimum. No identification with an unrelated internal metric is needed. -/
theorem I07FiniteCore.vertex_distance_le_totalLength {p : Parameters} {ε : Scale}
    {A : Annulus p.d} {h : Distribution p.d} (G : I07FiniteCore p ε A h)
    (u v : Fin G.vertexCount) :
    lfppDistanceIn p.ξ.1 p.ρ ε h (annularBuffer A) (G.vertex u) (G.vertex v) ≤
      G.totalLength := by
  classical
  have hedge (x y : Fin G.vertexCount) (hxy : G.graph.Adj x y) :
      lfppDistanceIn p.ξ.1 p.ρ ε h (annularBuffer A) (G.vertex x) (G.vertex y) ≤
        G.edgeCost s(x, y) :=
    (HigherDimLQGMetric.fieldDistIn_le_lfppLen (G.edge_path x y hxy)
      (G.edge_mem x y hxy)).trans_eq (G.edge_cost_eq x y hxy)
  have hwalk {x y : Fin G.vertexCount} (P : G.graph.Walk x y) :
      lfppDistanceIn p.ξ.1 p.ρ ε h (annularBuffer A) (G.vertex x) (G.vertex y) ≤
        (P.edges.map G.edgeCost).sum := by
    induction P with
    | @nil x =>
        simp only [SimpleGraph.Walk.edges_nil, List.map_nil, List.sum_nil]
        exact (HigherDimLQGMetric.fieldDistIn_self (ξ := p.ξ.1)
          (φ := mollify p.ρ ε h) (G.vertex_mem x)).le
    | @cons x y z hxy P ih =>
        simp only [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons]
        exact (HigherDimLQGMetric.fieldDistIn_triangle (ξ := p.ξ.1)
            (V := annularBuffer A) (continuous_mollify p.ρ ε h)
            (G.vertex x) (G.vertex y) (G.vertex z)).trans
              (add_le_add (hedge x y hxy) ih)
  obtain ⟨P, _, hcost⟩ :=
    exists_graph_route_cost_le G.graph G.connected G.edgeCost u v
  exact (hwalk P).trans hcost

/-- Project the same finite core to its eligible spatial vertices. The event
retains one eligible subset across every arm and every pair of vertices. -/
theorem i07_connectorEvent_of_core {p : Parameters} {ε : Scale} {A : Annulus p.d}
    {δ T : ℝ} {F : Set (Space p.d)} {h : Distribution p.d}
    (G : I07FiniteCore p ε A h)
    (hmenu : ∀ v ∈ G.eligible, G.vertex v ∈ F)
    (hcore : G.totalLength ≤ ENNReal.ofReal (T * a p ε))
    (hattach : ∀ P : ℝ → Space p.d,
      HigherDimLFPP.IsPcwC1Path P (P 0) (P 1) →
      MapsTo P (Icc 0 1) (annularBuffer A) →
      P 0 ∈ frontier (box A.inner.1 A.center) →
      P 1 ∈ frontier (box A.outer.1 A.center) →
      weightedLength p.ξ.1 (mollify p.ρ ε h) P < ⊤ →
      ∃ v ∈ G.eligible, ∃ t ∈ Icc (0 : ℝ) 1,
        lfppDistanceIn p.ξ.1 p.ρ ε h (annularBuffer A) (P t) (G.vertex v) ≤
          ENNReal.ofReal δ * weightedLength p.ξ.1 (mollify p.ρ ε h) P) :
    ConnectorEvent p ε A δ F T h := by
  refine ⟨G.vertex '' (G.eligible : Set (Fin G.vertexCount)), ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact hmenu v hv
  · obtain ⟨v, hv⟩ := G.eligible_nonempty
    exact ⟨G.vertex v, v, hv, rfl⟩
  · rintro _ ⟨v, _, rfl⟩
    exact G.vertex_mem v
  · rintro _ ⟨v, _, rfl⟩ _ ⟨w, _, rfl⟩
    exact (G.vertex_distance_le_totalLength v w).trans hcore
  · intro P hP hPV hinner houter
    have hlength : weightedLength p.ξ.1 (mollify p.ρ ε h) P < ⊤ := by
      exact (HigherDimLQGMetric.lfppLen_eq_ofReal
        (continuous_mollify p.ρ ε h) hP).trans_lt ENNReal.ofReal_lt_top
    obtain ⟨v, hv, t, ht, hdist⟩ := hattach P hP hPV hinner houter hlength
    exact ⟨G.vertex v, ⟨v, hv, rfl⟩, t, ht, hdist⟩

/-- I07 under the standing positive-Q hypothesis and the explicit, still
unproved section input SV-10.14 (including its pinned-field transfer).
`UniformEstimates` is supplied at the architecture's I06 → I07 boundary. -/
theorem i07_holds (p : Parameters) (hQ : 0 < Q p)
    (hCappedCore : I07CappedCoreInput p) : ConnectorsStatement p := by
  intro estimates A δ failure hδ hfailure hfailureOne
  obtain ⟨F, ε₀, T, lower, hF, hε₀, hT, _hlower, hgood⟩ :=
    hCappedCore hQ estimates A δ failure hδ hfailure hfailureOne
  refine ⟨F, T, hF, hT, ?_⟩
  have hval : Tendsto (fun ε : Scale => ε.1) smallScales (𝓝 (0 : ℝ)) :=
    Filter.tendsto_comap
  have hsmall : ∀ᶠ ε : Scale in smallScales, ε.1 < ε₀ :=
    hval.eventually (Iio_mem_nhds hε₀)
  filter_upwards [hsmall] with ε hε
  obtain ⟨E, hE, hprob, hcore⟩ := hgood ε hε
  refine ⟨E, hE, ?_, ?_⟩
  · calc
      1 - ENNReal.ofReal failure = ENNReal.ofReal (1 - failure) := by
        rw [ENNReal.ofReal_sub 1 hfailure.le]
        simp
      _ ≤ ENNReal.ofReal (1 - 3 * failure / 4) :=
        ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ HigherDimLQGMetric.normLGFLaw p.d E := hprob
  · intro h hh
    obtain ⟨G, hmenu, hmass, _hcrossing, hattach⟩ := hcore h hh
    exact i07_connectorEvent_of_core G hmenu hmass hattach

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.I07FiniteCore.vertex_distance_le_totalLength
#print axioms PositiveQMetric.Interfaces.i07_connectorEvent_of_core
#print axioms PositiveQMetric.Interfaces.i07_holds
