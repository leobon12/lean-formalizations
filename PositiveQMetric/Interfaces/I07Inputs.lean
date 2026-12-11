import PositiveQMetric.Assembly.Interfaces
import PositiveQMetric.S08.GraphRoute

/-!
# I07: the capped common-core input

This is a conditional section input, not a proved section theorem or a frozen
anchor. Its finite graph carries actual piecewise C¹ edge paths in the buffer.
The edge budget counts each abstract edge once. The producer must supply the
subdivided edge presentation used in the proof of Proposition 8.2; a bound on
union mass alone is not silently identified with an arbitrary presentation sum.
-/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.Interfaces

open Assembly

/-- A concrete finite core with its eligible vertices and realized edge paths.
This is geometric data, with no probability or quantitative estimate in its
fields. The cost of an edge is exactly its LFPP length in either orientation. -/
structure I07FiniteCore (p : Parameters) (ε : Scale) (A : Annulus p.d)
    (h : Distribution p.d) where
  vertexCount : ℕ
  graph : SimpleGraph (Fin vertexCount)
  connected : graph.Connected
  vertex : Fin vertexCount → Space p.d
  vertex_mem : ∀ v, vertex v ∈ annularBuffer A
  edgePath : Fin vertexCount → Fin vertexCount → ℝ → Space p.d
  edge_path : ∀ u v, graph.Adj u v →
    HigherDimLFPP.IsPcwC1Path (edgePath u v) (vertex u) (vertex v)
  edge_mem : ∀ u v, graph.Adj u v →
    MapsTo (edgePath u v) (Icc 0 1) (annularBuffer A)
  edgeCost : Sym2 (Fin vertexCount) → ℝ≥0∞
  edge_cost_eq : ∀ u v, graph.Adj u v →
    weightedLength p.ξ.1 (mollify p.ρ ε h) (edgePath u v) = edgeCost s(u, v)
  eligible : Finset (Fin vertexCount)
  eligible_nonempty : eligible.Nonempty

/-- The total length of the realized finite edge presentation, each edge once.
This is not a new definition of the source's weighted Hausdorff union mass. -/
def I07FiniteCore.totalLength {p : Parameters} {ε : Scale} {A : Annulus p.d}
    {h : Distribution p.d} (G : I07FiniteCore p ε A h) : ℝ≥0∞ := by
  classical
  exact ∑ e ∈ G.graph.edgeFinset, G.edgeCost e

/-- **SV-10.14**, "cap the good depth and obtain a deterministic menu":

"Fix annular geometry A⊂V, `ε>0`, and `0<p_*<1`. There exist integers
`L₀≤L≤M₀`, cutoff threshold `t₀>M₀`, a deterministic finite set `S⊂V`, and
constants `T>0,a>0`, such that for every `t≥t₀` an event of probability at
least `1-3p_*/4` has a connected core with eligible vertices in S, core mass
at most `Tb_t`, crossing cost at least `ab_t`, and every arm-to-core-vertex
attachment at cost at most `ε len_t(P)`."

Producer: PR-SV-10, using SV-10.11/10.13 and SV-08.13. This is the
piecewise-C¹-arm projection, in physical cutoff scales, retaining the proof's
separate vertex/edge budget witness. The discarded depth integers are producer
witnesses; the positive cutoff threshold records their only use here.

The producer also owes the §2/E-22 pinned compact-field comparison: every
distance below uses the literal pinned convolution and its own median `a`.
No equality with the stationary normalizer `b_t` is assumed. Measurability is
retained as in the SV-10.14 signature; the stronger metric/noise locality and
rational-grid clauses of SV-10.16 are not conclusions consumed by I07. -/
def I07CappedCoreInput (p : Parameters) : Prop :=
  0 < Q p → UniformEstimates p →
    ∀ (A : Annulus p.d) (δ failure : ℝ), 0 < δ → 0 < failure → failure < 1 →
      ∃ (F : Set (Space p.d)) (ε₀ T lower : ℝ),
        F.Finite ∧ 0 < ε₀ ∧ 0 < T ∧ 0 < lower ∧
        ∀ ε : Scale, ε.1 < ε₀ →
          ∃ E : Set (Distribution p.d), MeasurableSet E ∧
            ENNReal.ofReal (1 - 3 * failure / 4) ≤ HigherDimLQGMetric.normLGFLaw p.d E ∧
            ∀ h ∈ E, ∃ G : I07FiniteCore p ε A h,
              (∀ v ∈ G.eligible, G.vertex v ∈ F) ∧
              G.totalLength ≤ ENNReal.ofReal (T * a p ε) ∧
              ENNReal.ofReal (lower * a p ε) ≤ crossing p ε A h ∧
              ∀ P : ℝ → Space p.d, HigherDimLFPP.IsPcwC1Path P (P 0) (P 1) →
                MapsTo P (Icc 0 1) (annularBuffer A) →
                P 0 ∈ frontier (box A.inner.1 A.center) →
                P 1 ∈ frontier (box A.outer.1 A.center) →
                weightedLength p.ξ.1 (mollify p.ρ ε h) P < ⊤ →
                ∃ v ∈ G.eligible, ∃ t ∈ Icc (0 : ℝ) 1,
                  lfppDistanceIn p.ξ.1 p.ρ ε h (annularBuffer A) (P t) (G.vertex v) ≤
                    ENNReal.ofReal δ * weightedLength p.ξ.1 (mollify p.ρ ε h) P

end PositiveQMetric.Interfaces
