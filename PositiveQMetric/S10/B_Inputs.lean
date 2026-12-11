import PositiveQMetric.Field.LFPP

/-!
# Second prover of SV-10 (PR-SV-10-B): arms, finite cores and the SV-10.14 input

Blueprint `blueprint/SV-10.md`, steps SV-10.14–SV-10.16; paper Proposition 11.2 and its proof,
text lines 2123–2147 (PDF pp. 39–40).

Vocabulary. Everything is stated for one continuous field `φ : Space d → ℝ` per outcome and
cutoff (for instance `X_t(ω)`, or the pinned mollified field `mollify ρ ε h`), with the shared
`PositiveQMetric.weightedLength` (the extended LFPP length `∫ e^{ξφ(P)}|P'|`) and
`PositiveQMetric.weightedDistanceIn` (the extended LFPP path infimum in a constraint set; for
open sets it is the actual internal metric, `fieldDistIn_eq_internal`). No parallel definition
of the field, of LFPP or of an internal metric is made.

* `S10BIsArm V Bin Bout P`: a crossing arm of the band whose two boundary components are `Bin`
  (inner) and `Bout` (outer): a piecewise `C¹` path on `[0,1]` from `Bin` to `Bout` staying in
  the buffer `V`. Piecewise `C¹` arms are the arms of the assembly interfaces
  (`Assembly.ConnectorEvent`, `Interfaces.I07CappedCoreInput`); their lengths are finite.
* `S10BFieldCore ξ φ V`: a finite connected core in `V` (geometric data only): a connected
  finite simple graph, vertex locations in `V`, realized piecewise `C¹` edge paths in `V`, an
  edge budget dominating each realized edge length, and the eligible (attachment) vertices.
  Its `mass` is the sum of the budgets over the abstract edges, each edge once (the edge-sum
  budget of the proof of Proposition 8.2, XR-1 finding XR-F11; it is not the weighted
  Hausdorff union mass of (6.2)). The fields mirror `Interfaces.I07FiniteCore`, for an
  arbitrary continuous field instead of the pinned `mollify p.ρ ε h`.
* `S10BCappedMenuInput`: the conclusion of SV-10.14 in this vocabulary (producer: PR-SV-10,
  `S10/CommonCore.lean`, `s10_capped_core`, stated there for an abstract extended metric).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

/-- A crossing arm of the band with inner boundary component `Bin` and outer boundary
component `Bout`, inside the buffer `V` (blueprint SV-10, setup paragraph "A crossing arm is a
continuous curve traversing the two boundary components of A … with finite D_t-length"; here
piecewise `C¹`, as in the assembly interfaces). -/
def S10BIsArm {d : ℕ} (V Bin Bout : Set (Space d)) (P : ℝ → Space d) : Prop :=
  HigherDimLFPP.IsPcwC1Path P (P 0) (P 1) ∧ MapsTo P (Icc 0 1) V ∧ P 0 ∈ Bin ∧ P 1 ∈ Bout

/-- A finite connected core in the buffer `V` for the field `φ` (geometric data only; no
probability estimate is a field). Each realized edge path has LFPP length at most its budget. -/
structure S10BFieldCore {d : ℕ} (ξ : ℝ) (φ : Space d → ℝ) (V : Set (Space d)) where
  vertexCount : ℕ
  graph : SimpleGraph (Fin vertexCount)
  connected : graph.Connected
  vertex : Fin vertexCount → Space d
  vertex_mem : ∀ v, vertex v ∈ V
  edgePath : Fin vertexCount → Fin vertexCount → ℝ → Space d
  edge_path : ∀ u v, graph.Adj u v →
    HigherDimLFPP.IsPcwC1Path (edgePath u v) (vertex u) (vertex v)
  edge_mem : ∀ u v, graph.Adj u v → MapsTo (edgePath u v) (Icc 0 1) V
  edgeCost : Sym2 (Fin vertexCount) → ℝ≥0∞
  edge_cost_le : ∀ u v, graph.Adj u v → weightedLength ξ φ (edgePath u v) ≤ edgeCost s(u, v)
  eligible : Finset (Fin vertexCount)
  eligible_nonempty : eligible.Nonempty

/-- The core mass: the sum of the edge budgets, each abstract edge once. -/
def S10BFieldCore.mass {d : ℕ} {ξ : ℝ} {φ : Space d → ℝ} {V : Set (Space d)}
    (G : S10BFieldCore ξ φ V) : ℝ≥0∞ := by
  classical
  exact ∑ e ∈ G.graph.edgeFinset, G.edgeCost e

/-- **Producing step SV-10.14** ("cap the good depth and obtain a deterministic menu"), stated
for the field process `φ t ω` at real cutoff `t`, buffer `V`, band boundary components
`Bin, Bout` and point normalizer `b`. Blueprint wording: "Fix annular geometry A⊂V, `ε>0`, and
`0<p_*<1`. There exist integers `L₀≤L≤M₀`, cutoff threshold `t₀>M₀`, a deterministic finite set
`S⊂V`, and constants `T>0,a>0`, such that for every `t≥t₀` an event of probability at least
`1-3p_*/4` has a connected core with eligible vertices in S, core mass at most `Tb_t`, crossing
cost at least `ab_t`, and every arm-to-core-vertex attachment at cost at most `ε len_t(P)`."
The depth integers `L, M₀` are producer witnesses whose only outside use is the cutoff
threshold; they are discarded. "Crossing cost at least `ab_t`" is stated for every crossing
arm; the attachment of an arm is at one of its points. Producer: PR-SV-10 (`s10_capped_core`,
`S10/CommonCore.lean`, abstract-metric form). -/
def S10BCappedMenuInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ξ : ℝ)
    (φ : ℝ → Ω → Space d → ℝ) (V Bin Bout : Set (Space d)) (b : ℝ → ℝ) : Prop :=
  ∀ ε pStar : ℝ, 0 < ε → 0 < pStar → pStar < 1 →
    ∃ (S : Finset (Space d)) (t₀ T a : ℝ), (↑S : Set (Space d)) ⊆ V ∧ 0 < T ∧ 0 < a ∧
      ∀ t : ℝ, t₀ ≤ t → ∃ Gt : Set Ω, MeasurableSet Gt ∧
        ENNReal.ofReal (1 - 3 * pStar / 4) ≤ μ Gt ∧
        ∀ ω ∈ Gt, ∃ G : S10BFieldCore ξ (φ t ω) V,
          (∀ v ∈ G.eligible, G.vertex v ∈ S) ∧
          G.mass ≤ ENNReal.ofReal (T * b t) ∧
          (∀ P, S10BIsArm V Bin Bout P →
            ENNReal.ofReal (a * b t) ≤ weightedLength ξ (φ t ω) P) ∧
          ∀ P, S10BIsArm V Bin Bout P → ∃ v ∈ G.eligible, ∃ s ∈ Icc (0 : ℝ) 1,
            weightedDistanceIn ξ (φ t ω) V (P s) (G.vertex v) ≤
              ENNReal.ofReal ε * weightedLength ξ (φ t ω) P

end PositiveQMetric
