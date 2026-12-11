import PositiveQMetric.Metric.Length
import PositiveQMetric.S08.GraphRoute
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Routes in a finite connected core

SV-10.15, paper Proposition 11.2 / (11.3), text lines 2123–2144,
PDF pp. 39–40. A simple graph path uses each edge at most once, so its
cost is at most the sum over the entire edge presentation. The metric may
be the shared `D.internalMetric V`; no finite-distance assumption is used.
-/

noncomputable section
open scoped ENNReal

namespace PositiveQMetric

/-- The geometric content of the core route bound, for any extended metric.
`w` is the length of each realized edge; its endpoint bound is the only
property of an individual edge needed here. -/
theorem s10_vertex_distance_le_edge_sum
    {E V : Type*} [Fintype V] (D : ExtMetric E) (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) (loc : V → E)
    (w : Sym2 V → ℝ≥0∞)
    (hedge : ∀ u v, G.Adj u v → D (loc u, loc v) ≤ w s(u, v))
    (u v : V) : D (loc u, loc v) ≤ ∑ e ∈ G.edgeFinset, w e := by
  classical
  have hwalk {x y : V} (p : G.Walk x y) :
      D (loc x, loc y) ≤ (p.edges.map w).sum := by
    induction p with
    | nil => simp
    | @cons x y z h p ih =>
        simpa only [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons] using
          (D.triangle (loc x) (loc y) (loc z)).trans (add_le_add (hedge x y h) ih)
  obtain ⟨p, _, hcost⟩ := exists_graph_route_cost_le G hG w u v
  exact (hwalk p).trans hcost

/-- Infimal attachments can be composed through two fixed core vertices;
no attainment or measurable choice of attachment points is required. -/
theorem s10_internalSetDist_via_vertices {E : Type*} (D : ExtMetric E)
    (U : Set E) (A B : Set U) (v w : U) :
    D.internalSetDist U A B ≤ D.internalSetDist U A {v} +
      D.internal U (v, w) + D.internalSetDist U B {w} := by
  simp only [ExtMetric.internalSetDist, Set.mem_singleton_iff, iInf_iInf_eq_left]
  simp_rw [ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf fun x => le_iInf fun hx => le_iInf fun y => le_iInf fun hy => ?_
  apply (D.internalSetDist_le U hx hy).trans
  calc
    D.internal U (x, y) ≤ D.internal U (x, v) + D.internal U (v, y) :=
      D.internal_triangle U x v y
    _ ≤ D.internal U (x, v) + (D.internal U (v, w) + D.internal U (w, y)) :=
      add_le_add le_rfl (D.internal_triangle U v w y)
    _ = _ := by rw [D.internal_comm U w y]; exact (add_assoc _ _ _).symm

/-- The exact coefficient in (11.3), including its factor two. -/
theorem s10_two_arm_coefficient {ell₁ ell₂ : ℝ≥0∞} {eps T a b : ℝ}
    (heps : 0 ≤ eps) (hT : 0 ≤ T) (ha : 0 < a) (hb : 0 ≤ b)
    (h₁ : ENNReal.ofReal (a * b) ≤ ell₁) (h₂ : ENNReal.ofReal (a * b) ≤ ell₂) :
    ENNReal.ofReal eps * ell₁ + ENNReal.ofReal (T * b) +
      ENNReal.ofReal eps * ell₂ ≤
        ENNReal.ofReal (eps + T / (2 * a)) * (ell₁ + ell₂) := by
  have hquot : 0 ≤ T / (2 * a) := by positivity
  have htwice : ENNReal.ofReal (2 * a * b) ≤ ell₁ + ell₂ := by
    calc
      _ = ENNReal.ofReal (a * b) + ENNReal.ofReal (a * b) := by
        rw [← ENNReal.ofReal_add (mul_nonneg ha.le hb) (mul_nonneg ha.le hb)]
        congr 1
        ring
      _ ≤ _ := add_le_add h₁ h₂
  have hcore : ENNReal.ofReal (T * b) ≤
      ENNReal.ofReal (T / (2 * a)) * (ell₁ + ell₂) := by
    have heq : T / (2 * a) * (2 * a * b) = T * b := by field_simp
    calc
      _ = ENNReal.ofReal (T / (2 * a)) * ENNReal.ofReal (2 * a * b) := by
        rw [← ENNReal.ofReal_mul hquot, heq]
      _ ≤ _ := by gcongr
  calc
    _ = ENNReal.ofReal eps * (ell₁ + ell₂) + ENNReal.ofReal (T * b) := by ring
    _ ≤ ENNReal.ofReal eps * (ell₁ + ell₂) +
        ENNReal.ofReal (T / (2 * a)) * (ell₁ + ell₂) := add_le_add le_rfl hcore
    _ = _ := by rw [← add_mul, ENNReal.ofReal_add heps hquot]

/-- SV-10.15 / (11.3), simultaneously for every pair of finite-length arms.
The arms, their ranges and their lengths are parameters; the geometric
hypotheses are exactly the samplewise core and attachment conclusions of
SV-10.14. All vertices and all distances use the actual internal buffer.
There is one fixed core and one eligible subset for all arms. -/
theorem s10_two_arm_estimate
    {E V Arm : Type*} [Fintype V] (D : ExtMetric E) (U : Set E)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (loc : V → U) (w : Sym2 V → ℝ≥0∞) (eligible : Finset V)
    (hedge : ∀ u v, G.Adj u v → D.internal U (loc u, loc v) ≤ w s(u, v))
    (armRange : Arm → Set U) (ell : Arm → ℝ≥0∞)
    {eps T a b : ℝ} (heps : 0 ≤ eps) (hT : 0 ≤ T) (ha : 0 < a) (hb : 0 ≤ b)
    (hcore : ∑ e ∈ G.edgeFinset, w e ≤ ENNReal.ofReal (T * b))
    (hlower : ∀ P, ell P < ⊤ → ENNReal.ofReal (a * b) ≤ ell P)
    (hattach : ∀ P, ell P < ⊤ → ∃ v ∈ eligible,
      D.internalSetDist U (armRange P) {loc v} ≤ ENNReal.ofReal eps * ell P) :
    ∀ P₁ P₂, ell P₁ < ⊤ → ell P₂ < ⊤ →
      D.internalSetDist U (armRange P₁) (armRange P₂) ≤
        ENNReal.ofReal (eps + T / (2 * a)) * (ell P₁ + ell P₂) := by
  intro P₁ P₂ h₁ h₂
  obtain ⟨v, _, hv⟩ := hattach P₁ h₁
  obtain ⟨u, _, hu⟩ := hattach P₂ h₂
  have hroute : D.internal U (loc v, loc u) ≤ ENNReal.ofReal (T * b) :=
    (s10_vertex_distance_le_edge_sum (D.internalMetric U) G hG loc w hedge v u).trans hcore
  calc
    _ ≤ D.internalSetDist U (armRange P₁) {loc v} +
        D.internal U (loc v, loc u) + D.internalSetDist U (armRange P₂) {loc u} :=
      s10_internalSetDist_via_vertices D U _ _ _ _
    _ ≤ ENNReal.ofReal eps * ell P₁ + ENNReal.ofReal (T * b) +
        ENNReal.ofReal eps * ell P₂ := add_le_add (add_le_add hv hroute) hu
    _ ≤ _ := s10_two_arm_coefficient heps hT ha hb (hlower P₁ h₁) (hlower P₂ h₂)

end PositiveQMetric

#print axioms PositiveQMetric.s10_vertex_distance_le_edge_sum

#print axioms PositiveQMetric.s10_internalSetDist_via_vertices
#print axioms PositiveQMetric.s10_two_arm_coefficient
#print axioms PositiveQMetric.s10_two_arm_estimate
