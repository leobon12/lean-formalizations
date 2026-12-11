import PositiveQMetric.Interfaces.I07Connectors
import PositiveQMetric.S10.B_Inputs
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# IF-07-c: deterministic adapters from §10's field cores to I07's finite cores

§10 (PR-SV-10 / PR-SV-10-B, `S10/B_Inputs.lean`) states the capped common core of
Proposition 11.2 (SV-10.14) for an arbitrary continuous field `φ t ω` at real cutoff `t`,
with cores `S10BFieldCore` whose edge paths have LFPP length **at most** their budget, and
arms `S10BIsArm`. Interface I07 (`Interfaces/I07Inputs.lean`) asks for the pinned field
`mollify p.ρ ε h` at physical scale `ε`, cores `I07FiniteCore` whose edge cost **equals** the
realized LFPP length in both orientations, and the same piecewise-C¹ arms.

This file proves the purely deterministic part of the match:

* `i07cScale t = 2^{-t}` (for `t ≥ 0`), its inverse `i07cCutoff ε = log₂(1/ε)`, and the
  pinned field / pinned median along real cutoffs;
* `I07FiniteCore` from `S10BFieldCore` (edges reoriented by time reversal, costs replaced by
  the realized lengths; the total length is at most the §10 mass);
* arms of I07 are `S10BIsArm` of the annular buffer, and the unrestricted crossing is at most
  the length of every arm.
-/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.Interfaces

open Assembly

/-! ## Real cutoffs and physical scales -/

/-- The physical scale of the real cutoff `t`: `2^{-t}` for `t ≥ 0` (negative cutoffs are
clipped to `0`, scale `1`; they are never used). -/
def i07cScale (t : ℝ) : Scale := dyadicScale (Real.toNNReal t)

/-- The real cutoff of a physical scale, `log₂(1/ε)`. -/
def i07cCutoff (ε : Scale) : ℝ := -Real.logb 2 ε.1

theorem i07cScale_cutoff (ε : Scale) (hε : ε.1 ≤ 1) : i07cScale (i07cCutoff ε) = ε := by
  have ht : 0 ≤ i07cCutoff ε := by
    unfold i07cCutoff
    have : Real.logb 2 ε.1 ≤ 0 := Real.logb_nonpos (by norm_num) ε.2.le hε
    linarith
  apply Subtype.ext
  show (2 : ℝ) ^ (-((Real.toNNReal (i07cCutoff ε) : ℝ))) = ε.1
  rw [Real.coe_toNNReal _ ht, i07cCutoff, neg_neg]
  exact Real.rpow_logb (by norm_num) (by norm_num) ε.2

/-- Below `2^{-t₀}` (and below `1`) the real cutoff exceeds `t₀`. -/
theorem i07c_le_cutoff {t₀ : ℝ} {ε : Scale} (hε : ε.1 < (2 : ℝ) ^ (-t₀)) :
    t₀ ≤ i07cCutoff ε := by
  unfold i07cCutoff
  have h := (Real.logb_lt_logb_iff (b := 2) (by norm_num) ε.2
    (Real.rpow_pos_of_pos (by norm_num) _)).2 hε
  rw [Real.logb_rpow (by norm_num) (by norm_num)] at h
  linarith

/-- The pinned compact-convolution field of I07 along real cutoffs. -/
def i07cField (p : Parameters) (t : ℝ) (h : Distribution p.d) : Space p.d → ℝ :=
  mollify p.ρ (i07cScale t) h

/-- The pinned lower point median of I07 along real cutoffs. -/
def i07cNormalizer (p : Parameters) (t : ℝ) : ℝ := a p (i07cScale t)

/-! ## Arms -/

/-- The boundary components of an assembly annulus, as §10's `Bin`, `Bout`. -/
abbrev i07cInner {d : ℕ} (A : Annulus d) : Set (Space d) := frontier (box A.inner.1 A.center)

abbrev i07cOuter {d : ℕ} (A : Annulus d) : Set (Space d) := frontier (box A.outer.1 A.center)

/-- The unrestricted crossing of `A` is at most the LFPP length of every crossing arm. -/
theorem i07c_crossing_le_arm (p : Parameters) (ε : Scale) (A : Annulus p.d)
    (h : Distribution p.d) {P : ℝ → Space p.d}
    (hP : S10BIsArm (annularBuffer A) (i07cInner A) (i07cOuter A) P) :
    crossing p ε A h ≤ weightedLength p.ξ.1 (mollify p.ρ ε h) P := by
  obtain ⟨hpath, -, h0, h1⟩ := hP
  unfold crossing
  refine iInf_le_of_le (P 0) (iInf_le_of_le h0 (iInf_le_of_le (P 1) (iInf_le_of_le h1 ?_)))
  exact HigherDimLQGMetric.fieldDistIn_le_lfppLen hpath (mapsTo_univ _ _)

/-! ## Field cores -/

/-- Time reversal preserves the LFPP length of a piecewise-C¹ path in a continuous field. -/
theorem i07c_weightedLength_revPath {d : ℕ} (ξ : ℝ) {φ : Space d → ℝ} (hφ : Continuous φ)
    {γ : ℝ → Space d} {x y : Space d} (hγ : HigherDimLFPP.IsPcwC1Path γ x y) :
    weightedLength ξ φ (HigherDimLFPP.revPath γ) = weightedLength ξ φ γ := by
  unfold weightedLength
  rw [HigherDimLQGMetric.lfppLen_eq_ofReal hφ hγ.revPath,
    HigherDimLQGMetric.lfppLen_eq_ofReal hφ hγ, HigherDimLFPP.lfppLength_revPath]

/-- Orient every edge path from its smaller endpoint, reversing the other orientation. -/
def i07cEdgePath {d n : ℕ} (P : Fin n → Fin n → ℝ → Space d) (u v : Fin n) : ℝ → Space d :=
  if u ≤ v then P u v else HigherDimLFPP.revPath (P v u)

/-- The realized LFPP length of an edge, symmetric in its endpoints. -/
def i07cEdgeLength {d n : ℕ} (ξ : ℝ) (φ : Space d → ℝ) (P : Fin n → Fin n → ℝ → Space d) :
    Sym2 (Fin n) → ℝ≥0∞ :=
  Sym2.lift ⟨fun u v => weightedLength ξ φ (i07cEdgePath P (min u v) (max u v)),
    fun u v => by dsimp only; rw [min_comm, max_comm]⟩

section Core

variable {d : ℕ} {ξ : ℝ} {φ : Space d → ℝ} {V : Set (Space d)}

theorem i07c_edgePath_path (G : S10BFieldCore ξ φ V) (u v : Fin G.vertexCount)
    (huv : G.graph.Adj u v) :
    HigherDimLFPP.IsPcwC1Path (i07cEdgePath G.edgePath u v) (G.vertex u) (G.vertex v) := by
  unfold i07cEdgePath
  split_ifs
  · exact G.edge_path u v huv
  · exact (G.edge_path v u huv.symm).revPath

theorem i07c_edgePath_mem (G : S10BFieldCore ξ φ V) (u v : Fin G.vertexCount)
    (huv : G.graph.Adj u v) : MapsTo (i07cEdgePath G.edgePath u v) (Icc 0 1) V := by
  unfold i07cEdgePath
  split_ifs
  · exact G.edge_mem u v huv
  · exact HigherDimLFPP.mapsTo_revPath (G.edge_mem v u huv.symm)

/-- The realized length of an edge, in its own orientation. -/
theorem i07c_edgeLength_eq (hφ : Continuous φ) (G : S10BFieldCore ξ φ V)
    (u v : Fin G.vertexCount) (huv : G.graph.Adj u v) :
    weightedLength ξ φ (i07cEdgePath G.edgePath u v) =
      i07cEdgeLength ξ φ G.edgePath s(u, v) := by
  simp only [i07cEdgeLength, Sym2.lift_mk]
  rcases le_total u v with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h]
    by_cases hvu : v = u
    · subst hvu; rfl
    have hlt : ¬ u ≤ v := fun h' => hvu (le_antisymm h h')
    simp only [i07cEdgePath, hlt, h, ↓reduceIte]
    exact i07c_weightedLength_revPath ξ hφ (G.edge_path v u huv.symm)

/-- The realized length of an edge is at most its §10 budget. -/
theorem i07c_edgeLength_le (hφ : Continuous φ) (G : S10BFieldCore ξ φ V)
    (u v : Fin G.vertexCount) (huv : G.graph.Adj u v) :
    i07cEdgeLength ξ φ G.edgePath s(u, v) ≤ G.edgeCost s(u, v) := by
  rw [← i07c_edgeLength_eq hφ G u v huv]
  unfold i07cEdgePath
  split_ifs
  · exact G.edge_cost_le u v huv
  · rw [i07c_weightedLength_revPath ξ hφ (G.edge_path v u huv.symm), Sym2.eq_swap]
    exact G.edge_cost_le v u huv.symm

end Core

/-- **I07's finite core from §10's field core.** Same graph, vertices and eligible set; edge
paths reoriented by time reversal; edge costs are the realized LFPP lengths. -/
def i07cFiniteCore (p : Parameters) (ε : Scale) (A : Annulus p.d) (h : Distribution p.d)
    (G : S10BFieldCore p.ξ.1 (mollify p.ρ ε h) (annularBuffer A)) : I07FiniteCore p ε A h where
  vertexCount := G.vertexCount
  graph := G.graph
  connected := G.connected
  vertex := G.vertex
  vertex_mem := G.vertex_mem
  edgePath := i07cEdgePath G.edgePath
  edge_path := i07c_edgePath_path G
  edge_mem := i07c_edgePath_mem G
  edgeCost := i07cEdgeLength p.ξ.1 (mollify p.ρ ε h) G.edgePath
  edge_cost_eq := i07c_edgeLength_eq (continuous_mollify p.ρ ε h) G
  eligible := G.eligible
  eligible_nonempty := G.eligible_nonempty

/-- The I07 total length of the converted core is at most §10's mass. -/
theorem i07cFiniteCore_totalLength_le (p : Parameters) (ε : Scale) (A : Annulus p.d)
    (h : Distribution p.d) (G : S10BFieldCore p.ξ.1 (mollify p.ρ ε h) (annularBuffer A)) :
    (i07cFiniteCore p ε A h G).totalLength ≤ G.mass := by
  classical
  unfold I07FiniteCore.totalLength S10BFieldCore.mass
  refine Finset.sum_le_sum fun e he => ?_
  induction e using Sym2.ind with
  | h u v =>
    have huv : G.graph.Adj u v := (SimpleGraph.mem_edgeFinset.mp he)
    exact i07c_edgeLength_le (continuous_mollify p.ρ ε h) G u v huv

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i07cScale_cutoff
#print axioms PositiveQMetric.Interfaces.i07c_le_cutoff
#print axioms PositiveQMetric.Interfaces.i07c_crossing_le_arm
#print axioms PositiveQMetric.Interfaces.i07cFiniteCore_totalLength_le
