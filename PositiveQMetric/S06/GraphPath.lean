import PositiveQMetric.Field.LFPP
import PositiveQMetric.S06.SegmentRefinement
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Actual LFPP paths extracted from finite connected polygonal unions

The intersection graph uses whole geometric segments as vertices. A simple
graph path visits each segment at most once; joining its intersection points
inside each segment therefore costs at most the literal union mass after
exact refinement.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace PositiveQMetric

/-- The source straight path is the affine line parametrization. -/
theorem segPath_eq_lineMap {d : ℕ} (x y : Space d) :
    HigherDimLFPP.segPath x y = AffineMap.lineMap x y := by
  funext t
  simp only [HigherDimLFPP.segPath, AffineMap.lineMap_apply_module', add_comm]

/-- Literal LFPP cost of a straight path is exactly its weighted Hausdorff mass. -/
theorem lfppLen_segPath_eq_hausdorff {d : ℕ} (ξ : ℝ)
    {φ : Space d → ℝ} (hφ : Measurable φ) (x y : Space d) :
    weightedLength ξ φ (HigherDimLFPP.segPath x y) =
      ∫⁻ z in segment ℝ x y, ENNReal.ofReal (Real.exp (ξ * φ z))
        ∂(Measure.hausdorffMeasure 1) := by
  have hw : Measurable (fun z => ENNReal.ofReal (Real.exp (ξ * φ z))) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.mul hφ).exp)
  rw [lintegral_hausdorff_segment x y hw]
  simp only [weightedLength, HigherDimLQGMetric.lfppLen,
    HigherDimLFPP.deriv_segPath, ENNReal.ofReal_mul (Real.exp_pos _).le]
  simp_rw [mul_comm _ (ENNReal.ofReal ‖y - x‖)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, segPath_eq_lineMap,
    ← dist_eq_norm_sub', ← edist_dist, edist_nndist]

/-- Restricting a straight edge to any two of its points decreases its cost. -/
theorem lfppLen_segPath_le_hausdorff_segment {d : ℕ} (ξ : ℝ)
    {φ : Space d → ℝ} (hφ : Measurable φ) {a b x y : Space d}
    (hx : x ∈ segment ℝ a b) (hy : y ∈ segment ℝ a b) :
    weightedLength ξ φ (HigherDimLFPP.segPath x y) ≤
      ∫⁻ z in segment ℝ a b, ENNReal.ofReal (Real.exp (ξ * φ z))
        ∂(Measure.hausdorffMeasure 1) := by
  rw [lfppLen_segPath_eq_hausdorff ξ hφ]
  exact lintegral_mono_set ((convex_segment a b).segment_subset hx hy)

/-- Additivity of the actual source LFPP cost under the library concatenation. -/
theorem lfppLen_concatPath {d : ℕ} (ξ : ℝ) {φ : Space d → ℝ}
    (hφ : Continuous φ) {P Q : ℝ → Space d} {x y z : Space d}
    (hP : HigherDimLQGMetric.IsPiecewiseC1Path P x y)
    (hQ : HigherDimLQGMetric.IsPiecewiseC1Path Q y z) :
    weightedLength ξ φ (HigherDimLFPP.concatPath P Q) =
      weightedLength ξ φ P + weightedLength ξ φ Q := by
  rw [weightedLength, HigherDimLQGMetric.lfppLen_eq_ofReal hφ (hP.concat hQ),
    HigherDimLFPP.lfppLength_concatPath hφ hP hQ,
    ENNReal.ofReal_add (HigherDimLFPP.lfppLength_nonneg _ _ _)
      (HigherDimLFPP.lfppLength_nonneg _ _ _)]
  rw [weightedLength, weightedLength, HigherDimLQGMetric.lfppLen_eq_ofReal hφ hP,
    HigherDimLQGMetric.lfppLen_eq_ofReal hφ hQ]

namespace PolygonalTrace

variable {d : ℕ}

/-- Two edge IDs are adjacent when their geometric segments intersect. -/
def intersectionGraph (A : PolygonalTrace (Space d)) : SimpleGraph (Fin A.edgeCount) where
  Adj i j := i ≠ j ∧
    (segment ℝ (A.start i) (A.finish i) ∩ segment ℝ (A.start j) (A.finish j)).Nonempty
  symm := ⟨by
    rintro i j ⟨hij, z, hzi, hzj⟩
    exact ⟨hij.symm, z, hzj, hzi⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem isCompact_edge (A : PolygonalTrace (Space d)) (i : Fin A.edgeCount) :
    IsCompact (segment ℝ (A.start i) (A.finish i)) := by
  rw [segment_eq_image_lineMap]
  exact isCompact_Icc.image AffineMap.lineMap_continuous

/-- Connectedness of the geometric union forces reachability of all edge IDs. -/
theorem intersectionGraph_reachable (A : PolygonalTrace (Space d))
    (hA : IsPreconnected A.trace) (i j : Fin A.edgeCount) :
    A.intersectionGraph.Reachable i j := by
  classical
  let U : Set (Space d) := ⋃ k : {k // A.intersectionGraph.Reachable i k},
    segment ℝ (A.start k) (A.finish k)
  let V : Set (Space d) := ⋃ k : {k // ¬ A.intersectionGraph.Reachable i k},
    segment ℝ (A.start k) (A.finish k)
  have hU : IsClosed U := isClosed_iUnion_of_finite fun k => (A.isCompact_edge k).isClosed
  have hV : IsClosed V := isClosed_iUnion_of_finite fun k => (A.isCompact_edge k).isClosed
  by_contra hij
  have hcover : A.trace ⊆ U ∪ V := by
    intro z hz
    obtain ⟨k, hk⟩ := mem_iUnion.mp hz
    by_cases hik : A.intersectionGraph.Reachable i k
    · exact Or.inl (mem_iUnion.mpr ⟨⟨k, hik⟩, hk⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨k, hik⟩, hk⟩)
  have hiU : A.start i ∈ U :=
    mem_iUnion.mpr ⟨⟨i, SimpleGraph.Reachable.rfl⟩, left_mem_segment ℝ _ _⟩
  have hjV : A.start j ∈ V :=
    mem_iUnion.mpr ⟨⟨j, hij⟩, left_mem_segment ℝ _ _⟩
  obtain ⟨z, hz, hzU, hzV⟩ := isPreconnected_closed_iff.1 hA U V hU hV hcover
    ⟨A.start i, mem_iUnion.mpr ⟨i, left_mem_segment ℝ _ _⟩, hiU⟩
    ⟨A.start j, mem_iUnion.mpr ⟨j, left_mem_segment ℝ _ _⟩, hjV⟩
  obtain ⟨k, hzk⟩ := mem_iUnion.mp hzU
  obtain ⟨l, hzl⟩ := mem_iUnion.mp hzV
  have hkl : A.intersectionGraph.Reachable k.val l.val := by
    by_cases h : k.val = l.val
    · rw [h]
    · exact SimpleGraph.Adj.reachable ⟨h, z, hzk, hzl⟩
  exact l.property (k.property.trans hkl)

/-- A graph walk can be realized by an actual source path. Its cost is bounded
by the sum of the masses of the segment IDs in the walk support. -/
theorem exists_lfppPath_le_walk (A : PolygonalTrace (Space d))
    (ξ : ℝ) {φ : Space d → ℝ} (hφ : Continuous φ)
    {i j : Fin A.edgeCount} (p : A.intersectionGraph.Walk i j)
    {x y : Space d} (hx : x ∈ segment ℝ (A.start i) (A.finish i))
    (hy : y ∈ segment ℝ (A.start j) (A.finish j)) :
    ∃ P : ℝ → Space d, HigherDimLQGMetric.IsPiecewiseC1Path P x y ∧
      MapsTo P (Icc 0 1) A.trace ∧
      weightedLength ξ φ P ≤ (p.support.map (fun k =>
        ∫⁻ z in segment ℝ (A.start k) (A.finish k),
          ENNReal.ofReal (Real.exp (ξ * φ z)) ∂(Measure.hausdorffMeasure 1))).sum := by
  induction p generalizing x with
  | nil =>
    refine ⟨HigherDimLFPP.segPath x y, HigherDimLFPP.isPcwC1Path_segPath _ _, ?_, ?_⟩
    · intro t ht
      exact mem_iUnion.mpr ⟨_, HigherDimLFPP.segPath_mem_of_convex
        (convex_segment _ _) hx hy ht⟩
    · simpa using lfppLen_segPath_le_hausdorff_segment ξ hφ.measurable hx hy
  | @cons i k j hik p ih =>
    obtain ⟨z, hzi, hzk⟩ := hik.2
    obtain ⟨Q, hQ, hQA, hQcost⟩ := ih hzk hy
    let P := HigherDimLFPP.segPath x z
    have hP : HigherDimLQGMetric.IsPiecewiseC1Path P x z :=
      HigherDimLFPP.isPcwC1Path_segPath _ _
    have hPA : MapsTo P (Icc 0 1) A.trace := by
      intro t ht
      exact mem_iUnion.mpr ⟨i, HigherDimLFPP.segPath_mem_of_convex
        (convex_segment _ _) hx hzi ht⟩
    refine ⟨HigherDimLFPP.concatPath P Q, hP.concat hQ,
      HigherDimLFPP.mapsTo_concatPath hPA hQA, ?_⟩
    rw [lfppLen_concatPath ξ hφ hP hQ]
    exact add_le_add (lfppLen_segPath_le_hausdorff_segment ξ hφ.measurable hx hzi) hQcost

/-- Any two points of a finite connected polygonal union can be joined inside
that union by an admissible source LFPP path costing at most its literal
weighted Hausdorff mass. -/
theorem exists_lfppPath_le_mass (A : PolygonalTrace (Space d))
    (hA : IsPreconnected A.trace) (ξ : ℝ) {φ : Space d → ℝ}
    (hφ : Continuous φ) {x y : Space d} (hx : x ∈ A.trace) (hy : y ∈ A.trace) :
    ∃ P : ℝ → Space d, HigherDimLQGMetric.IsPiecewiseC1Path P x y ∧
      MapsTo P (Icc 0 1) A.trace ∧
      weightedLength ξ φ P ≤ A.mass (fun z => ENNReal.ofReal (Real.exp (ξ * φ z))) := by
  classical
  obtain ⟨B, htrace, _, hmass⟩ := A.exists_exact_refinement
  rw [← htrace] at hA hx hy
  obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
  obtain ⟨j, hyj⟩ := mem_iUnion.mp hy
  obtain ⟨p, hp⟩ := (B.intersectionGraph_reachable hA i j).exists_isPath
  obtain ⟨P, hP, hPB, hcost⟩ := B.exists_lfppPath_le_walk ξ hφ p hxi hyj
  refine ⟨P, hP, ?_, hcost.trans ?_⟩
  · rwa [htrace] at hPB
  · rw [hmass, ← List.sum_toFinset _ hp.support_nodup]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end PolygonalTrace
end PositiveQMetric
