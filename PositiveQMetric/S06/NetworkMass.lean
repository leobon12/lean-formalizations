import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Tactic

/-!
# Polygonal traces and literal Hausdorff union mass

SV-06.1, definition (6.2) and Lemma 6.1, paper pp. 25–26,
text lines 1352–1409. The public mass is the integral against restricted
one-dimensional Hausdorff measure. A presentation may have overlapping edges;
its additive cost is only an upper bound until intersections are removed.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace PositiveQMetric

/-- Transport of restricted Hausdorff measure along a straight segment, including a
degenerate segment. This identity counts the image rather than its parametrization. -/
theorem hausdorff_restrict_segment_eq_map {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (a b : E) :
    (Measure.hausdorffMeasure 1).restrict (segment ℝ a b) =
      nndist a b • Measure.map (AffineMap.lineMap a b)
        ((volume : Measure ℝ).restrict (Icc 0 1)) := by
  ext s hs
  rw [Measure.restrict_apply hs, Measure.smul_apply,
    Measure.map_apply AffineMap.lineMap_continuous.measurable hs,
    Measure.restrict_apply (AffineMap.lineMap_continuous.measurable hs)]
  have himage : s ∩ segment ℝ a b =
      AffineMap.lineMap a b '' ((AffineMap.lineMap a b ⁻¹' s) ∩ Icc (0 : ℝ) 1) := by
    rw [segment_eq_image_lineMap]
    ext x
    constructor
    · rintro ⟨hxs, t, ht, rfl⟩
      exact ⟨t, ⟨hxs, ht⟩, rfl⟩
    · rintro ⟨t, ⟨hts, ht⟩, rfl⟩
      exact ⟨hts, t, ht, rfl⟩
  rw [himage, hausdorffMeasure_lineMap_image, hausdorffMeasure_real]

/-- A weighted segment's literal Hausdorff integral is its weighted line integral. -/
theorem lintegral_hausdorff_segment {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (a b : E) {w : E → ℝ≥0∞} (hw : Measurable w) :
    (∫⁻ x in segment ℝ a b, w x ∂(Measure.hausdorffMeasure 1)) =
      (nndist a b : ℝ≥0∞) * ∫⁻ t in Icc (0 : ℝ) 1, w (AffineMap.lineMap a b t) := by
  rw [hausdorff_restrict_segment_eq_map, lintegral_smul_measure,
    lintegral_map hw AffineMap.lineMap_continuous.measurable]
  rfl

private theorem compact_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) : IsCompact (segment ℝ x y) := by
  rw [segment_eq_image_lineMap]
  exact isCompact_Icc.image AffineMap.lineMap_continuous

/-- A finite straight-edge presentation. Nondegeneracy does not rule out overlap. -/
structure PolygonalTrace (E : Type*) where
  edgeCount : ℕ
  start : Fin edgeCount → E
  finish : Fin edgeCount → E
  nondegenerate : ∀ i, start i ≠ finish i

namespace PolygonalTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The geometric union, with no multiplicity from its edge presentation. -/
def trace (A : PolygonalTrace E) : Set E :=
  ⋃ i, segment ℝ (A.start i) (A.finish i)

theorem isCompact_trace (A : PolygonalTrace E) : IsCompact A.trace :=
  isCompact_iUnion fun i => compact_segment (A.start i) (A.finish i)

theorem measurableSet_trace (A : PolygonalTrace E) : MeasurableSet A.trace :=
  A.isCompact_trace.isClosed.measurableSet

/-- The mass in (6.2), counting each geometric point only once. -/
def mass (A : PolygonalTrace E) (w : E → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x in A.trace, w x ∂(Measure.hausdorffMeasure 1)

/-- Before subdivision, the edge presentation gives an upper bound on union mass. -/
theorem mass_le_sum (A : PolygonalTrace E) (w : E → ℝ≥0∞) :
    A.mass w ≤ ∑ i, ∫⁻ x in segment ℝ (A.start i) (A.finish i),
      w x ∂(Measure.hausdorffMeasure 1) := by
  simpa only [mass, trace, tsum_fintype] using
    (lintegral_iUnion_le (μ := Measure.hausdorffMeasure 1)
      (fun i => segment ℝ (A.start i) (A.finish i)) w)

/-- Every bounded finite density has finite mass on a polygonal trace. -/
theorem mass_lt_top_of_bound (A : PolygonalTrace E) {w : E → ℝ≥0∞}
    {M : ℝ≥0∞} (hM : M < ⊤) (hw : ∀ x ∈ A.trace, w x ≤ M) :
    A.mass w < ⊤ := by
  have hseg (i : Fin A.edgeCount) :
      (∫⁻ x in segment ℝ (A.start i) (A.finish i),
        w x ∂(Measure.hausdorffMeasure 1)) < ⊤ := by
    calc
      _ ≤ ∫⁻ _x in segment ℝ (A.start i) (A.finish i),
          M ∂(Measure.hausdorffMeasure 1) :=
        setLIntegral_mono' (compact_segment _ _).isClosed.measurableSet
          fun x hx => hw x (mem_iUnion.mpr ⟨i, hx⟩)
      _ = M * edist (A.start i) (A.finish i) := by
        rw [lintegral_const, Measure.restrict_apply_univ, hausdorffMeasure_segment]
      _ < ⊤ := ENNReal.mul_lt_top hM (edist_lt_top _ _)
  exact A.mass_le_sum w |>.trans_lt (ENNReal.sum_lt_top.mpr fun i _ => hseg i)

/-- In particular continuous real densities, including `exp (ξ Xₙ)`, have finite mass. -/
theorem mass_ofReal_lt_top (A : PolygonalTrace E) {w : E → ℝ}
    (hw : ContinuousOn w A.trace) :
    A.mass (fun x => ENNReal.ofReal (w x)) < ⊤ := by
  obtain ⟨M, hM⟩ := A.isCompact_trace.bddAbove_image hw
  apply A.mass_lt_top_of_bound (M := ENNReal.ofReal M) ENNReal.ofReal_lt_top
  intro x hx
  exact ENNReal.ofReal_le_ofReal (hM (mem_image_of_mem w hx))

/-- An already subdivided presentation with null pairwise intersections has exact mass. -/
theorem mass_eq_sum_of_aeDisjoint (A : PolygonalTrace E) (w : E → ℝ≥0∞)
    (hdisj : Pairwise fun i j => AEDisjoint (Measure.hausdorffMeasure 1)
      (segment ℝ (A.start i) (A.finish i))
      (segment ℝ (A.start j) (A.finish j))) :
    A.mass w = ∑ i, ∫⁻ x in segment ℝ (A.start i) (A.finish i),
      w x ∂(Measure.hausdorffMeasure 1) := by
  simpa only [mass, trace, tsum_fintype] using
    (lintegral_iUnion₀ (fun i =>
      (compact_segment (A.start i) (A.finish i)).isClosed.measurableSet.nullMeasurableSet)
        hdisj w)

/-- Mass is independent of any choice of edge presentation with the same trace. -/
theorem mass_congr_trace {A B : PolygonalTrace E} (h : A.trace = B.trace)
    (w : E → ℝ≥0∞) : A.mass w = B.mass w := by
  simp only [mass, h]

/-- Hausdorff length of every finite straight-edge union is finite. -/
theorem hausdorff_trace_lt_top (A : PolygonalTrace E) :
    Measure.hausdorffMeasure 1 A.trace < ⊤ := by
  have h := A.mass_lt_top_of_bound (w := fun _ => 1) ENNReal.one_lt_top
    (fun _ _ => le_rfl)
  simpa only [mass, lintegral_one, Measure.restrict_apply_univ] using h

/-- Finite intersection sets suffice for the exact subdivision mass formula. -/
theorem mass_eq_sum_of_finite_intersections (A : PolygonalTrace E) (w : E → ℝ≥0∞)
    (hinter : ∀ i j, i ≠ j →
      ((segment ℝ (A.start i) (A.finish i)) ∩
        (segment ℝ (A.start j) (A.finish j))).Finite) :
    A.mass w = ∑ i, ∫⁻ x in segment ℝ (A.start i) (A.finish i),
      w x ∂(Measure.hausdorffMeasure 1) := by
  haveI : NullSingletonClass (Measure.hausdorffMeasure 1 : Measure E) :=
    Measure.nullSingletonClass_hausdorff E one_pos
  apply A.mass_eq_sum_of_aeDisjoint
  intro i j hij
  exact (hinter i j hij).measure_zero _

/-- A fixed polygonal network's mass is a measurable function of the sample. -/
theorem measurable_mass {Ω : Type*} [MeasurableSpace Ω] (A : PolygonalTrace E)
    {w : Ω → E → ℝ≥0∞} (hw : Measurable (Function.uncurry w)) :
    Measurable (fun ω => A.mass (w ω)) := by
  haveI : IsFiniteMeasure ((Measure.hausdorffMeasure 1).restrict A.trace) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using A.hausdorff_trace_lt_top⟩
  exact hw.lintegral_prod_right

/-- A multiplicative density change gives the same bound for literal union mass. -/
theorem mass_le_mul (A : PolygonalTrace E) {w w' : E → ℝ≥0∞} {c : ℝ≥0∞}
    (hc : c ≠ ⊤) (h : ∀ x ∈ A.trace, w' x ≤ c * w x) :
    A.mass w' ≤ c * A.mass w := by
  unfold mass
  calc
    _ ≤ ∫⁻ x in A.trace, c * w x ∂(Measure.hausdorffMeasure 1) :=
      setLIntegral_mono' A.measurableSet_trace h
    _ = _ := lintegral_const_mul' c _ hc

end PolygonalTrace

end PositiveQMetric

#print axioms PositiveQMetric.PolygonalTrace.mass_le_sum
#print axioms PositiveQMetric.PolygonalTrace.mass_lt_top_of_bound
#print axioms PositiveQMetric.PolygonalTrace.mass_ofReal_lt_top
#print axioms PositiveQMetric.PolygonalTrace.mass_eq_sum_of_aeDisjoint
