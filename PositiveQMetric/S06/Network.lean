import PositiveQMetric.S06.NetworkMass
import PositiveQMetric.S06.SectionPenalty
import PositiveQMetric.Field.WhiteNoise
import HigherDimLFPP.Field.OscBlock
import Mathlib.Analysis.Convex.PathConnected

/-!
# Deterministic source target data and marked polygonal networks

SV-06.1–2 and definition (6.2), paper p. 25, text lines 1352–1370.
Targets are literal closed coordinate cubes, reusing `HigherDimLFPP.Osc.box`.
The ambient constraint is open and convex. The two target cubes may overlap.
The interval buffering is recorded at the deterministic-data level.
-/

noncomputable section

open Set MeasureTheory Topology

namespace PositiveQMetric

namespace PolygonalTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The one-edge presentation of a nondegenerate segment. -/
def single (a b : E) (hab : a ≠ b) : PolygonalTrace E where
  edgeCount := 1
  start := fun _ => a
  finish := fun _ => b
  nondegenerate := fun _ => hab

theorem trace_single (a b : E) (hab : a ≠ b) :
    (single a b hab).trace = segment ℝ a b := by
  simp only [trace, single, iUnion_const]

/-- Concatenate edge lists, retaining their exact geometric union. -/
def append (A B : PolygonalTrace E) : PolygonalTrace E where
  edgeCount := A.edgeCount + B.edgeCount
  start := Fin.addCases A.start B.start
  finish := Fin.addCases A.finish B.finish
  nondegenerate := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa only [Fin.addCases_left] using A.nondegenerate j
    · intro j
      simpa only [Fin.addCases_right] using B.nondegenerate j

theorem trace_append (A B : PolygonalTrace E) : (A.append B).trace = A.trace ∪ B.trace := by
  ext x
  simp only [trace, append, mem_iUnion, mem_union]
  constructor
  · rintro ⟨i, hi⟩
    refine Fin.addCases (fun j hj => Or.inl ⟨j, ?_⟩)
      (fun j hj => Or.inr ⟨j, ?_⟩) i hi
    · simpa only [Fin.addCases_left] using hj
    · simpa only [Fin.addCases_right] using hj
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact ⟨Fin.castAdd B.edgeCount i, by simpa using hi⟩
    · exact ⟨Fin.natAdd A.edgeCount i, by simpa using hi⟩

/-- Two connected finite polygonal traces in a convex open ambient region admit a
connected polygonal union with a connector. No target separation is needed. -/
theorem exists_connected_extension {U : Set E} (hU : Convex ℝ U)
    (A B : PolygonalTrace E) (hA : IsConnected A.trace) (hB : IsConnected B.trace)
    (hAU : A.trace ⊆ U) (hBU : B.trace ⊆ U) :
    ∃ G : PolygonalTrace E, IsConnected G.trace ∧ G.trace ⊆ U ∧
      A.trace ⊆ G.trace ∧ B.trace ⊆ G.trace := by
  classical
  obtain ⟨x, hx⟩ := hA.nonempty
  obtain ⟨y, hy⟩ := hB.nonempty
  by_cases hxy : x = y
  · refine ⟨A.append B, ?_, ?_, ?_, ?_⟩
    · rw [trace_append]
      exact hA.union ⟨x, hx, hxy ▸ hy⟩ hB
    · rw [trace_append]
      exact union_subset hAU hBU
    · rw [trace_append]; exact subset_union_left
    · rw [trace_append]; exact subset_union_right
  · let C := single x y hxy
    have hC : IsConnected C.trace := by
      rw [trace_single]
      exact (convex_segment x y).isConnected ⟨x, left_mem_segment ℝ x y⟩
    have hxC : x ∈ C.trace := by rw [trace_single]; exact left_mem_segment ℝ x y
    have hyC : y ∈ C.trace := by rw [trace_single]; exact right_mem_segment ℝ x y
    have hCU : C.trace ⊆ U := by
      rw [trace_single]
      exact hU.segment_subset (hAU hx) (hBU hy)
    refine ⟨(A.append C).append B, ?_, ?_, ?_, ?_⟩
    · simp only [trace_append]
      exact (hA.union ⟨x, hx, hxC⟩ hC).union ⟨y, Or.inr hyC, hy⟩ hB
    · simp only [trace_append]
      exact union_subset (union_subset hAU hCU) hBU
    · simp only [trace_append]
      exact subset_union_of_subset_left subset_union_left _
    · simp only [trace_append]; exact subset_union_right

end PolygonalTrace

/-- Fixed deterministic target geometry of §6, prior to imposing depth comparability.
The ambient domain is allowed to be any bounded open convex set, so applies in
particular to the source's ambient cube. -/
structure NetworkGeometry (d : ℕ) where
  ambient : Set (Space d)
  ambient_open : IsOpen ambient
  ambient_convex : Convex ℝ ambient
  ambient_bounded : Bornology.IsBounded ambient
  center : Fin 2 → Space d
  halfSide : Fin 2 → ℝ
  halfSide_pos : ∀ i, 0 < halfSide i
  target_subset : ∀ i, HigherDimLFPP.Osc.box (center i) (halfSide i) ⊆ ambient
  coordinate : Fin 2 → Fin d
  left : Fin 2 → ℝ
  right : Fin 2 → ℝ
  interval_pos : ∀ i, left i < right i
  left_buffer : ∀ i, |left i - center i (coordinate i)| ≤ halfSide i / 4
  right_buffer : ∀ i, |right i - center i (coordinate i)| ≤ halfSide i / 4

namespace NetworkGeometry

variable {d : ℕ} (T : NetworkGeometry d)

/-- The source's closed coordinate cube `Wᵢ`. -/
abbrev target (i : Fin 2) : Set (Space d) :=
  HigherDimLFPP.Osc.box (T.center i) (T.halfSide i)

/-- The designated coordinate projection. -/
def coord (i : Fin 2) (x : Space d) : ℝ := x (T.coordinate i)

theorem continuous_coord (i : Fin 2) : Continuous (T.coord i) :=
  PiLp.continuous_apply 2 _ (T.coordinate i)

theorem isCompact_target (i : Fin 2) : IsCompact (T.target i) :=
  HigherDimLFPP.Osc.isCompact_box _ _

theorem convex_target (i : Fin 2) : Convex ℝ (T.target i) := by
  intro x hx y hy u v hu hv huv
  intro j
  change |u * x j + v * y j - T.center i j| ≤ T.halfSide i
  calc
    _ = |u * (x j - T.center i j) + v * (y j - T.center i j)| := by
      congr 1
      calc
        _ = u * x j + v * y j - (u + v) * T.center i j := by rw [huv, one_mul]
        _ = _ := by ring
    _ ≤ |u * (x j - T.center i j)| + |v * (y j - T.center i j)| := abs_add_le _ _
    _ = u * |x j - T.center i j| + v * |y j - T.center i j| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
    _ ≤ u * T.halfSide i + v * T.halfSide i :=
      add_le_add (mul_le_mul_of_nonneg_left (hx j) hu)
        (mul_le_mul_of_nonneg_left (hy j) hv)
    _ = T.halfSide i := by rw [← add_mul, huv, one_mul]

/-- The center line at the designated coordinate level. -/
def coordinatePoint (i : Fin 2) (t : ℝ) : Space d :=
  T.center i + EuclideanSpace.single (T.coordinate i) (t - T.center i (T.coordinate i))

theorem coord_coordinatePoint (i : Fin 2) (t : ℝ) :
    T.coord i (T.coordinatePoint i t) = t := by
  simp [coord, coordinatePoint, PiLp.single_apply]

theorem coordinatePoint_mem_target (i : Fin 2) {t : ℝ}
    (ht : |t - T.center i (T.coordinate i)| ≤ T.halfSide i) :
    T.coordinatePoint i t ∈ T.target i := by
  classical
  intro j
  by_cases hj : j = T.coordinate i
  · subst j
    simpa [coordinatePoint, PiLp.single_apply] using ht
  · simp [coordinatePoint, PiLp.single_apply, hj, (T.halfSide_pos i).le]

theorem leftPoint_mem_target (i : Fin 2) :
    T.coordinatePoint i (T.left i) ∈ T.target i :=
  T.coordinatePoint_mem_target i ((T.left_buffer i).trans (by linarith [T.halfSide_pos i]))

theorem rightPoint_mem_target (i : Fin 2) :
    T.coordinatePoint i (T.right i) ∈ T.target i :=
  T.coordinatePoint_mem_target i ((T.right_buffer i).trans (by linarith [T.halfSide_pos i]))

theorem leftPoint_ne_rightPoint (i : Fin 2) :
    T.coordinatePoint i (T.left i) ≠ T.coordinatePoint i (T.right i) := by
  intro h
  have hcoord := congrArg (T.coord i) h
  simp only [coord_coordinatePoint] at hcoord
  exact (T.interval_pos i).ne hcoord

/-- A fixed deterministic straight mark in each target. -/
def straightMark (i : Fin 2) : PolygonalTrace (Space d) :=
  .single (T.coordinatePoint i (T.left i)) (T.coordinatePoint i (T.right i))
    (T.leftPoint_ne_rightPoint i)

theorem straightMark_connected (i : Fin 2) : IsConnected (T.straightMark i).trace := by
  rw [straightMark, PolygonalTrace.trace_single]
  exact (convex_segment _ _).isConnected ⟨_, left_mem_segment ℝ _ _⟩

theorem straightMark_subset_target (i : Fin 2) : (T.straightMark i).trace ⊆ T.target i := by
  rw [straightMark, PolygonalTrace.trace_single]
  exact (T.convex_target i).segment_subset (T.leftPoint_mem_target i) (T.rightPoint_mem_target i)

theorem straightMark_covers (i : Fin 2) :
    Icc (T.left i) (T.right i) ⊆ T.coord i '' (T.straightMark i).trace := by
  intro t ht
  let P : ℝ →ᵃ[ℝ] Space d := AffineMap.lineMap (T.coordinatePoint i (T.left i))
    (T.coordinatePoint i (T.right i))
  have hc : Continuous (fun s : ℝ => T.coord i (P s)) :=
    (T.continuous_coord i).comp AffineMap.lineMap_continuous
  have hends : (fun s : ℝ => T.coord i (P s)) 0 = T.left i ∧
      (fun s : ℝ => T.coord i (P s)) 1 = T.right i := by
    simp [P, coord_coordinatePoint]
  have ht' : t ∈ Icc (T.coord i (P 0)) (T.coord i (P 1)) := by
    simpa only [hends.1, hends.2] using ht
  obtain ⟨s, hs, hst⟩ := intermediate_value_Icc zero_le_one hc.continuousOn ht'
  refine ⟨P s, ?_, hst⟩
  rw [straightMark, PolygonalTrace.trace_single, segment_eq_image_lineMap]
  exact ⟨s, hs, rfl⟩

/-- The actual length-comparability constraints at depth `m`. -/
def ComparableAtDepth (m : ℕ) (cW CW cI CI : ℝ) : Prop :=
  ∀ i, cW * (2 : ℝ) ^ (-(m : ℝ)) ≤ 2 * T.halfSide i ∧
    2 * T.halfSide i ≤ CW * (2 : ℝ) ^ (-(m : ℝ)) ∧
    cI * (2 : ℝ) ^ (-(m : ℝ)) ≤ T.right i - T.left i ∧
    T.right i - T.left i ≤ CI * (2 : ℝ) ^ (-(m : ℝ))

end NetworkGeometry

/-- A source marked network has literal finite polygonal traces, including the two
connected target marks and exact interval coverage. -/
structure MarkedPolygonalNetwork {d : ℕ} (T : NetworkGeometry d) where
  graph : PolygonalTrace (Space d)
  graph_connected : IsConnected graph.trace
  graph_subset : graph.trace ⊆ T.ambient
  mark : Fin 2 → PolygonalTrace (Space d)
  mark_connected : ∀ i, IsConnected (mark i).trace
  mark_subset_graph : ∀ i, (mark i).trace ⊆ graph.trace
  mark_subset_target : ∀ i, (mark i).trace ⊆ T.target i
  covers : ∀ i, Icc (T.left i) (T.right i) ⊆ T.coord i '' (mark i).trace

/-- The network family in (6.2) is nonempty, proved from the actual source geometry. -/
theorem exists_markedPolygonalNetwork {d : ℕ} (T : NetworkGeometry d) :
    Nonempty (MarkedPolygonalNetwork T) := by
  obtain ⟨G, hconn, hGU, h0G, h1G⟩ := PolygonalTrace.exists_connected_extension
    T.ambient_convex (T.straightMark 0) (T.straightMark 1)
    (T.straightMark_connected 0) (T.straightMark_connected 1)
    ((T.straightMark_subset_target 0).trans (T.target_subset 0))
    ((T.straightMark_subset_target 1).trans (T.target_subset 1))
  exact ⟨{
    graph := G
    graph_connected := hconn
    graph_subset := hGU
    mark := T.straightMark
    mark_connected := T.straightMark_connected
    mark_subset_graph := by intro i; fin_cases i <;> assumption
    mark_subset_target := T.straightMark_subset_target
    covers := T.straightMark_covers }⟩

end PositiveQMetric

#print axioms PositiveQMetric.PolygonalTrace.exists_connected_extension
#print axioms PositiveQMetric.exists_markedPolygonalNetwork
