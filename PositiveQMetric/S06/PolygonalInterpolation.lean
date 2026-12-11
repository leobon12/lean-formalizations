import HigherDimLQGMetric.Metric.Reparam
import HigherDimLQGMetric.Topology.NonSepCone
import PositiveQMetric.S06.NetworkMass
import PositiveQMetric.S06.SectionApproximation
import PositiveQMetric.S06.Network
import PositiveQMetric.S06.PolygonalPresentation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Order.Filter.ENNReal

/-!
# Weighted polygonal interpolation

SV-06.5, the rectifiable-competitor approximation in Lemma 6.1.
The cost on the right is the additive cost of the supplied old presentation.
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal
open HigherDimLQGMetric LQGMetric.MetricGeometry

namespace PositiveQMetric

section Straight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The length of a straight segment, with arbitrary increasing parameter bounds. -/
theorem curveLength_lineMap (x y : E) {a b : ℝ} (hab : a ≤ b) :
    curveLength (AffineMap.lineMap x y) a b =
      (nndist x y : ℝ≥0∞) * ENNReal.ofReal (b - a) := by
  apply le_antisymm
  · calc
      _ = eVariationOn ((AffineMap.lineMap x y) ∘ id) (Icc a b) := rfl
      _ ≤ (nndist x y : ℝ≥0∞) * eVariationOn id (Icc a b) :=
        (lipschitzWith_lineMap x y).lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ _ _)
      _ = _ := by rw [eVariationOn_id_Icc]
  · calc
      _ = edist (AffineMap.lineMap x y a) (AffineMap.lineMap x y b) := by
        have ht : (nndist a b : ℝ≥0∞) = ENNReal.ofReal (b - a) := by
          rw [← edist_nndist, edist_dist, Real.dist_eq,
            abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
        rw [edist_nndist, nndist_lineMap_lineMap, ENNReal.coe_mul, ht, mul_comm]
      _ ≤ _ := edist_le_curveLength _ hab

@[simp] theorem curveLength_lineMap_zero_one (x y : E) :
    curveLength (AffineMap.lineMap x y) 0 1 = edist x y := by
  rw [curveLength_lineMap x y zero_le_one]
  simpa only [sub_zero, ENNReal.ofReal_one, mul_one] using (edist_nndist x y).symm

/-- The existing weighted length on a straight segment is the usual weighted
line integral, including when its endpoints coincide. -/
theorem weightedLength_lineMap_eq_lintegral (x y : E) (w : E → ℝ)
    (hw : ContinuousOn w (segment ℝ x y)) :
    weightedLength w (AffineMap.lineMap x y) 0 1 =
      (nndist x y : ℝ≥0∞) *
        ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (w (AffineMap.lineMap x y t)) := by
  have hlen : ∀ u t : ℝ, 0 ≤ u → u ≤ t → t ≤ 1 →
      curveLength (AffineMap.lineMap x y) u t =
        ∫⁻ _τ in Icc u t, ENNReal.ofReal (dist x y) := by
    intro u t _ hut _
    rw [curveLength_lineMap x y hut, lintegral_const, Measure.restrict_apply_univ,
      Real.volume_Icc, ← edist_dist, edist_nndist]
  have hprofile : ContinuousOn (fun t : ℝ => w (AffineMap.lineMap x y t)) (Icc 0 1) :=
    hw.comp AffineMap.lineMap_continuous.continuousOn
      (fun _ ht => lineMap_mem_segment ℝ _ _ ht)
  rw [weightedLength_eq_lintegral_of_curveLength zero_le_one hlen
    (by rw [curveLength_lineMap_zero_one]; exact edist_ne_top _ _) hprofile]
  simp_rw [mul_comm _ (ENNReal.ofReal (dist x y))]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← edist_dist, edist_nndist]

/-- Straight-edge weighted path length agrees exactly with the literal
Hausdorff integral used in the network union mass. -/
theorem lintegral_hausdorff_segment_eq_weightedLength
    [MeasurableSpace E] [BorelSpace E] (x y : E) {w : E → ℝ}
    (hwm : Measurable w) (hw : ContinuousOn w (segment ℝ x y)) :
    (∫⁻ z in segment ℝ x y, ENNReal.ofReal (w z) ∂(Measure.hausdorffMeasure 1)) =
      weightedLength w (AffineMap.lineMap x y) 0 1 := by
  have hwm' : Measurable (fun z => ENNReal.ofReal (w z)) :=
    ENNReal.measurable_ofReal.comp hwm
  rw [lintegral_hausdorff_segment x y hwm',
    weightedLength_lineMap_eq_lintegral x y w hw]

/-- Only continuity on the segment is needed. The measurable extension in the
proof is used solely under the integral's segment restriction. -/
theorem lintegral_hausdorff_segment_eq_weightedLength_of_continuousOn
    [MeasurableSpace E] [BorelSpace E] (x y : E) {w : E → ℝ}
    (hw : ContinuousOn w (segment ℝ x y)) :
    (∫⁻ z in segment ℝ x y, ENNReal.ofReal (w z) ∂(Measure.hausdorffMeasure 1)) =
      weightedLength w (AffineMap.lineMap x y) 0 1 := by
  classical
  let S := segment ℝ x y
  have hS : MeasurableSet S := by
    change MeasurableSet (segment ℝ x y)
    rw [segment_eq_image_lineMap]
    exact (isCompact_Icc.image
      (show Continuous (AffineMap.lineMap x y : ℝ → E) from
        AffineMap.lineMap_continuous)).isClosed.measurableSet
  let v : E → ℝ := S.piecewise w (fun _ => 0)
  have hvw : EqOn v w S := fun z hz => Set.piecewise_eq_of_mem _ _ _ hz
  have hvm : Measurable v := hw.measurable_piecewise continuousOn_const hS
  calc
    _ = ∫⁻ z in S, ENNReal.ofReal (v z) ∂(Measure.hausdorffMeasure 1) :=
      setLIntegral_congr_fun hS (fun z hz => congrArg ENNReal.ofReal (hvw hz).symm)
    _ = weightedLength v (AffineMap.lineMap x y) 0 1 :=
      lintegral_hausdorff_segment_eq_weightedLength x y hvm (hw.congr hvw)
    _ = _ := weightedLength_congr_weight (fun t ht => hvw (lineMap_mem_segment ℝ x y ht))

end Straight

section Interpolation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The uniform-grid nodes used by the existing piecewise-linear interpolant. -/
def interpolationTime (N i : ℕ) : ℝ := (i : ℝ) / N

theorem interpolationTime_mono (N : ℕ) : Monotone (interpolationTime N) := by
  intro i j hij
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (Nat.cast_nonneg N)

theorem interpolationTime_mem {N i : ℕ} (hN : 0 < N) (hi : i ≤ N) :
    interpolationTime N i ∈ Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (Nat.cast_nonneg i) (Nat.cast_nonneg N), ?_⟩
  exact (div_le_one (Nat.cast_pos.mpr hN)).mpr (Nat.cast_le.mpr hi)

@[simp] theorem interpolationTime_zero (N : ℕ) : interpolationTime N 0 = 0 := by
  simp [interpolationTime]

@[simp] theorem interpolationTime_last {N : ℕ} (hN : 0 < N) :
    interpolationTime N N = 1 := by
  simp [interpolationTime, Nat.ne_of_gt hN]

/-- Straight interpolation through the old edge at the `N+1` uniform nodes.
The `N = 0` convention is avoided by using `n+1` intervals. -/
def polygonalInterpolation (P : ℝ → E) (n : ℕ) : ℝ → E :=
  HigherDimLQGMetric.Topology.pwLinear (n + 1)
    (fun i => P (interpolationTime (n + 1) i))

theorem continuous_polygonalInterpolation (P : ℝ → E) (n : ℕ) :
    Continuous (polygonalInterpolation P n) :=
  HigherDimLQGMetric.Topology.continuous_pwLinear _ _

/-- Each interpolation cell is the straight chord between its two old nodes. -/
theorem polygonalInterpolation_cell (P : ℝ → E) (n : ℕ) {i : ℕ} (hi : i < n + 1)
    {s : ℝ} (hs : s ∈ Icc (interpolationTime (n + 1) i)
      (interpolationTime (n + 1) (i + 1))) :
    polygonalInterpolation P n s =
      AffineMap.lineMap (P (interpolationTime (n + 1) i))
        (P (interpolationTime (n + 1) (i + 1))) (((n + 1 : ℕ) : ℝ) * s - i) := by
  have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have h0 : (i : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * s := by
    have h := (div_le_iff₀ hn).mp hs.1
    nlinarith
  have h1 : ((n + 1 : ℕ) : ℝ) * s ≤ (i : ℝ) + 1 := by
    have h := (le_div_iff₀ hn).mp hs.2
    simpa only [Nat.cast_add, Nat.cast_one, mul_comm] using h
  rw [polygonalInterpolation,
    HigherDimLQGMetric.Topology.pwLinear_eq _ hi h0 h1,
    AffineMap.lineMap_apply_module]

@[simp] theorem polygonalInterpolation_zero (P : ℝ → E) (n : ℕ) :
    polygonalInterpolation P n 0 = P 0 := by
  rw [polygonalInterpolation_cell P n (i := 0) (by omega)
    ⟨by simp, by simp [interpolationTime]; positivity⟩]
  simp

@[simp] theorem polygonalInterpolation_one (P : ℝ → E) (n : ℕ) :
    polygonalInterpolation P n 1 = P 1 := by
  rw [polygonalInterpolation_cell P n (i := n) (by omega)
    ⟨(interpolationTime_mem (by omega) (by omega)).2, by simp⟩]
  simp [interpolationTime, show (n : ℝ) + 1 - n = 1 by ring,
    ne_of_gt (show (0 : ℝ) < n + 1 by positivity)]

/-- All convex target constraints on an old edge survive interpolation. -/
theorem mapsTo_polygonalInterpolation (P : ℝ → E) (n : ℕ)
    {C : Set E} (hC : Convex ℝ C) (hP : MapsTo P (Icc 0 1) C) :
    MapsTo (polygonalInterpolation P n) (Icc 0 1) C := by
  intro s hs
  obtain ⟨i, hi, h0, h1⟩ := HigherDimLQGMetric.Topology.exists_cell_index
    (show 0 < n + 1 by omega) hs.1 hs.2
  have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  rw [polygonalInterpolation_cell P n hi
    ⟨(div_le_iff₀ hn).mpr (by nlinarith),
      (le_div_iff₀ hn).mpr (by
        simpa only [Nat.cast_add, Nat.cast_one, mul_comm] using h1)⟩,
    AffineMap.lineMap_apply_module]
  exact hC (hP (interpolationTime_mem (by omega) hi.le))
    (hP (interpolationTime_mem (by omega) hi))
    (by linarith) (by linarith) (by ring)

theorem interpolationTime_step {N : ℕ} (_hN : 0 < N) (i : ℕ) :
    interpolationTime N (i + 1) - interpolationTime N i = 1 / N := by
  simp only [interpolationTime, Nat.cast_add, Nat.cast_one]
  ring

theorem interpolationCell_subset {n i : ℕ} (hi : i < n + 1) :
    Icc (interpolationTime (n + 1) i) (interpolationTime (n + 1) (i + 1)) ⊆
      Icc (0 : ℝ) 1 :=
  Icc_subset_Icc (interpolationTime_mem (by omega) hi.le).1
    (interpolationTime_mem (by omega) hi).2

/-- A chord stays close to every old point of a small-diameter subarc. -/
theorem dist_polygonalInterpolation_lt (P : ℝ → E) (n : ℕ) {i : ℕ}
    (hi : i < n + 1) {r : ℝ} {s t : ℝ}
    (hs : s ∈ Icc (interpolationTime (n + 1) i)
      (interpolationTime (n + 1) (i + 1)))
    (_ht : t ∈ Icc (interpolationTime (n + 1) i)
      (interpolationTime (n + 1) (i + 1)))
    (hdiam : ∀ u ∈ Icc (interpolationTime (n + 1) i)
      (interpolationTime (n + 1) (i + 1)),
      dist (P u) (P t) < r) :
    dist (polygonalInterpolation P n s) (P t) < r := by
  have hab := interpolationTime_mono (n + 1) (Nat.le_succ i)
  have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have h0 := (div_le_iff₀ hn).mp hs.1
  have h1 := (le_div_iff₀ hn).mp hs.2
  norm_num only [Nat.cast_add, Nat.cast_one] at h0 h1 ⊢
  rw [polygonalInterpolation_cell P n hi hs, AffineMap.lineMap_apply_module]
  apply convex_ball (P t) r
    (hdiam _ ⟨le_rfl, hab⟩) (hdiam _ ⟨hab, le_rfl⟩)
  · norm_num only [Nat.cast_add, Nat.cast_one]
    nlinarith
  · norm_num only [Nat.cast_add, Nat.cast_one]
    nlinarith
  · ring

omit [NormedSpace ℝ E] in
/-- Fine uniform cells have small spatial diameter, uniformly in the cell. -/
theorem eventually_interpolationCell_diameter_lt {P : ℝ → E}
    (hP : ContinuousOn P (Icc 0 1)) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, ∀ i < n + 1,
      ∀ s ∈ Icc (interpolationTime (n + 1) i)
        (interpolationTime (n + 1) (i + 1)),
      ∀ t ∈ Icc (interpolationTime (n + 1) i)
        (interpolationTime (n + 1) (i + 1)), dist (P s) (P t) < r := by
  obtain ⟨δ, hδ, hδP⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hP) r hr
  have hmesh : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / (n + 1) < δ :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ))
  filter_upwards [hmesh] with n hn i hi s hs t ht
  apply hδP s (interpolationCell_subset hi hs) t (interpolationCell_subset hi ht)
  rw [Real.dist_eq, abs_lt]
  have hstep := interpolationTime_step (show 0 < n + 1 by omega) i
  norm_num only [Nat.cast_add, Nat.cast_one] at hstep
  constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]

/-- Straight interpolations converge uniformly to every continuous old edge. -/
theorem tendstoUniformlyOn_polygonalInterpolation {P : ℝ → E}
    (hP : ContinuousOn P (Icc 0 1)) :
    TendstoUniformlyOn (polygonalInterpolation P) P atTop (Icc 0 1) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro r hr
  filter_upwards [eventually_interpolationCell_diameter_lt hP hr] with n hn s hs
  obtain ⟨i, hi, h0, h1⟩ := HigherDimLQGMetric.Topology.exists_cell_index
    (show 0 < n + 1 by omega) hs.1 hs.2
  have hN : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hscell : s ∈ Icc (interpolationTime (n + 1) i)
      (interpolationTime (n + 1) (i + 1)) :=
    ⟨(div_le_iff₀ hN).mpr (by nlinarith), (le_div_iff₀ hN).mpr (by
      simpa only [Nat.cast_add, Nat.cast_one, mul_comm] using h1)⟩
  simpa only [dist_comm] using
    dist_polygonalInterpolation_lt P n hi hscell hscell (fun t ht => hn i hi t ht s hscell)

/-- The Euclidean length of each interpolated cell is the endpoint distance. -/
theorem curveLength_polygonalInterpolation_cell (P : ℝ → E) (n : ℕ)
    {i : ℕ} (hi : i < n + 1) :
    curveLength (polygonalInterpolation P n) (interpolationTime (n + 1) i)
      (interpolationTime (n + 1) (i + 1)) =
      edist (P (interpolationTime (n + 1) i))
        (P (interpolationTime (n + 1) (i + 1))) := by
  let Q : ℝ → E := AffineMap.lineMap (P (interpolationTime (n + 1) i))
    (P (interpolationTime (n + 1) (i + 1)))
  let φ : ℝ → ℝ := fun s => ((n + 1 : ℕ) : ℝ) * s - i
  have hφ0 : φ (interpolationTime (n + 1) i) = 0 := by
    dsimp [φ, interpolationTime]
    field_simp
    ring
  have hφ1 : φ (interpolationTime (n + 1) (i + 1)) = 1 := by
    dsimp [φ, interpolationTime]
    field_simp
    push_cast
    ring
  calc
    _ = curveLength (Q ∘ φ) (interpolationTime (n + 1) i)
        (interpolationTime (n + 1) (i + 1)) :=
      curveLength_congr (fun s hs => polygonalInterpolation_cell P n hi hs)
    _ = curveLength Q (φ (interpolationTime (n + 1) i))
        (φ (interpolationTime (n + 1) (i + 1))) :=
      curveLength_comp_of_continuousOn_monotoneOn Q
        (interpolationTime_mono _ (Nat.le_succ i))
        (by dsimp [φ]; fun_prop)
        (fun s _ t _ hst => sub_le_sub_right
          (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg _)) _)
    _ = _ := by rw [hφ0, hφ1]; exact curveLength_lineMap_zero_one _ _

omit [NormedSpace ℝ E] in
/-- Additivity of the existing weighted length along an increasing finite grid. -/
theorem sum_weightedLength_eq (w : E → ℝ) (P : ℝ → E) {u : ℕ → ℝ}
    (hu : Monotone u) (N : ℕ) :
    (∑ i ∈ Finset.range N, weightedLength w P (u i) (u (i + 1))) =
      weightedLength w P (u 0) (u N) := by
  induction N with
  | zero => simp [weightedLength_self]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    exact weightedLength_add (hu (Nat.zero_le N)) (hu (Nat.le_succ N))

/-- A cellwise weight comparison and the chord-versus-arc inequality control
the actual weighted length of the new chord. -/
theorem weightedLength_polygonalInterpolation_cell_le
    {w : E → ℝ} {P : ℝ → E}
    (hwP : ContinuousOn (fun t => w (P t)) (Icc 0 1))
    (n : ℕ) {i : ℕ} (hi : i < n + 1) {c : ℝ} (hc : 0 ≤ c)
    (hweight : ∀ s ∈ Icc (interpolationTime (n + 1) i)
      (interpolationTime (n + 1) (i + 1)),
      ∀ t ∈ Icc (interpolationTime (n + 1) i)
        (interpolationTime (n + 1) (i + 1)),
        w (polygonalInterpolation P n s) ≤ c * w (P t)) :
    weightedLength w (polygonalInterpolation P n) (interpolationTime (n + 1) i)
      (interpolationTime (n + 1) (i + 1)) ≤
      ENNReal.ofReal c * infAlong w P (interpolationTime (n + 1) i)
        (interpolationTime (n + 1) (i + 1)) *
        curveLength P (interpolationTime (n + 1) i)
          (interpolationTime (n + 1) (i + 1)) := by
  have hab := interpolationTime_mono (n + 1) (Nat.le_succ i)
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hab) (hwP.mono (interpolationCell_subset hi))
  have hinf : infAlong w P (interpolationTime (n + 1) i)
      (interpolationTime (n + 1) (i + 1)) = ENNReal.ofReal (w (P t)) :=
    le_antisymm (infAlong_le ht) (ofReal_le_infAlong hmin)
  calc
    _ ≤ ENNReal.ofReal (c * w (P t)) *
        curveLength (polygonalInterpolation P n) (interpolationTime (n + 1) i)
          (interpolationTime (n + 1) (i + 1)) :=
      weightedLength_le_ofReal_mul_curveLength (fun s hs => hweight s hs t ht)
    _ = ENNReal.ofReal c * infAlong w P (interpolationTime (n + 1) i)
        (interpolationTime (n + 1) (i + 1)) *
        edist (P (interpolationTime (n + 1) i))
          (P (interpolationTime (n + 1) (i + 1))) := by
      rw [ENNReal.ofReal_mul hc, hinf, curveLength_polygonalInterpolation_cell P n hi]
    _ ≤ _ := mul_le_mul' le_rfl (edist_le_curveLength P hab)

/-- Summing the chord estimates uses one old Darboux–Stieltjes partition sum,
so overlaps between distinct old curves introduce no equality assertion. -/
theorem weightedLength_polygonalInterpolation_le_of_cellwise
    {w : E → ℝ} {P : ℝ → E}
    (hwP : ContinuousOn (fun t => w (P t)) (Icc 0 1))
    (n : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (hweight : ∀ i < n + 1,
      ∀ s ∈ Icc (interpolationTime (n + 1) i)
        (interpolationTime (n + 1) (i + 1)),
      ∀ t ∈ Icc (interpolationTime (n + 1) i)
        (interpolationTime (n + 1) (i + 1)),
        w (polygonalInterpolation P n s) ≤ c * w (P t)) :
    weightedLength w (polygonalInterpolation P n) 0 1 ≤
      ENNReal.ofReal c * weightedLength w P 0 1 := by
  let p : IccPartition 0 1 :=
    ⟨n + 1, interpolationTime (n + 1),
      (interpolationTime_mono _).monotoneOn _, interpolationTime_zero _,
      interpolationTime_last (by omega)⟩
  calc
    _ = ∑ i ∈ Finset.range (n + 1), weightedLength w (polygonalInterpolation P n)
        (interpolationTime (n + 1) i) (interpolationTime (n + 1) (i + 1)) := by
      simpa using (sum_weightedLength_eq w (polygonalInterpolation P n)
        (interpolationTime_mono (n + 1)) (n + 1)).symm
    _ ≤ ∑ i ∈ Finset.range (n + 1), ENNReal.ofReal c *
        infAlong w P (interpolationTime (n + 1) i)
          (interpolationTime (n + 1) (i + 1)) *
        curveLength P (interpolationTime (n + 1) i)
          (interpolationTime (n + 1) (i + 1)) :=
      Finset.sum_le_sum fun i hi => weightedLength_polygonalInterpolation_cell_le
        hwP n (Finset.mem_range.mp hi) hc (hweight i (Finset.mem_range.mp hi))
    _ = ENNReal.ofReal c * p.sum (fun u v => infAlong w P u v * curveLength P u v) := by
      simp only [IccPartition.sum, p, Finset.mul_sum, mul_assoc]
    _ ≤ _ := mul_le_mul' le_rfl (le_partitionSup p)

/-- Positivity and continuity near the old compact curve imply the needed
cellwise multiplicative comparison for every sufficiently fine interpolation. -/
theorem eventually_weightedLength_polygonalInterpolation_le
    [ProperSpace E] {U : Set E} (hU : IsOpen U)
    {w : E → ℝ} (hw : ContinuousOn w U) (hwpos : ∀ x ∈ U, 0 < w x)
    {P : ℝ → E} (hP : ContinuousOn P (Icc 0 1))
    (hPU : MapsTo P (Icc 0 1) U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, weightedLength w (polygonalInterpolation P n) 0 1 ≤
      ENNReal.ofReal (1 + ε) * weightedLength w P 0 1 := by
  let K := P '' Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn hP
  have hKU : K ⊆ U := by
    rintro x ⟨t, ht, rfl⟩
    exact hPU ht
  obtain ⟨m, hm, hmK⟩ := hK.exists_forall_le' (hw.mono hKU)
    (fun x hx => hwpos x (hKU hx))
  obtain ⟨r, hr, hrU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨δ, hδ, hδw⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.cthickening.uniformContinuousOn_of_continuous (hw.mono hrU)) (ε * m)
    (mul_pos hε hm)
  filter_upwards [eventually_interpolationCell_diameter_lt hP (lt_min hr hδ)] with n hn
  apply weightedLength_polygonalInterpolation_le_of_cellwise (w := w) (P := P)
    (hw.comp hP hPU) n
    (by positivity)
  intro i hi s hs t ht
  have htK : P t ∈ K := ⟨t, interpolationCell_subset hi ht, rfl⟩
  have hclose := dist_polygonalInterpolation_lt P n hi hs ht
    (fun u hu => hn i hi u hu t ht)
  have hsC : polygonalInterpolation P n s ∈ Metric.cthickening r K :=
    Metric.mem_cthickening_of_dist_le _ _ r K htK
      (hclose.le.trans (min_le_left _ _))
  have htC : P t ∈ Metric.cthickening r K := Metric.self_subset_cthickening K htK
  have hdw := hδw _ hsC _ htC (hclose.trans_le (min_le_right _ _))
  rw [Real.dist_eq, abs_lt] at hdw
  have hmP := hmK (P t) htK
  nlinarith

private theorem limsup_le_of_eventually_factor {f : ℕ → ℝ≥0∞} {L : ℝ≥0∞}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, f n ≤ ENNReal.ofReal (1 + ε) * L) :
    limsup f atTop ≤ L := by
  have hfactor : Tendsto (fun k : ℕ => ENNReal.ofReal (1 + (1 : ℝ) / (k + 1)))
      atTop (𝓝 1) := by
    have hreal : Tendsto (fun k : ℕ => 1 + (1 : ℝ) / (k + 1)) atTop (𝓝 (1 : ℝ)) := by
      simpa only [add_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).add
        tendsto_one_div_add_atTop_nhds_zero_nat)
    simpa only [ENNReal.ofReal_one] using ENNReal.tendsto_ofReal hreal
  have hlim : Tendsto (fun k : ℕ => ENNReal.ofReal (1 + (1 : ℝ) / (k + 1)) * L)
      atTop (𝓝 L) := by
    simpa only [one_mul] using ENNReal.Tendsto.mul_const hfactor (Or.inl one_ne_zero)
  apply ge_of_tendsto hlim
  exact Filter.Eventually.of_forall fun k => limsup_le_of_le (by isBoundedDefault)
    (h (1 / (k + 1)) (by positivity))

/-- Weighted upper semicontinuity for the actual straight interpolations.
The open ambient set is used only for compact clearance of the old curve. -/
theorem limsup_weightedLength_polygonalInterpolation_le
    [ProperSpace E] {U : Set E} (hU : IsOpen U)
    {w : E → ℝ} (hw : ContinuousOn w U) (hwpos : ∀ x ∈ U, 0 < w x)
    {P : ℝ → E} (hP : ContinuousOn P (Icc 0 1))
    (hPU : MapsTo P (Icc 0 1) U) :
    limsup (fun n => weightedLength w (polygonalInterpolation P n) 0 1) atTop ≤
      weightedLength w P 0 1 :=
  limsup_le_of_eventually_factor fun _ hε =>
    eventually_weightedLength_polygonalInterpolation_le hU hw hwpos hP hPU hε

/-- SV-06.5's additive cost bound for a finite old edge presentation.
The theorem preserves infinite values as well as every finite rectifiable cost. -/
theorem limsup_sum_weightedLength_polygonalInterpolation_le
    [ProperSpace E] {ι : Type*} [Fintype ι]
    {U : Set E} (hU : IsOpen U)
    {w : E → ℝ} (hw : ContinuousOn w U) (hwpos : ∀ x ∈ U, 0 < w x)
    (P : ι → ℝ → E) (hP : ∀ e, ContinuousOn (P e) (Icc 0 1))
    (hPU : ∀ e, MapsTo (P e) (Icc 0 1) U) :
    limsup (fun n => ∑ e, weightedLength w (polygonalInterpolation (P e) n) 0 1)
      atTop ≤ ∑ e, weightedLength w (P e) 0 1 := by
  classical
  apply limsup_le_of_eventually_factor
  intro ε hε
  have heach : ∀ e, ∀ᶠ n in atTop,
      weightedLength w (polygonalInterpolation (P e) n) 0 1 ≤
        ENNReal.ofReal (1 + ε) * weightedLength w (P e) 0 1 :=
    fun e => eventually_weightedLength_polygonalInterpolation_le hU hw hwpos (hP e) (hPU e) hε
  filter_upwards [Filter.eventually_all.mpr heach] with n hn
  calc
    _ ≤ ∑ e, ENNReal.ofReal (1 + ε) * weightedLength w (P e) 0 1 :=
      Finset.sum_le_sum fun e _ => hn e
    _ = _ := (Finset.mul_sum _ _ _).symm

omit [NormedSpace ℝ E] in
/-- Weighted rectifiability for a positive continuous density on a compact
curve implies Euclidean rectifiability. -/
theorem curveLength_ne_top_of_weightedLength_ne_top
    {U : Set E} {w : E → ℝ} (hw : ContinuousOn w U)
    (hwpos : ∀ x ∈ U, 0 < w x) {P : ℝ → E}
    (hP : ContinuousOn P (Icc 0 1)) (hPU : MapsTo P (Icc 0 1) U)
    (hfin : weightedLength w P 0 1 ≠ ⊤) : curveLength P 0 1 ≠ ⊤ := by
  obtain ⟨m, hm, hmP⟩ := isCompact_Icc.exists_forall_le'
    (hw.comp hP hPU) (fun t ht => hwpos _ (hPU ht))
  intro htop
  exact hfin (weightedLength_eq_top hm zero_le_one hmP htop)

/-- Reparametrizing one interpolation cell gives its full straight segment. -/
theorem polygonalInterpolation_cell_image (P : ℝ → E) (n : ℕ)
    {i : ℕ} (hi : i < n + 1) :
    polygonalInterpolation P n ''
      Icc (interpolationTime (n + 1) i) (interpolationTime (n + 1) (i + 1)) =
      segment ℝ (P (interpolationTime (n + 1) i))
        (P (interpolationTime (n + 1) (i + 1))) := by
  let Q : ℝ → E := AffineMap.lineMap (P (interpolationTime (n + 1) i))
    (P (interpolationTime (n + 1) (i + 1)))
  let φ : ℝ → ℝ := fun s => ((n + 1 : ℕ) : ℝ) * s - i
  have hφ0 : φ (interpolationTime (n + 1) i) = 0 := by
    dsimp [φ, interpolationTime]
    field_simp
    ring
  have hφ1 : φ (interpolationTime (n + 1) (i + 1)) = 1 := by
    dsimp [φ, interpolationTime]
    field_simp
    push_cast
    ring
  have hφimage : φ '' Icc (interpolationTime (n + 1) i)
      (interpolationTime (n + 1) (i + 1)) = Icc 0 1 := by
    rw [(show Continuous φ by dsimp [φ]; fun_prop).continuousOn.image_Icc_of_monotoneOn
      (interpolationTime_mono _ (Nat.le_succ i))
      (fun s _ t _ hst => sub_le_sub_right
        (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg _)) _), hφ0, hφ1]
  calc
    _ = (Q ∘ φ) '' Icc (interpolationTime (n + 1) i)
        (interpolationTime (n + 1) (i + 1)) :=
      Set.image_congr (fun s hs => polygonalInterpolation_cell P n hi hs)
    _ = Q '' (φ '' Icc (interpolationTime (n + 1) i)
        (interpolationTime (n + 1) (i + 1))) := Set.image_comp _ _ _
    _ = _ := by rw [hφimage]; exact (segment_eq_image_lineMap ℝ _ _).symm

/-- The image is a finite union of actual straight segments. Consecutive
nodes may coincide; their zero Hausdorff mass is retained correctly. -/
theorem polygonalInterpolation_image (P : ℝ → E) (n : ℕ) :
    polygonalInterpolation P n '' Icc (0 : ℝ) 1 =
      ⋃ i : Fin (n + 1), segment ℝ (P (interpolationTime (n + 1) i))
        (P (interpolationTime (n + 1) (i + 1))) := by
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨i, hi, h0, h1⟩ := HigherDimLQGMetric.Topology.exists_cell_index
      (show 0 < n + 1 by omega) hs.1 hs.2
    apply mem_iUnion.mpr
    refine ⟨⟨i, hi⟩, ?_⟩
    rw [← polygonalInterpolation_cell_image P n hi]
    have hN : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    exact ⟨s, ⟨(div_le_iff₀ hN).mpr (by nlinarith), (le_div_iff₀ hN).mpr (by
      simpa only [Nat.cast_add, Nat.cast_one, mul_comm] using h1)⟩, rfl⟩
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    rw [← polygonalInterpolation_cell_image P n i.isLt] at hi
    obtain ⟨s, hs, rfl⟩ := hi
    exact ⟨s, interpolationCell_subset i.isLt hs, rfl⟩

theorem weightedLength_polygonalInterpolation_cell (w : E → ℝ) (P : ℝ → E)
    (n : ℕ) {i : ℕ} (hi : i < n + 1) :
    weightedLength w (polygonalInterpolation P n) (interpolationTime (n + 1) i)
      (interpolationTime (n + 1) (i + 1)) =
      weightedLength w (AffineMap.lineMap (P (interpolationTime (n + 1) i))
        (P (interpolationTime (n + 1) (i + 1)))) 0 1 := by
  let Q : ℝ → E := AffineMap.lineMap (P (interpolationTime (n + 1) i))
    (P (interpolationTime (n + 1) (i + 1)))
  let φ : ℝ → ℝ := fun s => ((n + 1 : ℕ) : ℝ) * s - i
  have hφ0 : φ (interpolationTime (n + 1) i) = 0 := by
    dsimp [φ, interpolationTime]
    field_simp
    ring
  have hφ1 : φ (interpolationTime (n + 1) (i + 1)) = 1 := by
    dsimp [φ, interpolationTime]
    field_simp
    push_cast
    ring
  calc
    _ = weightedLength w (Q ∘ φ) (interpolationTime (n + 1) i)
        (interpolationTime (n + 1) (i + 1)) :=
      weightedLength_congr (fun s hs => polygonalInterpolation_cell P n hi hs)
    _ = weightedLength w Q (φ (interpolationTime (n + 1) i))
        (φ (interpolationTime (n + 1) (i + 1))) :=
      weightedLength_comp_monotoneOn (interpolationTime_mono _ (Nat.le_succ i))
        (by dsimp [φ]; fun_prop)
        (fun s _ t _ hst => sub_le_sub_right
          (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg _)) _)
    _ = _ := by rw [hφ0, hφ1]

/-- The union mass of an interpolated edge is at most its traversal cost. -/
theorem lintegral_polygonalInterpolation_image_le
    [MeasurableSpace E] [BorelSpace E] {U : Set E} (hU : Convex ℝ U)
    {w : E → ℝ} (hw : ContinuousOn w U)
    (P : ℝ → E) (hPU : MapsTo P (Icc 0 1) U) (n : ℕ) :
    (∫⁻ x in polygonalInterpolation P n '' Icc (0 : ℝ) 1,
      ENNReal.ofReal (w x) ∂(Measure.hausdorffMeasure 1)) ≤
      weightedLength w (polygonalInterpolation P n) 0 1 := by
  rw [polygonalInterpolation_image]
  calc
    _ ≤ ∑ i : Fin (n + 1), ∫⁻ x in segment ℝ
        (P (interpolationTime (n + 1) i)) (P (interpolationTime (n + 1) (i + 1))),
        ENNReal.ofReal (w x) ∂(Measure.hausdorffMeasure 1) := by
      simpa only [tsum_fintype] using lintegral_iUnion_le
        (μ := Measure.hausdorffMeasure 1)
        (fun i : Fin (n + 1) => segment ℝ (P (interpolationTime (n + 1) i))
          (P (interpolationTime (n + 1) (i + 1)))) (fun x => ENNReal.ofReal (w x))
    _ = ∑ i : Fin (n + 1), weightedLength w (polygonalInterpolation P n)
        (interpolationTime (n + 1) i) (interpolationTime (n + 1) (i + 1)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [lintegral_hausdorff_segment_eq_weightedLength_of_continuousOn _ _
        (hw.mono (hU.segment_subset
          (hPU (interpolationTime_mem (by omega) i.isLt.le))
          (hPU (interpolationTime_mem (by omega) i.isLt)))),
        weightedLength_polygonalInterpolation_cell w P n i.isLt]
    _ = _ := by
      have hsum := sum_weightedLength_eq w (polygonalInterpolation P n)
        (interpolationTime_mono (n + 1)) (n + 1)
      rw [← Fin.sum_univ_eq_sum_range] at hsum
      simpa only [interpolationTime_zero,
        interpolationTime_last (N := n + 1) (Nat.succ_pos n)] using hsum

/-- SV-06.5: new Hausdorff union mass is bounded by the additive old
presentation cost in the upper limit. No equality for old overlaps is used. -/
theorem limsup_lintegral_polygonalPresentation_le
    [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι] {U : Set E} (hUo : IsOpen U) (hUc : Convex ℝ U)
    {w : E → ℝ} (hw : ContinuousOn w U)
    (hwpos : ∀ x ∈ U, 0 < w x)
    (P : ι → ℝ → E) (hP : ∀ e, ContinuousOn (P e) (Icc 0 1))
    (hPU : ∀ e, MapsTo (P e) (Icc 0 1) U) :
    limsup (fun n => ∫⁻ x in ⋃ e, polygonalInterpolation (P e) n '' Icc (0 : ℝ) 1,
      ENNReal.ofReal (w x) ∂(Measure.hausdorffMeasure 1)) atTop ≤
      ∑ e, weightedLength w (P e) 0 1 := by
  apply (limsup_le_limsup (Filter.Eventually.of_forall fun n => ?_)).trans
    (limsup_sum_weightedLength_polygonalInterpolation_le hUo hw hwpos P hP hPU)
  calc
    _ ≤ ∑ e, ∫⁻ x in polygonalInterpolation (P e) n '' Icc (0 : ℝ) 1,
        ENNReal.ofReal (w x) ∂(Measure.hausdorffMeasure 1) := by
      simpa only [tsum_fintype] using lintegral_iUnion_le
        (μ := Measure.hausdorffMeasure 1)
        (fun e => polygonalInterpolation (P e) n '' Icc (0 : ℝ) 1)
        (fun x => ENNReal.ofReal (w x))
    _ ≤ _ := Finset.sum_le_sum fun e _ =>
      lintegral_polygonalInterpolation_image_le hUc hw (P e) (hPU e) n

end Interpolation

section Subdivision

/-- Insert any finitely many prescribed parameters before interpolation.
This includes interior incidences and points at the marked endpoint levels. -/
theorem exists_partition_through (T : Finset ℝ)
    (hT : ∀ t ∈ T, t ∈ Icc (0 : ℝ) 1) :
    ∃ p : IccPartition 0 1, 0 < p.n ∧
      ∀ t ∈ T, ∃ i ≤ p.n, p.t i = t := by
  classical
  let S := insert (0 : ℝ) (insert 1 T)
  have h0 : (0 : ℝ) ∈ S := by simp [S]
  have h1 : (1 : ℝ) ∈ S := by simp [S]
  have hS : ∀ t ∈ S, t ∈ Icc (0 : ℝ) 1 := by
    intro t ht
    simp only [S, Finset.mem_insert] at ht
    rcases ht with rfl | rfl | ht
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact hT t ht
  have hcard : 1 < S.card := Finset.one_lt_card.mpr ⟨0, h0, 1, h1, zero_ne_one⟩
  let f : Fin S.card ↪o ℝ := S.orderEmbOfFin rfl
  have hfmem (i : Fin S.card) : f i ∈ S := S.orderEmbOfFin_mem rfl i
  have hfrange (t : ℝ) (ht : t ∈ S) : ∃ i : Fin S.card, f i = t := by
    have hr : t ∈ Set.range f := by
      rwa [Finset.range_orderEmbOfFin]
    exact hr
  have hf0 : f ⟨0, by omega⟩ = 0 := by
    obtain ⟨j, hj⟩ := hfrange 0 h0
    apply le_antisymm
    · rw [← hj]
      exact f.monotone (show (⟨0, by omega⟩ : Fin S.card) ≤ j from Nat.zero_le _)
    · exact (hS _ (hfmem _)).1
  have hflast : f ⟨S.card - 1, by omega⟩ = 1 := by
    obtain ⟨j, hj⟩ := hfrange 1 h1
    apply le_antisymm
    · exact (hS _ (hfmem _)).2
    · rw [← hj]
      exact f.monotone (show j ≤ ⟨S.card - 1, by omega⟩ from by
        change j.val ≤ S.card - 1
        omega)
  let p : IccPartition 0 1 :=
    { n := S.card - 1
      t := fun i => f ⟨min i (S.card - 1), by omega⟩
      mono := fun i _ j _ hij => f.monotone (min_le_min_right _ hij)
      zero := by simpa only [Nat.zero_min] using hf0
      last := by simpa only [min_self] using hflast }
  refine ⟨p, by dsimp [p]; omega, ?_⟩
  intro t ht
  obtain ⟨i, hi⟩ := hfrange t (by simp only [S, Finset.mem_insert]; exact Or.inr (Or.inr ht))
  refine ⟨i.val, by dsimp [p]; omega, ?_⟩
  change f ⟨min i.val (S.card - 1), _⟩ = t
  have hile : i.val ≤ S.card - 1 := by omega
  simpa only [min_eq_left hile] using hi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A source subarc, reparametrized onto the standard compact interval. -/
def partitionSubcurve {a b : ℝ} (P : ℝ → E) (p : IccPartition a b) (i : Fin p.n) : ℝ → E :=
  P ∘ AffineMap.lineMap (p.t i) (p.t (i + 1))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem mapsTo_partitionSubcurve {a b : ℝ} {U : Set E} (P : ℝ → E)
    (hPU : MapsTo P (Icc a b) U) (p : IccPartition a b) (i : Fin p.n) :
    MapsTo (partitionSubcurve P p i) (Icc 0 1) U := by
  intro s hs
  apply hPU
  have hcell := lineMap_mem_segment ℝ (p.t i) (p.t (i + 1)) hs
  rw [segment_eq_Icc (p.le_t (Nat.le_succ i) i.isLt)] at hcell
  exact Icc_subset_Icc (p.mem_Icc i.isLt.le).1 (p.mem_Icc i.isLt).2 hcell

omit [NormedSpace ℝ E] in
theorem continuousOn_partitionSubcurve {a b : ℝ} {P : ℝ → E}
    (hP : ContinuousOn P (Icc a b)) (p : IccPartition a b) (i : Fin p.n) :
    ContinuousOn (partitionSubcurve P p i) (Icc 0 1) :=
  hP.comp AffineMap.lineMap_continuous.continuousOn
    (mapsTo_partitionSubcurve id (mapsTo_id _) p i)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp] theorem partitionSubcurve_zero {a b : ℝ} (P : ℝ → E)
    (p : IccPartition a b) (i : Fin p.n) : partitionSubcurve P p i 0 = P (p.t i) := by
  simp [partitionSubcurve]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp] theorem partitionSubcurve_one {a b : ℝ} (P : ℝ → E)
    (p : IccPartition a b) (i : Fin p.n) : partitionSubcurve P p i 1 = P (p.t (i + 1)) := by
  simp [partitionSubcurve]

omit [NormedSpace ℝ E] in
/-- Subdivision costs sum to the exact old traversal cost. -/
theorem sum_weightedLength_partitionSubcurve {a b : ℝ} (w : E → ℝ)
    (P : ℝ → E) (p : IccPartition a b) :
    (∑ i : Fin p.n, weightedLength w (partitionSubcurve P p i) 0 1) =
      weightedLength w P a b := by
  have hcell (i : Fin p.n) : weightedLength w (partitionSubcurve P p i) 0 1 =
      weightedLength w P (p.t i) (p.t (i + 1)) := by
    have hmono : MonotoneOn (AffineMap.lineMap (p.t i) (p.t (i + 1))) (Icc (0 : ℝ) 1) := by
      intro s _ t _ hst
      rw [AffineMap.lineMap_apply, AffineMap.lineMap_apply]
      dsimp
      have hle := p.le_t (Nat.le_succ i) i.isLt
      nlinarith
    simpa only [partitionSubcurve, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] using
      (weightedLength_comp_monotoneOn (P := P) (w := w) zero_le_one
        AffineMap.lineMap_continuous.continuousOn hmono)
  simp_rw [hcell]
  have hmono : Monotone (fun i => p.t (min i p.n)) :=
    fun i j hij => p.le_t (min_le_min_right _ hij) (min_le_right _ _)
  have hs := sum_weightedLength_eq w P hmono p.n
  rw [← Fin.sum_univ_eq_sum_range] at hs
  calc
    _ = ∑ i : Fin p.n, weightedLength w P (p.t (min i.val p.n))
        (p.t (min (i.val + 1) p.n)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [min_eq_left i.isLt.le, min_eq_left i.isLt]
    _ = _ := by simpa only [Nat.zero_min, min_self, p.zero, p.last] using hs

theorem exists_partitionCell {a b t : ℝ} (p : IccPartition a b) (hp : 0 < p.n)
    (ht : t ∈ Icc a b) :
    ∃ i : Fin p.n, t ∈ Icc (p.t i) (p.t (i + 1)) := by
  by_cases htb : t = b
  · refine ⟨⟨p.n - 1, by omega⟩, ?_⟩
    have hn : p.n - 1 + 1 = p.n := by omega
    simp only [htb, hn, p.last]
    exact ⟨(p.mem_Icc (i := p.n - 1) (Nat.sub_le _ _)).2, le_rfl⟩
  · let j := Nat.findGreatest (fun i => p.t i ≤ t) p.n
    have hjle : j ≤ p.n := Nat.findGreatest_le _
    have hj : p.t j ≤ t := Nat.findGreatest_spec (P := fun i => p.t i ≤ t) (Nat.zero_le p.n)
      (by simpa only [p.zero] using ht.1)
    have hjlt : j < p.n := by
      by_contra hn
      have hjeq : j = p.n := by omega
      rw [hjeq, p.last] at hj
      exact htb (le_antisymm ht.2 hj)
    refine ⟨⟨j, hjlt⟩, hj, ?_⟩
    exact (lt_of_not_ge (Nat.findGreatest_is_greatest (P := fun i => p.t i ≤ t)
      (show j < j + 1 by omega) (show j + 1 ≤ p.n by omega))).le

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem partitionSubcurve_image {a b : ℝ} (P : ℝ → E)
    (p : IccPartition a b) (i : Fin p.n) :
    partitionSubcurve P p i '' Icc (0 : ℝ) 1 = P '' Icc (p.t i) (p.t (i + 1)) := by
  rw [partitionSubcurve, Set.image_comp, ← segment_eq_image_lineMap,
    segment_eq_Icc (p.le_t (Nat.le_succ i) i.isLt)]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Subdivision retains every old trace point, including every selected level witness. -/
theorem iUnion_partitionSubcurve_image {a b : ℝ} (P : ℝ → E)
    (p : IccPartition a b) (hp : 0 < p.n) :
    (⋃ i : Fin p.n, partitionSubcurve P p i '' Icc (0 : ℝ) 1) = P '' Icc a b := by
  simp_rw [partitionSubcurve_image]
  ext x
  constructor
  · rintro hx
    obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp hx
    exact ⟨t, Icc_subset_Icc (p.mem_Icc i.isLt.le).1 (p.mem_Icc i.isLt).2 ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨i, hi⟩ := exists_partitionCell p hp ht
    exact mem_iUnion.mpr ⟨i, t, hi, rfl⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem exists_partitionSubcurve_endpoint {a b t : ℝ} (P : ℝ → E)
    (p : IccPartition a b) (hp : 0 < p.n) {j : ℕ} (hj : j ≤ p.n) (ht : p.t j = t) :
    ∃ i : Fin p.n, ∃ s ∈ ({0, 1} : Set ℝ), partitionSubcurve P p i s = P t := by
  rcases lt_or_eq_of_le hj with hj | rfl
  · exact ⟨⟨j, hj⟩, 0, by simp, by simp [ht]⟩
  · refine ⟨⟨p.n - 1, by omega⟩, 1, by simp, ?_⟩
    have hn : p.n - 1 + 1 = p.n := by omega
    simp only [partitionSubcurve_one, hn, ht]

end Subdivision

section Incidence

variable {E : Type*}

/-- The actual endpoint incidence relation of a finite curve presentation. -/
def endpointIncidence {ι : Type*} (P : ι → ℝ → E) (e f : ι) : Prop :=
  ∃ s ∈ ({0, 1} : Set ℝ), ∃ t ∈ ({0, 1} : Set ℝ), P e s = P f t

theorem endpointIncidence_symm {ι : Type*} {P : ι → ℝ → E} {e f : ι}
    (h : endpointIncidence P e f) : endpointIncidence P f e := by
  obtain ⟨s, hs, t, ht, heq⟩ := h
  exact ⟨t, ht, s, hs, heq.symm⟩

theorem endpointIncidence_chain_symm {ι : Type*} {P : ι → ℝ → E} {e f : ι}
    (h : Relation.ReflTransGen (endpointIncidence P) e f) :
    Relation.ReflTransGen (endpointIncidence P) f e := by
  induction h with
  | refl => rfl
  | tail _ hjk ih =>
    exact (Relation.ReflTransGen.single (endpointIncidence_symm hjk)).trans ih

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem polygonalInterpolation_endpoint (P : ℝ → E) (n : ℕ) {s : ℝ}
    (hs : s ∈ ({0, 1} : Set ℝ)) : polygonalInterpolation P n s = P s := by
  simp only [mem_insert_iff, mem_singleton_iff] at hs
  rcases hs with rfl | rfl <;> simp

/-- Endpoint incidence, unlike arbitrary intersections of old arcs, is retained exactly. -/
theorem endpointIncidence_polygonalInterpolation {ι : Type*} {P : ι → ℝ → E}
    {e f : ι} (h : endpointIncidence P e f) (n : ℕ) :
    endpointIncidence (fun e => polygonalInterpolation (P e) n) e f := by
  obtain ⟨s, hs, t, ht, heq⟩ := h
  exact ⟨s, hs, t, ht, by
    change polygonalInterpolation (P e) n s = polygonalInterpolation (P f) n t
    rw [polygonalInterpolation_endpoint _ n hs, polygonalInterpolation_endpoint _ n ht, heq]⟩

/-- Interpolation preserves every connected endpoint-incidence presentation. -/
theorem isPreconnected_polygonalInterpolation_iUnion {ι : Type*}
    (P : ι → ℝ → E)
    (hinc : ∀ e f, Relation.ReflTransGen (endpointIncidence P) e f) (n : ℕ) :
    IsPreconnected (⋃ e, polygonalInterpolation (P e) n '' Icc (0 : ℝ) 1) := by
  apply IsPreconnected.iUnion_of_reflTransGen
  · intro e
    exact isPreconnected_Icc.image _ (continuous_polygonalInterpolation _ _).continuousOn
  · intro e f
    refine Relation.ReflTransGen.mono ?_ e f (hinc e f)
    intro i j hij
    obtain ⟨s, hs, t, ht, heq⟩ := endpointIncidence_polygonalInterpolation hij n
    have hunit {s : ℝ} (hs : s ∈ ({0, 1} : Set ℝ)) : s ∈ Icc (0 : ℝ) 1 := by
      simp only [mem_insert_iff, mem_singleton_iff] at hs
      rcases hs with rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
    exact ⟨_, ⟨s, hunit hs, rfl⟩, ⟨t, hunit ht, heq.symm⟩⟩

/-- Inserting finitely many vertices preserves the connected endpoint-incidence
graph. This is independent of any incidental crossings of the old curves. -/
theorem endpointConnected_partitionSubcurves {ι : Type*} (P : ι → ℝ → E)
    (p : ι → IccPartition 0 1) (hp : ∀ e, 0 < (p e).n)
    (hinc : ∀ e f, Relation.ReflTransGen (endpointIncidence P) e f) :
    ∀ e f : Σ i, Fin (p i).n,
      Relation.ReflTransGen
        (endpointIncidence (fun e : Σ i, Fin (p i).n => partitionSubcurve (P e.1) (p e.1) e.2))
        e f := by
  let Q : (Σ i, Fin (p i).n) → ℝ → E :=
    fun e => partitionSubcurve (P e.1) (p e.1) e.2
  let base (e : ι) : Σ i, Fin (p i).n := ⟨e, ⟨0, hp e⟩⟩
  have hpiece (e : ι) (i : Fin (p e).n) :
      Relation.ReflTransGen (endpointIncidence Q) (base e) ⟨e, i⟩ := by
    have hnat : ∀ j, ∀ hj : j < (p e).n,
        Relation.ReflTransGen (endpointIncidence Q) (base e) ⟨e, ⟨j, hj⟩⟩ := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j ih =>
        intro hj
        refine (ih (by omega)).tail ⟨1, by simp, 0, by simp, ?_⟩
        simp only [Q, partitionSubcurve_one, partitionSubcurve_zero]
    exact hnat i.val i.isLt
  have hend (e : ι) (s : ℝ) (hs : s ∈ ({0, 1} : Set ℝ)) :
      ∃ i : Fin (p e).n, ∃ t ∈ ({0, 1} : Set ℝ), Q ⟨e, i⟩ t = P e s := by
    simp only [mem_insert_iff, mem_singleton_iff] at hs
    rcases hs with rfl | rfl
    · exact exists_partitionSubcurve_endpoint (P e) (p e) (hp e)
        (Nat.zero_le _) (p e).zero
    · exact exists_partitionSubcurve_endpoint (P e) (p e) (hp e)
        le_rfl (p e).last
  have hedge {e f : ι} (hef : endpointIncidence P e f) :
      Relation.ReflTransGen (endpointIncidence Q) (base e) (base f) := by
    obtain ⟨s, hs, t, ht, heq⟩ := hef
    obtain ⟨i, u, hu, hi⟩ := hend e s hs
    obtain ⟨j, v, hv, hj⟩ := hend f t ht
    exact (hpiece e i).trans ((Relation.ReflTransGen.single
      ⟨u, hu, v, hv, hi.trans (heq.trans hj.symm)⟩).trans
        (endpointIncidence_chain_symm (hpiece f j)))
  have hbase (e f : ι) : Relation.ReflTransGen (endpointIncidence Q) (base e) (base f) := by
    have h := hinc e f
    induction h with
    | refl => rfl
    | tail _ hjk ih => exact ih.trans (hedge hjk)
  intro e f
  exact (endpointIncidence_chain_symm (hpiece e.1 e.2)).trans
    ((hbase e.1 f.1).trans (hpiece f.1 f.2))

/-- Connected marked presentations with retained endpoint-level witnesses still
cover the exact original interval after interpolation. -/
theorem polygonalInterpolation_covers_of_endpoint_levels {ι : Type*}
    (P : ι → ℝ → E)
    (hinc : ∀ e f, Relation.ReflTransGen (endpointIncidence P) e f)
    (coord : E → ℝ) (hcoord : Continuous coord) (a b : ℝ)
    (hleft : ∃ e, ∃ s ∈ ({0, 1} : Set ℝ), coord (P e s) = a)
    (hright : ∃ e, ∃ s ∈ ({0, 1} : Set ℝ), coord (P e s) = b) (n : ℕ) :
    Icc a b ⊆ coord '' (⋃ e, polygonalInterpolation (P e) n '' Icc (0 : ℝ) 1) := by
  apply ((isPreconnected_polygonalInterpolation_iUnion P hinc n).image coord
    hcoord.continuousOn).Icc_subset
  · obtain ⟨e, s, hs, heq⟩ := hleft
    refine ⟨P e s, mem_iUnion.mpr ⟨e, s, ?_, ?_⟩, heq⟩
    · simp only [mem_insert_iff, mem_singleton_iff] at hs
      rcases hs with rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
    · exact polygonalInterpolation_endpoint _ n hs
  · obtain ⟨e, s, hs, heq⟩ := hright
    refine ⟨P e s, mem_iUnion.mpr ⟨e, s, ?_, ?_⟩, heq⟩
    · simp only [mem_insert_iff, mem_singleton_iff] at hs
      rcases hs with rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
    · exact polygonalInterpolation_endpoint _ n hs

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem nontrivial_of_coordinate_coverage {A : Set E} (coord : E → ℝ)
    {a b : ℝ} (hab : a < b) (hcover : Icc a b ⊆ coord '' A) : A.Nontrivial := by
  obtain ⟨x, hx, hxa⟩ := hcover ⟨le_rfl, hab.le⟩
  obtain ⟨y, hy, hyb⟩ := hcover ⟨hab.le, le_rfl⟩
  refine ⟨x, hx, y, hy, ?_⟩
  intro hxy
  exact hab.ne (hxa.symm.trans ((congrArg coord hxy).trans hyb))

end Incidence

section CompactPenalties

variable {E : Type*}

theorem coordinate_image_subtype {K A : Set E} (hAK : A ⊆ K) (coord : E → ℝ) :
    (fun x : K => coord x) '' (Subtype.val ⁻¹' A) = coord '' A := by
  ext t
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.val, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hAK hx⟩, hx, rfl⟩

/-- The literal section penalty is unchanged by moving its trace into a common
compact subtype. This uses equality of its exact nonempty fibers. -/
theorem sectionPenalty_subtype {K A : Set E} (hAK : A ⊆ K) (coord Z : E → ℝ)
    (a b : ℝ) (hcover : Icc a b ⊆ coord '' A)
    (hcoverK : Icc a b ⊆ (fun x : K => coord x) '' (Subtype.val ⁻¹' A)) :
    sectionPenalty (Subtype.val ⁻¹' A) (fun x : K => coord x) (fun x : K => Z x)
      a b hcoverK = sectionPenalty A coord Z a b hcover := by
  unfold sectionPenalty
  congr 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  unfold sectionMinimum
  apply congrArg (sInf : Set ℝ → ℝ)
  ext z
  constructor
  · rintro ⟨x, ⟨hx, hxt⟩, rfl⟩
    exact ⟨x.val, ⟨hx, hxt⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hxt⟩, rfl⟩
    exact ⟨⟨x, hAK hx⟩, ⟨hx, hxt⟩, rfl⟩

/-- SV-06.4 in an ambient metric space, with its common compact working region
made explicit. The imported compact-carrier theorem supplies the entire analytic argument. -/
theorem limsup_sectionPenalty_le_of_common_compact
    [MetricSpace E] {ι : Type*} [Finite ι]
    {K A : Set E} {Ak : ℕ → Set E} (hK : IsCompact K)
    (hAK : A ⊆ K) (hAkK : ∀ n, Ak n ⊆ K)
    (edge : ι → Icc (0 : ℝ) 1 → E)
    (edgek : ℕ → ι → Icc (0 : ℝ) 1 → E)
    (hA : A = ⋃ i, range (edge i)) (hAk : ∀ n, Ak n = ⋃ i, range (edgek n i))
    (hcont : ∀ i, Continuous (edge i)) (hcontk : ∀ n i, Continuous (edgek n i))
    (hlim : ∀ i, TendstoUniformly (fun n => edgek n i) (edge i) atTop)
    (coord Z : E → ℝ) (hcoord : ContinuousOn coord K) (hZ : ContinuousOn Z K)
    (hZ0 : ∀ x ∈ K, 0 ≤ Z x)
    (a b : ℝ) (hab : a < b) (hcover : Icc a b ⊆ coord '' A)
    (hcoverk : ∀ n, Icc a b ⊆ coord '' Ak n) :
    limsup (fun n => sectionPenalty (Ak n) coord Z a b (hcoverk n)) atTop ≤
      sectionPenalty A coord Z a b hcover := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let edgeK (i : ι) (s : Icc (0 : ℝ) 1) : K := ⟨edge i s, hAK (by
    rw [hA]; exact mem_iUnion.mpr ⟨i, s, rfl⟩)⟩
  let edgekK (n : ℕ) (i : ι) (s : Icc (0 : ℝ) 1) : K := ⟨edgek n i s, hAkK n (by
    rw [hAk n]; exact mem_iUnion.mpr ⟨i, s, rfl⟩)⟩
  have htraceK : Subtype.val ⁻¹' A = ⋃ i, range (edgeK i) := by
    ext x
    simp only [mem_preimage, hA, mem_iUnion, mem_range]
    constructor
    · rintro ⟨i, s, hs⟩
      exact ⟨i, s, Subtype.ext hs⟩
    · rintro ⟨i, s, hs⟩
      exact ⟨i, s, congrArg Subtype.val hs⟩
  have htracekK (n) : Subtype.val ⁻¹' Ak n = ⋃ i, range (edgekK n i) := by
    ext x
    simp only [mem_preimage, hAk n, mem_iUnion, mem_range]
    constructor
    · rintro ⟨i, s, hs⟩
      exact ⟨i, s, Subtype.ext hs⟩
    · rintro ⟨i, s, hs⟩
      exact ⟨i, s, congrArg Subtype.val hs⟩
  have hcoverK : Icc a b ⊆ (fun x : K => coord x) '' (Subtype.val ⁻¹' A) := by
    rwa [coordinate_image_subtype hAK]
  have hcoverkK (n) : Icc a b ⊆ (fun x : K => coord x) '' (Subtype.val ⁻¹' Ak n) := by
    rw [coordinate_image_subtype (hAkK n)]
    exact hcoverk n
  have hlimK (i) : TendstoUniformly (fun n => edgekK n i) (edgeK i) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    exact (Metric.tendstoUniformly_iff.mp (hlim i) ε hε)
  have h := limsup_sectionPenalty_le edgeK edgekK htraceK htracekK
    (fun i => (hcont i).subtype_mk _) (fun n i => (hcontk n i).subtype_mk _) hlimK
    (fun x : K => coord x) (fun x : K => Z x)
    hcoord.domRestrict hZ.domRestrict (fun x => hZ0 x x.property)
    a b hab hcoverK hcoverkK
  simpa only [sectionPenalty_subtype hAK coord Z a b hcover hcoverK,
    sectionPenalty_subtype (hAkK _) coord Z a b (hcoverk _) (hcoverkK _)] using h

end CompactPenalties

/-- A source rectifiable network presentation. Connectivity is the actual
finite endpoint-incidence graph, so any required interior incidences have been
inserted as vertices. The marks may overlap and share edges. -/
structure RectifiableMarkedPresentation {d : ℕ} (T : NetworkGeometry d)
    (ι : Type*) [Fintype ι] where
  edge : ι → ℝ → Space d
  continuous_edge : ∀ e, ContinuousOn (edge e) (Icc 0 1)
  rectifiable_edge : ∀ e, curveLength (edge e) 0 1 ≠ ⊤
  edge_subset : ∀ e, MapsTo (edge e) (Icc 0 1) T.ambient
  endpoint_connected : ∀ e f, Relation.ReflTransGen (endpointIncidence edge) e f
  mark : Fin 2 → Finset ι
  mark_endpoint_connected : ∀ i,
    ∀ e f : {e // e ∈ mark i},
      Relation.ReflTransGen (endpointIncidence (fun e : {e // e ∈ mark i} => edge e)) e f
  mark_subset_target : ∀ i, ∀ e ∈ mark i, MapsTo (edge e) (Icc 0 1) (T.target i)
  covers : ∀ i, Icc (T.left i) (T.right i) ⊆
    T.coord i '' (⋃ e : {e // e ∈ mark i}, edge e '' Icc (0 : ℝ) 1)

namespace RectifiableMarkedPresentation

variable {d : ℕ} {T : NetworkGeometry d} {ι : Type*} [Fintype ι]

def trace (A : RectifiableMarkedPresentation T ι) : Set (Space d) :=
  ⋃ e, A.edge e '' Icc (0 : ℝ) 1

def markTrace (A : RectifiableMarkedPresentation T ι) (i : Fin 2) : Set (Space d) :=
  ⋃ e : {e // e ∈ A.mark i}, A.edge e '' Icc (0 : ℝ) 1

/-- The additive traversal cost; it deliberately retains the supplied old
edge multiplicities. -/
def cost (A : RectifiableMarkedPresentation T ι) (w : Space d → ℝ) : ℝ≥0∞ :=
  ∑ e, HigherDimLQGMetric.weightedLength w (A.edge e) 0 1

/-- Four original section witnesses determine finite subdivisions. Both marked
endpoint levels are then attained at endpoints of refined edges. -/
theorem exists_level_partitions (A : RectifiableMarkedPresentation T ι) :
    ∃ p : ι → IccPartition 0 1, (∀ e, 0 < (p e).n) ∧ ∀ i,
      (∃ e : {e // e ∈ A.mark i}, ∃ j : Fin (p e).n,
        ∃ s ∈ ({0, 1} : Set ℝ),
          T.coord i (partitionSubcurve (A.edge e) (p e) j s) = T.left i) ∧
      (∃ e : {e // e ∈ A.mark i}, ∃ j : Fin (p e).n,
        ∃ s ∈ ({0, 1} : Set ℝ),
          T.coord i (partitionSubcurve (A.edge e) (p e) j s) = T.right i) := by
  classical
  have hleft (i : Fin 2) : ∃ e : {e // e ∈ A.mark i}, ∃ t ∈ Icc (0 : ℝ) 1,
      T.coord i (A.edge e t) = T.left i := by
    obtain ⟨x, hx, hxlevel⟩ := A.covers i ⟨le_rfl, (T.interval_pos i).le⟩
    obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.mp hx
    exact ⟨e, t, ht, hxlevel⟩
  have hright (i : Fin 2) : ∃ e : {e // e ∈ A.mark i}, ∃ t ∈ Icc (0 : ℝ) 1,
      T.coord i (A.edge e t) = T.right i := by
    obtain ⟨x, hx, hxlevel⟩ := A.covers i ⟨(T.interval_pos i).le, le_rfl⟩
    obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.mp hx
    exact ⟨e, t, ht, hxlevel⟩
  choose eL tL htL hlevelL using hleft
  choose eR tR htR hlevelR using hright
  let S (e : ι) : Finset ℝ :=
    ((Finset.univ.filter fun i : Fin 2 => (eL i).val = e).image tL) ∪
    ((Finset.univ.filter fun i : Fin 2 => (eR i).val = e).image tR)
  have hS (e : ι) : ∀ t ∈ S e, t ∈ Icc (0 : ℝ) 1 := by
    intro t ht
    rcases Finset.mem_union.mp ht with ht | ht
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
      exact htL i
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
      exact htR i
  choose p hp hpres using (fun e => exists_partition_through (S e) (hS e))
  refine ⟨p, hp, ?_⟩
  intro i
  constructor
  · have htS : tL i ∈ S (eL i) := by
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨i, by simp, rfl⟩
    obtain ⟨k, hk, hkt⟩ := hpres (eL i) (tL i) htS
    obtain ⟨j, s, hs, heq⟩ := exists_partitionSubcurve_endpoint
      (A.edge (eL i)) (p (eL i)) (hp _) hk hkt
    exact ⟨eL i, j, s, hs, by rw [heq, hlevelL i]⟩
  · have htS : tR i ∈ S (eR i) := by
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨i, by simp, rfl⟩
    obtain ⟨k, hk, hkt⟩ := hpres (eR i) (tR i) htS
    obtain ⟨j, s, hs, heq⟩ := exists_partitionSubcurve_endpoint
      (A.edge (eR i)) (p (eR i)) (hp _) hk hkt
    exact ⟨eR i, j, s, hs, by rw [heq, hlevelR i]⟩

end RectifiableMarkedPresentation

/-- Build the actual source network from interpolated finite edge families,
retaining all marks and exact endpoint-level witnesses. -/
theorem exists_markedNetwork_interpolation
    {d : ℕ} (T : NetworkGeometry d) {κ : Type*} [Fintype κ]
    (Q : κ → ℝ → Space d) (hQU : ∀ e, MapsTo (Q e) (Icc 0 1) T.ambient)
    (hinc : ∀ e f, Relation.ReflTransGen (endpointIncidence Q) e f)
    {μ : Fin 2 → Type*} [∀ i, Fintype (μ i)] (m : ∀ i, μ i → κ)
    (hminc : ∀ i, ∀ e f : μ i,
      Relation.ReflTransGen (endpointIncidence (fun e => Q (m i e))) e f)
    (hmT : ∀ i e, MapsTo (Q (m i e)) (Icc 0 1) (T.target i))
    (hleft : ∀ i, ∃ e : μ i, ∃ s ∈ ({0, 1} : Set ℝ), T.coord i (Q (m i e) s) = T.left i)
    (hright : ∀ i, ∃ e : μ i, ∃ s ∈ ({0, 1} : Set ℝ), T.coord i (Q (m i e) s) = T.right i)
    (n : ℕ) :
    ∃ G : MarkedPolygonalNetwork T,
      G.graph.trace = ⋃ e, polygonalInterpolation (Q e) n '' Icc (0 : ℝ) 1 ∧
      ∀ i, (G.mark i).trace =
        ⋃ e : μ i, polygonalInterpolation (Q (m i e)) n '' Icc (0 : ℝ) 1 := by
  classical
  let B := ⋃ e, polygonalInterpolation (Q e) n '' Icc (0 : ℝ) 1
  let M (i : Fin 2) := ⋃ e : μ i, polygonalInterpolation (Q (m i e)) n '' Icc (0 : ℝ) 1
  have hMB (i) : M i ⊆ B := by
    intro x hx
    obtain ⟨e, he⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨m i e, he⟩
  have hMcov (i) : Icc (T.left i) (T.right i) ⊆ T.coord i '' M i :=
    polygonalInterpolation_covers_of_endpoint_levels _ (hminc i)
      (T.coord i) (T.continuous_coord i) _ _ (hleft i) (hright i) n
  have hMnontriv (i) : (M i).Nontrivial :=
    nontrivial_of_coordinate_coverage _ (T.interval_pos i) (hMcov i)
  have hMconn (i) : IsConnected (M i) :=
    ⟨(hMnontriv i).nonempty, isPreconnected_polygonalInterpolation_iUnion _ (hminc i) n⟩
  have hBnontriv : B.Nontrivial := (hMnontriv 0).mono (hMB 0)
  have hBconn : IsConnected B :=
    ⟨hBnontriv.nonempty, isPreconnected_polygonalInterpolation_iUnion Q hinc n⟩
  let a (e : κ × Fin (n + 1)) := Q e.1 (interpolationTime (n + 1) e.2)
  let b (e : κ × Fin (n + 1)) := Q e.1 (interpolationTime (n + 1) (e.2 + 1))
  have hBseg : B = ⋃ e : κ × Fin (n + 1), segment ℝ (a e) (b e) := by
    simp only [B, polygonalInterpolation_image, a, b]
    ext x
    simp only [mem_iUnion, Prod.exists]
  obtain ⟨graph, hgraph⟩ := exists_polygonalTrace_eq_iUnion_segment_of_nontrivial a b
    (hBseg ▸ hBconn) (hBseg ▸ hBnontriv)
  have hgraphB : graph.trace = B := hgraph.trans hBseg.symm
  have hmark (i : Fin 2) : ∃ A : PolygonalTrace (Space d), A.trace = M i := by
    let a (e : μ i × Fin (n + 1)) := Q (m i e.1) (interpolationTime (n + 1) e.2)
    let b (e : μ i × Fin (n + 1)) := Q (m i e.1) (interpolationTime (n + 1) (e.2 + 1))
    have hMseg : M i = ⋃ e : μ i × Fin (n + 1), segment ℝ (a e) (b e) := by
      simp only [M, polygonalInterpolation_image, a, b]
      ext x
      simp only [mem_iUnion, Prod.exists]
    obtain ⟨A, hA⟩ := exists_polygonalTrace_eq_iUnion_segment_of_nontrivial a b
      (hMseg ▸ hMconn i) (hMseg ▸ hMnontriv i)
    exact ⟨A, hA.trans hMseg.symm⟩
  choose mark hmark using hmark
  have hBU : B ⊆ T.ambient := by
    rintro x hx
    obtain ⟨e, s, hs, rfl⟩ := mem_iUnion.mp hx
    exact mapsTo_polygonalInterpolation (Q e) n T.ambient_convex (hQU e) hs
  have hMT (i) : M i ⊆ T.target i := by
    rintro x hx
    obtain ⟨e, s, hs, rfl⟩ := mem_iUnion.mp hx
    exact mapsTo_polygonalInterpolation (Q (m i e)) n (T.convex_target i) (hmT i e) hs
  exact ⟨{
    graph := graph
    graph_connected := hgraphB.symm ▸ hBconn
    graph_subset := hgraphB ▸ hBU
    mark := mark
    mark_connected := fun i => (hmark i).symm ▸ hMconn i
    mark_subset_graph := fun i => by rw [hmark i, hgraphB]; exact hMB i
    mark_subset_target := fun i => (hmark i) ▸ hMT i
    covers := fun i => (hmark i) ▸ hMcov i }, hgraphB, hmark⟩

theorem range_Icc_restrict {E : Type*} (P : ℝ → E) (a b : ℝ) :
    range (fun t : Icc a b => P t) = P '' Icc a b := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, t.property, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, rfl⟩

namespace RectifiableMarkedPresentation

variable {d : ℕ} {T : NetworkGeometry d} {ι : Type*} [Fintype ι]

/-- SV-06.5 in full: one geometric sequence of actual source networks preserves
all constraints and has both weighted-mass and section-penalty upper limits.
The sequence is chosen before the density and barriers. -/
theorem exists_polygonal_approximation (A : RectifiableMarkedPresentation T ι) :
    ∃ p : ι → IccPartition 0 1, (∀ e, 0 < (p e).n) ∧
    ∃ G : ℕ → MarkedPolygonalNetwork T,
      (∀ n, (G n).graph.trace =
        ⋃ e : Σ i, Fin (p i).n,
          polygonalInterpolation (partitionSubcurve (A.edge e.1) (p e.1) e.2) n '' Icc (0 : ℝ) 1) ∧
      (∀ n i, ((G n).mark i).trace =
        ⋃ e : Σ j : {e // e ∈ A.mark i}, Fin (p j).n,
          polygonalInterpolation (partitionSubcurve (A.edge e.1) (p e.1) e.2) n '' Icc (0 : ℝ) 1) ∧
      (∀ e : Σ i, Fin (p i).n,
        TendstoUniformlyOn
          (polygonalInterpolation (partitionSubcurve (A.edge e.1) (p e.1) e.2))
          (partitionSubcurve (A.edge e.1) (p e.1) e.2) atTop (Icc 0 1)) ∧
      (∀ w : Space d → ℝ, ContinuousOn w (closure T.ambient) →
        (∀ x ∈ T.ambient, 0 < w x) →
        limsup (fun n => (G n).graph.mass (fun x => ENNReal.ofReal (w x))) atTop ≤ A.cost w) ∧
      (∀ (i : Fin 2) (Z : Space d → ℝ), ContinuousOn Z (closure T.ambient) →
        (∀ x ∈ closure T.ambient, 0 ≤ Z x) →
        limsup (fun n => sectionPenalty ((G n).mark i).trace (T.coord i) Z
          (T.left i) (T.right i) ((G n).covers i)) atTop ≤
          sectionPenalty (A.markTrace i) (T.coord i) Z
            (T.left i) (T.right i) (A.covers i)) := by
  classical
  obtain ⟨p, hp, hlevel⟩ := A.exists_level_partitions
  let κ := Σ i, Fin (p i).n
  let Q : κ → ℝ → Space d := fun e => partitionSubcurve (A.edge e.1) (p e.1) e.2
  let μ (i : Fin 2) := Σ j : {e // e ∈ A.mark i}, Fin (p j).n
  let m (i : Fin 2) (e : μ i) : κ := ⟨e.1.val, e.2⟩
  have hQcont (e : κ) : ContinuousOn (Q e) (Icc 0 1) :=
    continuousOn_partitionSubcurve (A.continuous_edge e.1) (p e.1) e.2
  have hQU (e : κ) : MapsTo (Q e) (Icc 0 1) T.ambient :=
    mapsTo_partitionSubcurve _ (A.edge_subset e.1) (p e.1) e.2
  have hinc := endpointConnected_partitionSubcurves A.edge p hp A.endpoint_connected
  have hminc (i) : ∀ e f : μ i,
      Relation.ReflTransGen (endpointIncidence (fun e => Q (m i e))) e f :=
    endpointConnected_partitionSubcurves (fun e : {e // e ∈ A.mark i} => A.edge e)
      (fun e => p e) (fun e => hp e) (A.mark_endpoint_connected i)
  have hmT (i) (e : μ i) : MapsTo (Q (m i e)) (Icc 0 1) (T.target i) :=
    mapsTo_partitionSubcurve _ (A.mark_subset_target i e.1 e.1.property) (p e.1) e.2
  have hleft (i) : ∃ e : μ i, ∃ s ∈ ({0, 1} : Set ℝ),
      T.coord i (Q (m i e) s) = T.left i := by
    obtain ⟨e, j, s, hs, heq⟩ := (hlevel i).1
    exact ⟨⟨e, j⟩, s, hs, heq⟩
  have hright (i) : ∃ e : μ i, ∃ s ∈ ({0, 1} : Set ℝ),
      T.coord i (Q (m i e) s) = T.right i := by
    obtain ⟨e, j, s, hs, heq⟩ := (hlevel i).2
    exact ⟨⟨e, j⟩, s, hs, heq⟩
  choose G hGgraph hGmark using
    (fun n => exists_markedNetwork_interpolation T Q hQU hinc m hminc hmT hleft hright n)
  have holdMark (i) : A.markTrace i = ⋃ e : μ i, Q (m i e) '' Icc (0 : ℝ) 1 := by
    change (⋃ e : {e // e ∈ A.mark i}, A.edge e '' Icc (0 : ℝ) 1) =
      ⋃ e : Σ j : {e // e ∈ A.mark i}, Fin (p j).n,
        partitionSubcurve (A.edge e.1) (p e.1) e.2 '' Icc (0 : ℝ) 1
    rw [Set.iUnion_sigma]
    exact iUnion_congr fun e => (iUnion_partitionSubcurve_image (A.edge e) (p e) (hp e)).symm
  have hcost (w : Space d → ℝ) :
      (∑ e : κ, HigherDimLQGMetric.weightedLength w (Q e) 0 1) = A.cost w := by
    change (∑ e : Σ i, Fin (p i).n,
      HigherDimLQGMetric.weightedLength w (partitionSubcurve (A.edge e.1) (p e.1) e.2) 0 1) = _
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun e _ => sum_weightedLength_partitionSubcurve w (A.edge e) (p e)
  refine ⟨p, hp, G, hGgraph, hGmark, (fun e => tendstoUniformlyOn_polygonalInterpolation
    (hQcont e)), ?_, ?_⟩
  · intro w hw hwpos
    have hmass := limsup_lintegral_polygonalPresentation_le
      T.ambient_open T.ambient_convex (hw.mono subset_closure) hwpos Q hQcont hQU
    rw [hcost w] at hmass
    simpa only [PolygonalTrace.mass, hGgraph] using hmass
  · intro i Z hZ hZ0
    have hAK : A.markTrace i ⊆ closure T.ambient := by
      intro x hx
      obtain ⟨e, s, hs, rfl⟩ := mem_iUnion.mp hx
      exact subset_closure (A.edge_subset e hs)
    have hAkK (n) : ((G n).mark i).trace ⊆ closure T.ambient :=
      fun _ hx => subset_closure (T.target_subset i ((G n).mark_subset_target i hx))
    have hA : A.markTrace i = ⋃ e : μ i,
        range (fun s : Icc (0 : ℝ) 1 => Q (m i e) s) := by
      rw [holdMark i]
      simp only [range_Icc_restrict]
    have hAk (n) : ((G n).mark i).trace = ⋃ e : μ i,
        range (fun s : Icc (0 : ℝ) 1 => polygonalInterpolation (Q (m i e)) n s) := by
      rw [hGmark n i]
      simp only [range_Icc_restrict]
    apply limsup_sectionPenalty_le_of_common_compact
      T.ambient_bounded.isCompact_closure hAK hAkK
      (fun e : μ i => fun s : Icc (0 : ℝ) 1 => Q (m i e) s)
      (fun n e s => polygonalInterpolation (Q (m i e)) n s) hA hAk
      (fun e => (hQcont (m i e)).comp_continuous continuous_subtype_val fun s => s.property)
      (fun n e => (continuous_polygonalInterpolation _ n).comp continuous_subtype_val)
      (fun e => tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp
        (tendstoUniformlyOn_polygonalInterpolation (hQcont (m i e))))
      (T.coord i) Z (T.continuous_coord i).continuousOn hZ hZ0
      (T.left i) (T.right i) (T.interval_pos i) (A.covers i) (fun n => (G n).covers i)

end RectifiableMarkedPresentation

end PositiveQMetric
