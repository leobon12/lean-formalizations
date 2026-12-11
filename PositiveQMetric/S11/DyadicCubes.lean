import PositiveQMetric.S12.RationalCube
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The cubes used in (12.3)

SV-11.6, paper text lines 2233–2242: the center is the coordinatewise
`2⁻ᵐ floor (2ᵐ x)` and the radius is `3 · 2⁻ᵐ`. All cubes are codes in
the existing `RationalCube` carrier. In particular they are coordinate
cubes, with the Euclidean norm used only in their diameter estimates.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric

namespace PositiveQMetric

/-- The rational dyadic mesh, written without negative natural exponents. -/
def boundaryDyadicMesh (m : ℕ) : ℚ := ((2 : ℚ) ^ m)⁻¹

theorem boundaryDyadicMesh_pos (m : ℕ) : 0 < boundaryDyadicMesh m := by
  unfold boundaryDyadicMesh
  positivity

@[simp] theorem boundaryDyadicMesh_cast (m : ℕ) :
    (boundaryDyadicMesh m : ℝ) = ((2 : ℝ) ^ m)⁻¹ := by
  simp [boundaryDyadicMesh]

theorem boundaryDyadicMesh_succ (m : ℕ) :
    boundaryDyadicMesh (m + 1) = boundaryDyadicMesh m / 2 := by
  simp [boundaryDyadicMesh, pow_succ, div_eq_mul_inv, mul_comm]

/-- The literal rational cube `Q_m(x)` of (12.3). -/
def boundaryDyadicCube {d : ℕ} (m : ℕ) (x : Space d) : RationalCube d :=
  (fun i => boundaryDyadicMesh m * (⌊(2 : ℝ) ^ m * x i⌋ : ℚ),
    ⟨3 * boundaryDyadicMesh m, mul_pos (by norm_num) (boundaryDyadicMesh_pos m)⟩)

theorem boundaryDyadicCube_center_error {d : ℕ} (m : ℕ) (x : Space d) (i : Fin d) :
    0 ≤ x i - HigherDimLFPP.ratPt (boundaryDyadicCube m x).1 i ∧
      x i - HigherDimLFPP.ratPt (boundaryDyadicCube m x).1 i <
        (boundaryDyadicMesh m : ℝ) := by
  have hpow : 0 < (2 : ℝ) ^ m := by positivity
  have hlo := Int.floor_le ((2 : ℝ) ^ m * x i)
  have hhi := Int.lt_floor_add_one ((2 : ℝ) ^ m * x i)
  change 0 ≤ x i - ↑(boundaryDyadicMesh m * (⌊(2 : ℝ) ^ m * x i⌋ : ℚ)) ∧
    x i - ↑(boundaryDyadicMesh m * (⌊(2 : ℝ) ^ m * x i⌋ : ℚ)) < (boundaryDyadicMesh m : ℝ)
  simp only [Rat.cast_mul, boundaryDyadicMesh_cast, Rat.cast_intCast]
  constructor
  · have h := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hpow.le)
    rw [inv_mul_cancel_left₀ hpow.ne'] at h
    linarith
  · have h := mul_lt_mul_of_pos_left hhi (inv_pos.mpr hpow)
    rw [inv_mul_cancel_left₀ hpow.ne', mul_add, mul_one] at h
    linarith

theorem boundaryDyadicCube_mem {d : ℕ} (m : ℕ) (x : Space d) :
    x ∈ (boundaryDyadicCube m x).openSet := by
  intro i
  have herr := boundaryDyadicCube_center_error m x i
  change |x i - HigherDimLFPP.ratPt (boundaryDyadicCube m x).1 i| <
    ((3 * boundaryDyadicMesh m : ℚ) : ℝ)
  rw [abs_of_nonneg herr.1, Rat.cast_mul, Rat.cast_ofNat]
  have hm : (0 : ℝ) < boundaryDyadicMesh m := by exact_mod_cast boundaryDyadicMesh_pos m
  linarith [herr.2]

/-- The stated clearance of at least two mesh widths about `x`. -/
theorem boundaryDyadicCube_clearance {d : ℕ} (m : ℕ) (x : Space d) :
    HigherDimLFPP.DGZ.obox x (2 * (boundaryDyadicMesh m : ℝ)) ⊆
      (boundaryDyadicCube m x).openSet := by
  intro y hy i
  have herr := boundaryDyadicCube_center_error m x i
  have hab := abs_add_le (y i - x i)
    (x i - HigherDimLFPP.ratPt (boundaryDyadicCube m x).1 i)
  rw [abs_of_nonneg herr.1] at hab
  change |y i - HigherDimLFPP.ratPt (boundaryDyadicCube m x).1 i| <
    ((3 * boundaryDyadicMesh m : ℚ) : ℝ)
  rw [Rat.cast_mul, Rat.cast_ofNat]
  have hsum : y i - x i + (x i - HigherDimLFPP.ratPt (boundaryDyadicCube m x).1 i) =
      y i - HigherDimLFPP.ratPt (boundaryDyadicCube m x).1 i := by ring
  rw [hsum] at hab
  linarith [hy i, herr.2]

/-- Strict nesting includes the closure of the finer cube. -/
theorem boundaryDyadicCube_closure_succ_subset {d : ℕ} (m : ℕ) (x : Space d) :
    closure (boundaryDyadicCube (m + 1) x).openSet ⊆
      (boundaryDyadicCube m x).openSet := by
  intro y hy i
  have hy' := (boundaryDyadicCube (m + 1) x).closure_subset_closedSet hy i
  have h0 := boundaryDyadicCube_center_error m x i
  have h1 := boundaryDyadicCube_center_error (m + 1) x i
  have hm : (0 : ℝ) < boundaryDyadicMesh m := by exact_mod_cast boundaryDyadicMesh_pos m
  have hmesh : (boundaryDyadicMesh (m + 1) : ℝ) = (boundaryDyadicMesh m : ℝ) / 2 := by
    exact_mod_cast boundaryDyadicMesh_succ m
  change |y i - HigherDimLFPP.ratPt (boundaryDyadicCube (m + 1) x).1 i| ≤
    ((3 * boundaryDyadicMesh (m + 1) : ℚ) : ℝ) at hy'
  rw [Rat.cast_mul, Rat.cast_ofNat, hmesh] at hy'
  rw [hmesh] at h1
  have hylo := (abs_le.mp hy').1
  have hyhi := (abs_le.mp hy').2
  change |y i - HigherDimLFPP.ratPt (boundaryDyadicCube m x).1 i| <
    ((3 * boundaryDyadicMesh m : ℚ) : ℝ)
  rw [Rat.cast_mul, Rat.cast_ofNat, abs_lt]
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]

/-- Every two points in the closed cube have the advertised Euclidean bound. -/
theorem boundaryDyadicCube_dist_le {d : ℕ} (m : ℕ) (x : Space d)
    {u v : Space d} (hu : u ∈ closure (boundaryDyadicCube m x).openSet)
    (hv : v ∈ closure (boundaryDyadicCube m x).openSet) :
    dist u v ≤ 6 * Real.sqrt d * (boundaryDyadicMesh m : ℝ) := by
  have hu' := (boundaryDyadicCube m x).closure_subset_closedSet hu
  have hv' := (boundaryDyadicCube m x).closure_subset_closedSet hv
  have h : ‖u - v‖ ≤ Real.sqrt d * (6 * (boundaryDyadicMesh m : ℝ)) :=
    HigherDimLQGMetric.DGZ.norm_sub_le_of_forall_abs_le (fun i => ?_)
  · rw [dist_eq_norm]
    exact h.trans_eq (by ring)
  · have ha := hu' i
    have hb := hv' i
    change |u i - HigherDimLFPP.ratPt (boundaryDyadicCube m x).1 i| ≤
      ((3 * boundaryDyadicMesh m : ℚ) : ℝ) at ha
    change |v i - HigherDimLFPP.ratPt (boundaryDyadicCube m x).1 i| ≤
      ((3 * boundaryDyadicMesh m : ℚ) : ℝ) at hb
    rw [Rat.cast_mul, Rat.cast_ofNat] at ha hb
    have hc := abs_sub_le (u i) (HigherDimLFPP.ratPt (boundaryDyadicCube m x).1 i) (v i)
    rw [abs_sub_comm (HigherDimLFPP.ratPt (boundaryDyadicCube m x).1 i) (v i)] at hc
    exact hc.trans (add_le_add ha hb) |>.trans_eq (by ring)

/-- The Euclidean diameter bound in SV-11.6. -/
theorem boundaryDyadicCube_diam_le {d : ℕ} (m : ℕ) (x : Space d) :
    Metric.diam (boundaryDyadicCube m x).openSet ≤
      6 * Real.sqrt d * (boundaryDyadicMesh m : ℝ) := by
  have hm : (0 : ℝ) ≤ boundaryDyadicMesh m := by
    exact_mod_cast (boundaryDyadicMesh_pos m).le
  apply Metric.diam_le_of_forall_dist_le (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg d)) hm)
  intro u hu v hv
  exact boundaryDyadicCube_dist_le m x (subset_closure hu) (subset_closure hv)

/-- The mesh tends to zero. -/
theorem boundaryDyadicMesh_tendsto_zero :
    Tendsto (fun m => (boundaryDyadicMesh m : ℝ)) atTop (𝓝 0) := by
  simpa only [boundaryDyadicMesh_cast, inv_pow] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num))

/-- The entire closed cube is within four mesh widths in each coordinate of x. -/
theorem boundaryDyadicCube_dist_center_le {d : ℕ} (m : ℕ) (x : Space d)
    {y : Space d} (hy : y ∈ closure (boundaryDyadicCube m x).openSet) :
    dist y x ≤ 4 * Real.sqrt d * (boundaryDyadicMesh m : ℝ) := by
  rw [dist_eq_norm]
  have h : ‖y - x‖ ≤ Real.sqrt d * (4 * (boundaryDyadicMesh m : ℝ)) := by
    apply HigherDimLQGMetric.DGZ.norm_sub_le_of_forall_abs_le
    intro i
    have h1 := (boundaryDyadicCube m x).closure_subset_closedSet hy i
    have h2 := boundaryDyadicCube_center_error m x i
    change |y i - HigherDimLFPP.ratPt (boundaryDyadicCube m x).1 i| ≤
      ((3 * boundaryDyadicMesh m : ℚ) : ℝ) at h1
    rw [Rat.cast_mul, Rat.cast_ofNat] at h1
    have h3 := abs_sub_le (y i) (HigherDimLFPP.ratPt (boundaryDyadicCube m x).1 i) (x i)
    rw [abs_sub_comm (HigherDimLFPP.ratPt (boundaryDyadicCube m x).1 i) (x i),
      abs_of_nonneg h2.1] at h3
    linarith [h2.2]
  exact h.trans_eq (by ring)

/-- The canonical cubes are eventually compactly contained in every neighborhood. -/
theorem boundaryDyadicCube_eventually_subset {d : ℕ} (x : Space d)
    {U : Set (Space d)} (hU : IsOpen U) (hx : x ∈ U) :
    ∀ᶠ m in atTop, closure (boundaryDyadicCube m x).openSet ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  have hlim : Tendsto (fun m => 4 * Real.sqrt d * (boundaryDyadicMesh m : ℝ))
      atTop (𝓝 0) := by
    simpa using boundaryDyadicMesh_tendsto_zero.const_mul (4 * Real.sqrt d)
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with m hm y hy
  exact hball ((boundaryDyadicCube_dist_center_le m x hy).trans_lt hm)

end PositiveQMetric

#print axioms PositiveQMetric.boundaryDyadicCube_closure_succ_subset
#print axioms PositiveQMetric.boundaryDyadicCube_diam_le
#print axioms PositiveQMetric.boundaryDyadicCube_eventually_subset
