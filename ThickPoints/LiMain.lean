import ThickPoints.LiDefs
import ThickPoints.StatementBCheckPath
import PositiveQMetric.S04.Crossing

/-!
# L9: curves and piecewise `C¹` paths give the same distances

The equality for two points in an open set, or in a compact convex set, is `ST2.passageDist_eq_weightedDistanceIn` and `..._of_convex`. Here: the sign (`e^{(-ξ)f} = e^{ξ(-f)}`), the distance of two sets, and the crossings of a cubical shell.
The theorems before `main_L9` hold for every real `ξ`, and for all nonempty sets.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric
open HigherDimLQGMetric.DGZ (acrossDist lfppSetDist lsph)
open HigherDimLFPP.DGZ (cbox)
open scoped unitInterval NNReal ENNReal

namespace ThickPoints.Li

variable {d : ℕ}

/-- `e^{(-ξ) f} = e^{ξ (-f)}`. -/
theorem weightedDistanceIn_neg (ξ : ℝ) (f : Space d → ℝ) (U : Set (Space d)) (x y : Space d) :
    weightedDistanceIn (-ξ) f U x y = weightedDistanceIn ξ (fun z => -f z) U x y := by
  simp only [weightedDistanceIn, HigherDimLQGMetric.fieldDistIn, HigherDimLQGMetric.lfppLen, neg_mul, mul_neg]

/-- Two points in an open set. -/
theorem passageDist_points {f : Space d → ℝ} (hf : Continuous f) (ξ : ℝ) {U : Set (Space d)} (hU : IsOpen U) (x y : Space d) :
    passageDist ξ f (pathsBetween {x} {y} U) = weightedDistanceIn ξ (fun z => -f z) U x y := by
  rw [ST2.passageDist_eq_weightedDistanceIn hf ξ hU, weightedDistanceIn_neg]

/-- Two sets, in an open set `U`; with the value `∞` if no path exists. -/
theorem passageDist_sets_open {f : Space d → ℝ} (hf : Continuous f) (ξ : ℝ) {U : Set (Space d)} (hU : IsOpen U) (A B : Set (Space d)) :
    passageDist ξ f (pathsBetween A B U) = weightedSetDistanceIn ξ (fun z => -f z) U A B := by
  rw [ST2.passageDist_sets, weightedSetDistanceIn, iInf_prod, iInf_subtype']
  refine iInf_congr fun x => ?_
  rw [iInf_subtype']
  exact iInf_congr fun y => passageDist_points hf ξ hU x y

/-- Two sets, in a compact convex set `U`. -/
theorem passageDist_sets_convex {f : Space d → ℝ} (hf : Continuous f) (ξ : ℝ) {U : Set (Space d)} (hU : IsCompact U) (hc : Convex ℝ U) (A B : Set (Space d)) :
    passageDist ξ f (pathsBetween A B U) = weightedSetDistanceIn ξ (fun z => -f z) U A B := by
  rw [ST2.passageDist_sets, weightedSetDistanceIn, iInf_prod, iInf_subtype']
  refine iInf_congr fun x => ?_
  rw [iInf_subtype']
  exact iInf_congr fun y => by rw [ST2.passageDist_eq_weightedDistanceIn_of_convex hf ξ hU hc, weightedDistanceIn_neg]

/-- Two nonempty sets (not necessarily compact) in the whole space. -/
theorem passageDist_sets_univ {f : Space d → ℝ} (hf : Continuous f) (ξ : ℝ) {A B : Set (Space d)} (hA : A.Nonempty) (hB : B.Nonempty) :
    passageDist ξ f (pathsBetween A B univ) = ENNReal.ofReal (lfppSetDist ξ (fun z => -f z) univ A B) := by
  rw [passageDist_sets_open hf ξ isOpen_univ]
  exact weightedSetDistanceIn_eq_ofReal ξ hf.neg hA hB fun x _ y _ => HigherDimLQGMetric.DGZ.pcwJoined_univ x y

theorem convex_cbox (c : Space d) (r : ℝ) : Convex ℝ (cbox c r) := by
  have h : cbox c r = (fun z => -c + z) ⁻¹' (cube r : Set (Space d)) := by
    ext z
    simp only [cbox, cube, mem_preimage, mem_ofPred_eq, neg_add_eq_sub, PiLp.sub_apply]
  rw [h]
  exact (ST2.convex_cube r).translate_preimage_right (-c)

/-- The crossings of a cubical shell with any centre and radii `0 ≤ r < R`, by paths in the closed outer cube. -/
theorem passageDist_shell (hd : 0 < d) {f : Space d → ℝ} (hf : Continuous f) (ξ : ℝ) (c : Space d) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) :
    passageDist ξ f (pathsBetween (cbox c r) (lsph c R) (cbox c R)) = ENNReal.ofReal (acrossDist ξ (fun z => -f z) c R r) := by
  rw [passageDist_sets_convex hf ξ (NonposCharge.isCompact_cbox c R) (convex_cbox c R)]
  exact closed_crossing_eq_ofReal_acrossDist hd ξ hf.neg c hr hrR

/-- The same crossings by paths in the whole space. -/
theorem passageDist_shell_univ (hd : 0 < d) {f : Space d → ℝ} (hf : Continuous f) (ξ : ℝ) (c : Space d) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) :
    passageDist ξ f (pathsBetween (cbox c r) (lsph c R) univ) = ENNReal.ofReal (acrossDist ξ (fun z => -f z) c R r) := by
  rw [passageDist_sets_open hf ξ isOpen_univ]
  exact (closed_crossing_eq_unrestricted ξ hf.neg c hrR).symm.trans (closed_crossing_eq_ofReal_acrossDist hd ξ hf.neg c hr hrR)

/-- The crossings `𝒜`. -/
theorem passageDist_crossings (hd : 0 < d) {f : Space d → ℝ} (hf : Continuous f) (ξ : ℝ) :
    passageDist ξ f (crossings d) = ENNReal.ofReal (acrossDist ξ (fun z => -f z) 0 2 1) := by
  rw [ST2.crossings_eq, ST.frontier_cube two_pos, ST.cube_eq, ST.cube_eq, passageDist_shell hd hf ξ 0 zero_le_one one_lt_two]

/-- **L9.** -/
theorem main_L9 : StL9 := by
  intro d hd ξ f _ hf
  exact ⟨fun _ hU x y => passageDist_points hf ξ hU x y, passageDist_crossings hd hf ξ, fun _ _ _ _ hA hB => passageDist_sets_univ hf ξ hA hB⟩

end ThickPoints.Li
