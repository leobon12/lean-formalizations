import PositiveQMetric.S10.B_Inputs
import HigherDimLFPP.Paths.Measurable
import HigherDimLQGMetric.Weak.DetLFPP

/-!
# SV-10.16, deterministic part: countable polygonal tests for arbitrary arms

Blueprint SV-10.16, paragraph "Proof of a countable event"; paper Proposition 11.2, proof,
text lines 2141–2143 ("at fixed cutoff, all paths can be approximated by a countable polygonal
family"), PDF p. 40. Fixed continuous field `φ`, open buffer `V`.

* `s10b_local_segment_bound`: on a compact subset of the open buffer, nearby points are joined
  in `V` at cost at most a fixed constant times their Euclidean distance (straight segments in a
  compact thickening, positive bounded density).
* `s10b_arm_test_approx`: every piecewise `C¹` path in `V` from `x` to `y` is approximated, from
  above in LFPP length up to any `η>0`, by a rational polygon `ratPoly x' y' q` whose endpoints
  are taken from prescribed sets accumulating at `x` and `y` (the countable dense subsets of the
  boundary components) and whose image lies in `V` **and** within `κ` of the original image.
  This is the countable test family of the blueprint: "endpoint patches form a countable
  shrinking cover, so their approximants may be rational without requiring a rational point
  on an arbitrary smooth sphere". Uniform closeness of the images (one-sided, which is the
  direction needed to move an attachment point back to the arm) is obtained by running the
  library's polygonal approximation inside the open set `V ∩ thickening κ (image)`.
* `s10b_lfppLength_pos`: a piecewise `C¹` path with distinct endpoints has positive length.
-/

set_option autoImplicit false
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open HigherDimLFPP

/-- The extended length of a piecewise `C¹` path is the real LFPP length. -/
theorem s10b_weightedLength_eq {d : ℕ} {ξ : ℝ} {φ : Space d → ℝ} (hφ : Continuous φ)
    {P : ℝ → Space d} {x y : Space d} (hP : IsPcwC1Path P x y) :
    weightedLength ξ φ P = ENNReal.ofReal (lfppLength ξ φ P) :=
  HigherDimLQGMetric.lfppLen_eq_ofReal hφ hP

/-- Straight segments near a compact subset of an open set: there are `r>0` and a weight
bound `W ≥ 0` such that the closed `r`-thickening of `K` lies in `V` and `e^{ξφ} ≤ W` on it;
points of `K` are joined in `V` to every point within `r`, in both orientations, at cost at
most `W` times the distance. -/
theorem s10b_local_segment_bound {d : ℕ} {ξ : ℝ} {φ : Space d → ℝ} (hφ : Continuous φ)
    {V K : Set (Space d)} (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V) :
    ∃ r W : ℝ, 0 < r ∧ 0 ≤ W ∧ cthickening r K ⊆ V ∧
      (∀ z ∈ cthickening r K, Real.exp (ξ * φ z) ≤ W) ∧
      ∀ z ∈ K, ∀ z' : Space d, dist z' z ≤ r →
        weightedDistanceIn ξ φ V z z' ≤ ENNReal.ofReal (W * ‖z' - z‖) ∧
        weightedDistanceIn ξ φ V z' z ≤ ENNReal.ofReal (W * ‖z' - z‖) := by
  obtain ⟨r, hr, hrV⟩ := hK.exists_cthickening_subset_open hV hKV
  have hK' : IsCompact (cthickening r K) := hK.cthickening
  have hw : Continuous fun z : Space d => Real.exp (ξ * φ z) :=
    Real.continuous_exp.comp (continuous_const.mul hφ)
  obtain ⟨W₀, hW₀⟩ := hK'.exists_bound_of_continuousOn hw.continuousOn
  set W := max W₀ 0 with hWdef
  have hWw : ∀ z ∈ cthickening r K, Real.exp (ξ * φ z) ≤ W := fun z hz =>
    ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hW₀ z hz)).trans
      (le_max_left _ _)
  refine ⟨r, W, hr, le_max_right _ _, hrV, hWw, fun z hz z' hz' => ?_⟩
  -- every point of either segment lies within `r` of `z ∈ K`
  have hball : closedBall z r ⊆ cthickening r K := fun w hw =>
    mem_cthickening_of_dist_le w z r K hz (mem_closedBall.mp hw)
  have hz'b : z' ∈ closedBall z r := mem_closedBall.mpr hz'
  have hzb : z ∈ closedBall z r := mem_closedBall_self hr.le
  have hconv : Convex ℝ (closedBall z r) := convex_closedBall z r
  constructor
  · have hseg : MapsTo (segPath z z') (Icc 0 1) (closedBall z r) :=
      mapsTo_segPath hconv hzb hz'b
    calc weightedDistanceIn ξ φ V z z'
        ≤ ENNReal.ofReal (lfppLength ξ φ (segPath z z')) :=
          HigherDimLQGMetric.fieldDistIn_le_ofReal_lfppLength hφ (isPcwC1Path_segPath z z')
            fun u hu => hrV (hball (hseg hu))
      _ ≤ ENNReal.ofReal (W * ‖z' - z‖) :=
          ENNReal.ofReal_le_ofReal (lfppLength_segPath_le hφ z z' fun u hu =>
            hWw _ (hball (hseg hu)))
  · have hseg : MapsTo (segPath z' z) (Icc 0 1) (closedBall z r) :=
      mapsTo_segPath hconv hz'b hzb
    calc weightedDistanceIn ξ φ V z' z
        ≤ ENNReal.ofReal (lfppLength ξ φ (segPath z' z)) :=
          HigherDimLQGMetric.fieldDistIn_le_ofReal_lfppLength hφ (isPcwC1Path_segPath z' z)
            fun u hu => hrV (hball (hseg hu))
      _ ≤ ENNReal.ofReal (W * ‖z - z'‖) :=
          ENNReal.ofReal_le_ofReal (lfppLength_segPath_le hφ z' z fun u hu =>
            hWw _ (hball (hseg hu)))
      _ = ENNReal.ofReal (W * ‖z' - z‖) := by rw [norm_sub_rev]

/-- A piecewise `C¹` path with distinct endpoints has positive LFPP length. -/
theorem s10b_lfppLength_pos {d : ℕ} {ξ : ℝ} {φ : Space d → ℝ} (hφ : Continuous φ)
    {P : ℝ → Space d} {x y : Space d} (hP : IsPcwC1Path P x y) (hxy : x ≠ y) :
    0 < lfppLength ξ φ P := by
  have hK : IsCompact (P '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hP.continuousOn
  have hne : (P '' Icc (0 : ℝ) 1).Nonempty := ⟨P 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  obtain ⟨z₀, -, hz₀⟩ := hK.exists_isMinOn hne (continuous_const.mul hφ).continuousOn
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, ξ * φ z₀ ≤ ξ * φ (P t) := fun t ht =>
    hz₀ (mem_image_of_mem P ht)
  have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)
  exact (mul_pos (Real.exp_pos _) hpos).trans_le (hP.exp_mul_norm_sub_le_lfppLength hφ hm)

/-- **Countable polygonal tests approximate every arm** (blueprint SV-10.16). Let `P` be a
piecewise `C¹` path in the open set `V` from `x` to `y`, and let `Din`, `Dout` accumulate at `x`
and `y`. For all `κ, η > 0` there are `x' ∈ Din`, `y' ∈ Dout` and a rational polygon index `q`
such that `ratPoly x' y' q` lies in `V`, lies within `κ` of the image of `P`, and has LFPP
length at most `lfppLength P + η`. -/
theorem s10b_arm_test_approx {d : ℕ} {ξ : ℝ} {φ : Space d → ℝ} (hφ : Continuous φ)
    {V : Set (Space d)} (hV : IsOpen V) {P : ℝ → Space d} {x y : Space d}
    (hP : IsPcwC1Path P x y) (hPV : MapsTo P (Icc 0 1) V) {Din Dout : Set (Space d)}
    (hDin : ∀ ρ : ℝ, 0 < ρ → ∃ x' ∈ Din, dist x' x < ρ)
    (hDout : ∀ ρ : ℝ, 0 < ρ → ∃ y' ∈ Dout, dist y' y < ρ) {κ η : ℝ} (hκ : 0 < κ)
    (hη : 0 < η) :
    ∃ x' ∈ Din, ∃ y' ∈ Dout, ∃ q : RatPolyIdx d,
      MapsTo (ratPoly x' y' q) (Icc 0 1) V ∧
      MapsTo (ratPoly x' y' q) (Icc 0 1) (thickening κ (P '' Icc 0 1)) ∧
      lfppLength ξ φ (ratPoly x' y' q) ≤ lfppLength ξ φ P + η := by
  set K := P '' Icc (0 : ℝ) 1 with hKdef
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn hP.continuousOn
  have hKV : K ⊆ V := by rintro _ ⟨t, ht, rfl⟩; exact hPV ht
  set V' := V ∩ thickening κ K with hV'def
  have hV' : IsOpen V' := hV.inter isOpen_thickening
  have hKV' : K ⊆ V' := fun z hz => ⟨hKV hz, self_subset_thickening hκ K hz⟩
  obtain ⟨r, W, hr, hW0, hrV', hWw, -⟩ := s10b_local_segment_bound (ξ := ξ) hφ hV' hK hKV'
  have hxK : x ∈ K := ⟨0, ⟨le_rfl, zero_le_one⟩, hP.source⟩
  have hyK : y ∈ K := ⟨1, ⟨zero_le_one, le_rfl⟩, hP.target⟩
  set ρ := min (r / 2) (η / (3 * (W + 1))) with hρdef
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρr : ρ ≤ r / 2 := min_le_left _ _
  have hρη : ρ ≤ η / (3 * (W + 1)) := min_le_right _ _
  obtain ⟨x', hx'D, hx'x⟩ := hDin ρ hρ
  obtain ⟨y', hy'D, hy'y⟩ := hDout ρ hρ
  -- the two short connecting segments stay in the closed thickening
  have hseg1 : ∀ u ∈ Icc (0 : ℝ) 1, segPath x' x u ∈ cthickening r K := by
    intro u hu
    refine mem_cthickening_of_dist_le _ x r K hxK ?_
    have h1 := norm_segPath_sub x' x hu
    rw [dist_eq_norm]
    have e : segPath x' x u - x = (segPath x' x u - x') + (x' - x) := by abel
    calc ‖segPath x' x u - x‖ ≤ ‖segPath x' x u - x'‖ + ‖x' - x‖ := by
          rw [e]; exact norm_add_le _ _
      _ ≤ ‖x - x'‖ + ‖x' - x‖ := by linarith
      _ = 2 * dist x' x := by rw [norm_sub_rev, ← dist_eq_norm]; ring
      _ ≤ r := by linarith
  have hseg2 : ∀ u ∈ Icc (0 : ℝ) 1, segPath y y' u ∈ cthickening r K := by
    intro u hu
    refine mem_cthickening_of_dist_le _ y r K hyK ?_
    rw [dist_eq_norm]
    calc ‖segPath y y' u - y‖ ≤ ‖y' - y‖ := norm_segPath_sub y y' hu
      _ = dist y' y := (dist_eq_norm _ _).symm
      _ ≤ r := by linarith
  -- the extended path `[x',x] ++ P ++ [y,y']`
  set γ := concatPath (segPath x' x) (concatPath P (segPath y y')) with hγdef
  have hγ : IsPcwC1Path γ x' y' :=
    (isPcwC1Path_segPath x' x).concat (hP.concat (isPcwC1Path_segPath y y'))
  have hγV' : MapsTo γ (Icc 0 1) V' :=
    mapsTo_concatPath (fun u hu => hrV' (hseg1 u hu))
      (mapsTo_concatPath (fun u hu => hKV' ⟨u, hu, rfl⟩) fun u hu => hrV' (hseg2 u hu))
  have hlen1 : lfppLength ξ φ (segPath x' x) ≤ W * ‖x - x'‖ :=
    lfppLength_segPath_le hφ x' x fun u hu => hWw _ (hseg1 u hu)
  have hlen2 : lfppLength ξ φ (segPath y y') ≤ W * ‖y' - y‖ :=
    lfppLength_segPath_le hφ y y' fun u hu => hWw _ (hseg2 u hu)
  have hγlen : lfppLength ξ φ γ ≤ lfppLength ξ φ P + 2 * η / 3 := by
    rw [hγdef, lfppLength_concatPath hφ (isPcwC1Path_segPath x' x)
      (hP.concat (isPcwC1Path_segPath y y')),
      lfppLength_concatPath hφ hP (isPcwC1Path_segPath y y')]
    have hx1 : ‖x - x'‖ ≤ ρ := by rw [norm_sub_rev, ← dist_eq_norm]; exact hx'x.le
    have hy1 : ‖y' - y‖ ≤ ρ := by rw [← dist_eq_norm]; exact hy'y.le
    have hWρ : W * ρ ≤ η / 3 := by
      calc W * ρ ≤ (W + 1) * ρ := by nlinarith
        _ ≤ (W + 1) * (η / (3 * (W + 1))) := mul_le_mul_of_nonneg_left hρη (by linarith)
        _ = η / 3 := by field_simp
    have := mul_le_mul_of_nonneg_left hx1 hW0
    have := mul_le_mul_of_nonneg_left hy1 hW0
    linarith
  obtain ⟨q, hqV', hqlen⟩ := exists_ratPoly_le hV' hφ hγ hγV' (ζ := ξ) (by positivity : 0 < η / 3)
  exact ⟨x', hx'D, y', hy'D, q, fun u hu => (hqV' hu).1, fun u hu => (hqV' hu).2,
    by linarith⟩

end PositiveQMetric
