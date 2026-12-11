import PositiveQMetric.S03.Tubes
import HigherDimLFPP.Paths.Compare
import HigherDimLQGMetric.DGZ.ChainLink

/-!
# Restoring the coarse field on a paid edge

SV-03.9, the coarse-field comparison in Proposition 3.3 / (3.5),
paper text lines 828–841. Positivity and unit mass of the actual mollifier
give a one-sided supremum bound, without assuming a minimizing path.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set HigherDimLFPP
open HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (latPt obox cbox)
open scoped ENNReal NNReal
namespace PositiveQMetric

/-- The precise support enlargement used by coarse convolution on an edge cube. -/
def edgeMollifierBuffer {d : ℕ} (ρ : Mollifier d) (n : ℕ)
    (E : Set (Space d)) : Set (Space d) :=
  ⋃ x ∈ E, tsupport (mollifierTest ρ (dyadicScale n) x)

/-- Positive unit-mass convolution is bounded above by the supremum on its support buffer. -/
theorem coarse_convolution_le {d : ℕ} (ρ : Mollifier d) (n : ℕ)
    (H : C(Space d, ℝ)) {E T : Set (Space d)} (hT : IsCompact T)
    (hbuffer : edgeMollifierBuffer ρ n E ⊆ T) {x : Space d} (hx : x ∈ E) :
    mollify ρ (dyadicScale n) (HigherDimLQGMetric.ofCont H) x ≤ sSup (H '' T) := by
  let g := mollifierTest ρ (dyadicScale n) x
  have hg : Integrable fun y => g y * H y :=
    (g.continuous.mul H.continuous).integrable_of_hasCompactSupport
      (g.hasCompactSupport.mul_right)
  have hgM : Integrable fun y => g y * sSup (H '' T) :=
    (g.continuous.mul continuous_const).integrable_of_hasCompactSupport
      (g.hasCompactSupport.mul_right)
  have hle : ∀ y, g y * H y ≤ g y * sSup (H '' T) := by
    intro y
    by_cases hy : g y = 0
    · simp only [hy, zero_mul, le_refl]
    · have hymem : y ∈ T := hbuffer (mem_iUnion.mpr ⟨x, mem_iUnion.mpr
        ⟨hx, subset_tsupport _ hy⟩⟩)
      exact mul_le_mul_of_nonneg_left
        (le_csSup (hT.image H.continuous).bddAbove (mem_image_of_mem _ hymem))
        (mollifierTest_nonneg ρ (dyadicScale n) x y)
  calc mollify ρ (dyadicScale n) (HigherDimLQGMetric.ofCont H) x
      = ∫ y, g y * H y := HigherDimLQGMetric.ofCont_apply H g
    _ ≤ ∫ y, g y * sSup (H '' T) := integral_mono hg hgM hle
    _ = sSup (H '' T) := by
      rw [integral_mul_const, integral_mollifierTest, one_mul]

/-- Neighbor endpoints really are joined in the edge cube; no empty-family
zero of the real distance is used by the extended comparison. -/
theorem edge_pcwJoined {d : ℕ} {s : ℝ} (hs : 0 < s) {u v : Zd d}
    (huv : LAdj u v) : PcwJoined (obox (latPt s u) (2 * s)) (latPt s u) (latPt s v) := by
  apply PcwJoined.of_convex (DGZ.convex_obox _ _) (DGZ.mem_obox_self _ (by positivity))
  intro i
  have h := HigherDimLQGMetric.DGZ.abs_latPt_sub_le_of_withinInf hs.le huv.withinInf.symm i
  push_cast at h
  linarith

/-- A genuine good fine edge, restored to the full convolution field. -/
theorem good_edge_full_cost {d : ℕ} (ρ : Mollifier d) (n j : ℕ)
    (φ f H : C(Space d, ℝ)) {ξ : ℝ} (hξ : 0 ≤ ξ) {b : ℝ}
    {u v : Zd d} (huv : LAdj u v)
    (hsplit : ∀ x, φ x = mollify ρ (dyadicScale n) (HigherDimLQGMetric.ofCont H) x + f x)
    (hgood : lfppDistOn ξ f (obox (latPt (rscale j) u) (2 * rscale j))
      (latPt (rscale j) u) (latPt (rscale j) v) ≤ rscale j * b)
    {T : Set (Space d)} (hT : IsCompact T)
    (hbuffer : edgeMollifierBuffer ρ n
      (obox (latPt (rscale j) u) (2 * rscale j)) ⊆ T) :
    weightedDistanceIn ξ φ (obox (latPt (rscale j) u) (2 * rscale j))
      (latPt (rscale j) u) (latPt (rscale j) v) ≤
      ENNReal.ofReal (rscale j * b * Real.exp (ξ * sSup (H '' T))) := by
  rw [weightedDistanceIn_eq_ofReal ξ φ.continuous (edge_pcwJoined (rscale_pos j) huv)]
  apply ENNReal.ofReal_le_ofReal
  have he : ∀ x ∈ obox (latPt (rscale j) u) (2 * rscale j),
      Real.exp (ξ * φ x) ≤ Real.exp (ξ * sSup (H '' T)) * Real.exp (ξ * f x) := by
    intro x hx
    rw [hsplit x, mul_add, Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (coarse_convolution_le ρ n H hT hbuffer hx) hξ))
      (Real.exp_pos _).le
  calc lfppDistOn ξ φ _ _ _ ≤ Real.exp (ξ * sSup (H '' T)) * lfppDistOn ξ f _ _ _ :=
      lfppDistOn_le_mul_of_exp_le φ.continuous f.continuous (Real.exp_pos _).le he
    _ ≤ Real.exp (ξ * sSup (H '' T)) * (rscale j * b) :=
      mul_le_mul_of_nonneg_left hgood (Real.exp_pos _).le
    _ = _ := by ring

end PositiveQMetric

#print axioms PositiveQMetric.coarse_convolution_le
#print axioms PositiveQMetric.good_edge_full_cost
