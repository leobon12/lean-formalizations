import PositiveQMetric.Field.LFPP
import HigherDimLQGMetric.DGZ.Crossing

/-!
# SV-04.1: closed finite-cutoff crossings

Paper §4.1, (4.1)–(4.5), text lines 857–949. The path infimum is the
extended-valued `weightedDistanceIn` supplied by F-0. First/last-hit truncation
identifies the three crossing constraints without assigning zero to an empty
path family. This file does not identify arbitrary rectifiable curves with
piecewise `C¹` curves; that is a separate part of SV-04.1.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open HigherDimLFPP
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped ENNReal

namespace PositiveQMetric

/-- Set infimum of F-0's weighted path distance, including empty endpoint sets. -/
def weightedSetDistanceIn {d : ℕ} (ξ : ℝ) (φ : Space d → ℝ)
    (U A B : Set (Space d)) : ℝ≥0∞ :=
  ⨅ p : A × B, weightedDistanceIn ξ φ U p.1 p.2

theorem weightedSetDistanceIn_le {d : ℕ} (ξ : ℝ) (φ : Space d → ℝ)
    {U A B : Set (Space d)} {x y : Space d} (hx : x ∈ A) (hy : y ∈ B) :
    weightedSetDistanceIn ξ φ U A B ≤ weightedDistanceIn ξ φ U x y :=
  iInf_le (fun p : A × B => weightedDistanceIn ξ φ U p.1 p.2) (⟨x, hx⟩, ⟨y, hy⟩)

theorem weightedSetDistanceIn_anti {d : ℕ} (ξ : ℝ) (φ : Space d → ℝ)
    {U V A B A' B' : Set (Space d)} (hUV : U ⊆ V) (hA : A ⊆ A') (hB : B ⊆ B') :
    weightedSetDistanceIn ξ φ V A' B' ≤ weightedSetDistanceIn ξ φ U A B := by
  refine le_iInf fun p => ?_
  exact (weightedSetDistanceIn_le ξ φ (hA p.1.2) (hB p.2.2)).trans
    (weightedDistanceIn_anti ξ φ hUV p.1 p.2)

/-- Adapter to the real library infimum; every endpoint pair must be joined. -/
theorem weightedSetDistanceIn_eq_ofReal {d : ℕ} (ξ : ℝ) {φ : Space d → ℝ}
    (hφ : Continuous φ) {U A B : Set (Space d)} (hA : A.Nonempty) (hB : B.Nonempty)
    (hj : ∀ x ∈ A, ∀ y ∈ B, PcwJoined U x y) :
    weightedSetDistanceIn ξ φ U A B = ENNReal.ofReal (lfppSetDist ξ φ U A B) := by
  haveI : Nonempty A := hA.to_subtype
  haveI : Nonempty B := hB.to_subtype
  have hb : BddBelow (range fun p : A × B => lfppDistOn ξ φ U p.1 p.2) :=
    ⟨0, by rintro _ ⟨p, rfl⟩; exact lfppDistOn_nonneg ξ φ U p.1 p.2⟩
  have he : lfppSetDist ξ φ U A B = ⨅ p : A × B, lfppDistOn ξ φ U p.1 p.2 := by
    apply le_antisymm
    · exact le_ciInf fun p => lfppSetDist_le p.1.2 p.2.2
    · exact le_lfppSetDist hA hB fun x hx y hy => ciInf_le hb (⟨x, hx⟩, ⟨y, hy⟩)
  rw [he, ENNReal.ofReal_iInf]
  exact iInf_congr fun p => weightedDistanceIn_eq_ofReal ξ hφ (hj _ p.1.2 _ p.2.2)

/-- The first-exit/last-entry construction for the extended path infimum. -/
theorem weightedSetDistanceIn_shell_le_unrestricted {d : ℕ} (ξ : ℝ)
    {φ : Space d → ℝ} (hφ : Continuous φ) (c : Space d) {r R : ℝ} (hrR : r < R) :
    weightedSetDistanceIn ξ φ (cbox c R \ obox c r) (lsph c r) (lsph c R) ≤
      weightedSetDistanceIn ξ φ univ (cbox c r) (lsph c R) := by
  refine le_iInf fun p => ?_
  unfold weightedDistanceIn
  refine le_iInf fun P => ?_
  have hP := P.2.1
  obtain ⟨u, v, hu, huv, hv, hstart, hstop, hin, -⟩ :=
    (isShellPair_box c hrR).exists_crossing_of_le (a := 0) (b := 1) zero_le_one
      hP.continuousOn (by rw [hP.source]; exact p.1.2)
      (by rw [hP.target]; exact p.2.2.2)
  have hsub := hP.subPath hu huv.le hv
  have hmap : MapsTo (subPath P.1 u v) (Icc 0 1) (cbox c R \ obox c r) :=
    fun t ht => hin _ (affine_mem_Icc huv.le ht)
  calc
    weightedSetDistanceIn ξ φ (cbox c R \ obox c r) (lsph c r) (lsph c R)
        ≤ weightedDistanceIn ξ φ (cbox c R \ obox c r) (P.1 u) (P.1 v) :=
      weightedSetDistanceIn_le ξ φ hstart hstop
    _ ≤ weightedLength ξ φ (subPath P.1 u v) :=
      iInf_le (fun Q : {Q : ℝ → Space d // IsPcwC1Path Q (P.1 u) (P.1 v) ∧
        MapsTo Q (Icc 0 1) (cbox c R \ obox c r)} => weightedLength ξ φ Q.1)
        ⟨_, hsub, hmap⟩
    _ ≤ weightedLength ξ φ P.1 := by
      rw [weightedLength, weightedLength, HigherDimLQGMetric.lfppLen_eq_ofReal hφ hsub,
        HigherDimLQGMetric.lfppLen_eq_ofReal hφ hP, lfppLength_subPath ξ φ P.1 huv.le]
      exact ENNReal.ofReal_le_ofReal (integral_le_lfppLength hφ hP hu huv.le hv)

/-- The closed outer-cube crossing equals the unrestricted inner-set crossing. -/
theorem closed_crossing_eq_unrestricted {d : ℕ} (ξ : ℝ) {φ : Space d → ℝ}
    (hφ : Continuous φ) (c : Space d) {r R : ℝ} (hrR : r < R) :
    weightedSetDistanceIn ξ φ (cbox c R) (cbox c r) (lsph c R) =
      weightedSetDistanceIn ξ φ univ (cbox c r) (lsph c R) := by
  apply le_antisymm
  · exact (weightedSetDistanceIn_anti ξ φ sdiff_subset sdiff_subset (Subset.refl _)).trans
      (weightedSetDistanceIn_shell_le_unrestricted ξ hφ c hrR)
  · exact weightedSetDistanceIn_anti ξ φ (subset_univ _) (Subset.refl _) (Subset.refl _)

/-- The same crossing equals the closed-shell, boundary-to-boundary infimum. -/
theorem closed_crossing_eq_shell {d : ℕ} (ξ : ℝ) {φ : Space d → ℝ}
    (hφ : Continuous φ) (c : Space d) {r R : ℝ} (hrR : r < R) :
    weightedSetDistanceIn ξ φ (cbox c R) (cbox c r) (lsph c R) =
      weightedSetDistanceIn ξ φ (cbox c R \ obox c r) (lsph c r) (lsph c R) := by
  apply le_antisymm
  · exact weightedSetDistanceIn_anti ξ φ sdiff_subset sdiff_subset (Subset.refl _)
  · rw [closed_crossing_eq_unrestricted ξ hφ c hrR]
    exact weightedSetDistanceIn_shell_le_unrestricted ξ hφ c hrR

/-- Exact adapter to R8: outer radius is the first radius of `acrossDist`. -/
theorem closed_crossing_eq_ofReal_acrossDist {d : ℕ} (hd : 0 < d) (ξ : ℝ)
    {φ : Space d → ℝ} (hφ : Continuous φ) (c : Space d) {r R : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) :
    weightedSetDistanceIn ξ φ (cbox c R) (cbox c r) (lsph c R) =
      ENNReal.ofReal (acrossDist ξ φ c R r) := by
  have hA : (lsph c r).Nonempty := ⟨_, add_smul_e₁_mem_lsph hd c hr⟩
  have hB : (lsph c R).Nonempty := ⟨_, add_smul_e₁_mem_lsph hd c (hr.trans hrR.le)⟩
  have he : weightedSetDistanceIn ξ φ univ (lsph c r) (lsph c R) =
      ENNReal.ofReal (acrossDist ξ φ c R r) :=
    weightedSetDistanceIn_eq_ofReal ξ hφ hA hB (fun x _ y _ => pcwJoined_univ x y)
  apply le_antisymm
  · rw [← he, closed_crossing_eq_shell ξ hφ c hrR]
    exact (weightedSetDistanceIn_shell_le_unrestricted ξ hφ c hrR).trans
      (weightedSetDistanceIn_anti ξ φ (Subset.refl _) sdiff_subset (Subset.refl _))
  · rw [← he, closed_crossing_eq_shell ξ hφ c hrR]
    exact weightedSetDistanceIn_anti ξ φ (subset_univ _) (Subset.refl _) (Subset.refl _)

theorem closed_crossing_pos_finite {d : ℕ} (hd : 0 < d) (ξ : ℝ)
    {φ : Space d → ℝ} (hφ : Continuous φ) (c : Space d) {r R : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) :
    0 < weightedSetDistanceIn ξ φ (cbox c R) (cbox c r) (lsph c R) ∧
      weightedSetDistanceIn ξ φ (cbox c R) (cbox c r) (lsph c R) < ∞ := by
  rw [closed_crossing_eq_ofReal_acrossDist hd ξ hφ c hr hrR]
  exact ⟨ENNReal.ofReal_pos.mpr (acrossDist_pos hd hφ hr hrR), ENNReal.ofReal_lt_top⟩

/-- The source's depth-zero reference crossing is exactly one. -/
theorem closed_reference_crossing_zero_field {d : ℕ} (hd : 0 < d) (ξ : ℝ) :
    weightedSetDistanceIn ξ (fun _ : Space d => 0) (cbox 0 2) (cbox 0 1) (lsph 0 2) = 1 := by
  rw [closed_crossing_eq_ofReal_acrossDist hd ξ continuous_const 0 (by norm_num) (by norm_num)]
  have hl := exp_mul_le_acrossDist (ξ := ξ) (c := (0 : Space d)) hd
    (φ := fun _ => 0) continuous_const (r₂ := 1) (r₁ := 2) (by norm_num) (by norm_num)
    (m := 0) (by intro z hz; simp)
  have hu := acrossDist_le_exp_mul_sub (ξ := ξ) (c := (0 : Space d)) hd
    (φ := fun _ => 0) continuous_const (r₂ := 1) (r₁ := 2) (by norm_num) (by norm_num)
    (M := 0) (by intro z hz; simp)
  norm_num at hl hu
  rw [le_antisymm hu hl]
  norm_num

end PositiveQMetric

#print axioms PositiveQMetric.closed_crossing_eq_unrestricted
#print axioms PositiveQMetric.closed_crossing_eq_shell
#print axioms PositiveQMetric.closed_crossing_eq_ofReal_acrossDist
#print axioms PositiveQMetric.closed_crossing_pos_finite
#print axioms PositiveQMetric.closed_reference_crossing_zero_field
