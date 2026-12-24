import ThickPoints.GcDefs
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.Floor

/-!
# The rounded truncated Gaussian: the proof (step G4)
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace ThickPoints.Gc

theorem abs_cut_le {A : ℝ} (hA : 0 ≤ A) (z : ℝ) : |cut A z| ≤ A := by
  unfold cut; split_ifs with h
  · exact h
  · simpa using hA

theorem measurable_cut (A : ℝ) : Measurable (cut A) :=
  Measurable.ite (measurableSet_le measurable_id.abs measurable_const) measurable_id measurable_const

theorem measurable_rounded (A : ℝ) (m : ℕ) : Measurable (rounded A m) := by
  unfold rounded
  exact measurable_const.mul (measurable_from_top.comp (Int.measurable_floor.comp ((measurable_const.mul (measurable_cut A)).div_const A)))

theorem cut_cut (A z : ℝ) : cut A (cut A z) = cut A z := by
  unfold cut; split_ifs <;> simp_all

/-- `rounded` sees only the truncated variable. -/
theorem rounded_cut (A : ℝ) (m : ℕ) (z : ℝ) : rounded A m (cut A z) = rounded A m z := by
  unfold rounded; rw [cut_cut]

/-- The integer in `rounded` lies in `[-m, m]`. -/
theorem floor_mem {A : ℝ} (hA : 0 < A) (m : ℕ) (z : ℝ) : ⌊m * cut A z / A⌋ ∈ Finset.Icc (-(m : ℤ)) m := by
  have h := abs_le.1 (abs_cut_le hA.le z)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [Finset.mem_Icc]
  constructor
  · rw [Int.le_floor, le_div_iff₀ hA]; push_cast; nlinarith
  · have : (⌊m * cut A z / A⌋ : ℝ) ≤ m := (Int.floor_le _).trans (by rw [div_le_iff₀ hA]; nlinarith)
    exact_mod_cast this

theorem abs_rounded_le {A : ℝ} (hA : 0 < A) {m : ℕ} (hm : 1 ≤ m) (z : ℝ) : |rounded A m z| ≤ A := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h := Finset.mem_Icc.1 (floor_mem hA m z)
  have h1 : |(⌊m * cut A z / A⌋ : ℝ)| ≤ m := abs_le.2 ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  unfold rounded
  rw [abs_mul, abs_of_pos (div_pos hA hm')]
  calc A / m * |(⌊m * cut A z / A⌋ : ℝ)| ≤ A / m * m := by gcongr
    _ = A := by field_simp

theorem abs_rounded_sub_le {A : ℝ} (hA : 0 < A) {m : ℕ} (hm : 1 ≤ m) (z : ℝ) : |rounded A m z - cut A z| ≤ A / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 := Int.floor_le (m * cut A z / A)
  have h2 := Int.lt_floor_add_one (m * cut A z / A)
  have e : rounded A m z - cut A z = A / m * (⌊m * cut A z / A⌋ - m * cut A z / A) := by
    unfold rounded; field_simp
  rw [e, abs_mul, abs_of_pos (div_pos hA hm')]
  calc _ ≤ A / m * 1 := by
        gcongr
        rw [abs_le]; constructor <;> linarith
    _ = _ := mul_one _

/-- `rounded A m` has at most `2m + 1` values. -/
theorem range_rounded_subset {A : ℝ} (hA : 0 < A) (m : ℕ) :
    range (rounded A m) ⊆ ((Finset.Icc (-(m : ℤ)) m).image fun i : ℤ => A / m * (i : ℝ) : Finset ℝ) := by
  rintro _ ⟨z, rfl⟩
  exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨_, floor_mem hA m z, rfl⟩)

theorem ncard_range_rounded_le {A : ℝ} (hA : 0 < A) (m : ℕ) : (range (rounded A m)).ncard ≤ 2 * m + 1 := by
  refine (Set.ncard_le_ncard (range_rounded_subset hA m) (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  refine Finset.card_image_le.trans ?_
  rw [Int.card_Icc]; omega

/-- An interval of length `2r` has standard Gaussian probability at most `r`. -/
theorem gaussian_ball_le {r : ℝ} (hr : 0 ≤ r) (c : ℝ) : (gaussianReal 0 1).real {z | |z - c| ≤ r} ≤ r := by
  have hset : {z : ℝ | |z - c| ≤ r} = Icc (c - r) (c + r) := by
    ext z; simp only [mem_ofPred_eq, abs_le, mem_Icc]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hs : (2 : ℝ) ≤ √(2 * Real.pi * (1 : ℝ≥0)) := by
    apply Real.le_sqrt_of_sq_le
    have := Real.pi_gt_three
    simp only [NNReal.coe_one]; linarith
  have hd : ∀ z, gaussianPDF 0 1 z ≤ ENNReal.ofReal (1 / 2) := by
    intro z
    apply ENNReal.ofReal_le_ofReal
    unfold gaussianPDFReal
    calc _ ≤ (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ * 1 := by
          gcongr
          rw [Real.exp_le_one_iff, neg_div]
          exact neg_nonpos.2 (by positivity)
      _ ≤ 1 / 2 := by rw [mul_one, one_div]; exact inv_anti₀ two_pos hs
  have h : (gaussianReal 0 1) {z | |z - c| ≤ r} ≤ ENNReal.ofReal r := by
    rw [gaussianReal_apply 0 one_ne_zero, hset]
    calc _ ≤ ∫⁻ _ in Icc (c - r) (c + r), ENNReal.ofReal (1 / 2) := lintegral_mono fun z => hd z
      _ = ENNReal.ofReal r := by
        rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring
  exact ENNReal.toReal_le_of_le_ofReal hr h

/-- Chebyshev: `P(|Z| ≥ A) ≤ 1/A²`. -/
theorem gaussian_tail_le {A : ℝ} (hA : 0 < A) : (gaussianReal 0 1).real {z | A ≤ |z|} ≤ 1 / A ^ 2 := by
  have h := meas_ge_le_variance_div_sq (μ := gaussianReal 0 1) (X := id) (memLp_id_gaussianReal 2) hA
  simp only [id_eq, integral_id_gaussianReal, sub_zero, variance_id_gaussianReal, NNReal.coe_one] at h
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h

/-- Small balls of the rounded truncated Gaussian, with explicit constants: `A² ≥ 2/p`, `δ = p/4`, `m ≥ 4A/p`. -/
theorem rounded_ball_le {p A : ℝ} (hp : 0 < p) (hA : 0 < A) (hA2 : 2 / p ≤ A ^ 2) {m : ℕ} (hm : 1 ≤ m) (hm2 : 4 * A / p ≤ m) (c : ℝ) :
    (gaussianReal 0 1).real {z | |rounded A m z - c| ≤ p / 4} ≤ p := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hAm : A / m ≤ p / 4 := by
    rw [div_le_iff₀ hp] at hm2
    rw [div_le_iff₀ hm']; linarith
  have hsub : {z | |rounded A m z - c| ≤ p / 4} ⊆ {z | |z - c| ≤ p / 2} ∪ {z | A ≤ |z|} := by
    intro z hz
    by_cases h : |z| ≤ A
    · left
      have h1 := abs_rounded_sub_le hA hm z
      rw [cut, ite_eq_left h] at h1
      have h2 : |rounded A m z - c| ≤ p / 4 := hz
      rw [abs_le] at h1 h2
      show |z - c| ≤ p / 2
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · right; exact (not_le.1 h).le
  have ht : 1 / A ^ 2 ≤ p / 2 := by
    rw [div_le_iff₀ hp] at hA2
    rw [div_le_iff₀ (by positivity)]; linarith
  calc _ ≤ (gaussianReal 0 1).real ({z | |z - c| ≤ p / 2} ∪ {z | A ≤ |z|}) := measureReal_mono hsub
    _ ≤ (gaussianReal 0 1).real {z | |z - c| ≤ p / 2} + (gaussianReal 0 1).real {z | A ≤ |z|} := measureReal_union_le _ _
    _ ≤ p / 2 + p / 2 := add_le_add (gaussian_ball_le (by positivity) c) ((gaussian_tail_le hA).trans ht)
    _ = p := by ring

/-- **Step G4.** -/
theorem main_G4 : StG4 := by
  refine ⟨fun A m z hA hm => ⟨abs_rounded_le hA hm z, abs_rounded_sub_le hA hm z⟩,
    fun A m hA _ => ⟨(Finset.finite_toSet _).subset (range_rounded_subset hA m), measurable_rounded A m⟩, fun p hp => ?_⟩
  have h2 : 0 < 2 / p := by positivity
  refine ⟨1 + 2 / p, p / 4, max 1 ⌈4 * (1 + 2 / p) / p⌉₊, by linarith, by positivity, le_max_left _ _, fun m hm c => ?_⟩
  exact rounded_ball_le hp (by linarith) (by nlinarith) (le_trans (le_max_left _ _) hm)
    ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hm)) c

end ThickPoints.Gc
