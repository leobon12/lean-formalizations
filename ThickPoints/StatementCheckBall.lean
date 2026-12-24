import ThickPoints.StatementCheckKernel
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Checks of `StatementDefs.lean`: the normalized ball kernel

* `isBandKernel_ballKernel`: "The normalized indicator of a ball is an example, by the volume of the symmetric difference", page 3, with `ν = 1/2`.
* `exists_bands`: there are a probability space, a white noise and continuous versions of all its bands `H_n`; so the hypotheses of `first_formula` can be satisfied.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set Metric
open PositiveQMetric

namespace ThickPoints.ST

variable {d : ℕ}

/-- The volume of the unit ball is positive and finite, so the square root and the inverse in `ballKernel` are no default values. -/
theorem ball_vol_pos : 0 < volume.real (closedBall (0 : Space d) 1) :=
  ENNReal.toReal_pos (measure_closedBall_pos volume _ one_pos).ne' (measure_closedBall_lt_top).ne

theorem ballKernel_sq (x : Space d) : ballKernel d x ^ 2 = (closedBall (0 : Space d) 1).indicator (fun _ => (volume.real (closedBall (0 : Space d) 1))⁻¹) x := by
  unfold ballKernel
  by_cases h : x ∈ closedBall (0 : Space d) 1
  · rw [indicator_of_mem h, indicator_of_mem h, inv_pow, Real.sq_sqrt ball_vol_pos.le]
  · rw [indicator_of_notMem h, indicator_of_notMem h, zero_pow two_ne_zero]

theorem pow_diff_le (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (n : ℕ) : (1 + r) ^ n - (1 - r) ^ n ≤ n * 2 ^ n * r := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (1 + r) ^ (n + 1) - (1 - r) ^ (n + 1) = (1 + r) * ((1 + r) ^ n - (1 - r) ^ n) + 2 * r * (1 - r) ^ n := by ring
    have h2 : 0 ≤ (1 + r) ^ n - (1 - r) ^ n := sub_nonneg.2 (pow_le_pow_left₀ (by linarith) (by linarith) n)
    have h3 : (1 - r) ^ n ≤ 2 ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
    rw [e]
    calc (1 + r) * ((1 + r) ^ n - (1 - r) ^ n) + 2 * r * (1 - r) ^ n ≤ 2 * (n * 2 ^ n * r) + 2 * r * 2 ^ n := by gcongr; linarith
      _ = ((n + 1 : ℕ) : ℝ) * 2 ^ (n + 1) * r := by push_cast; ring

/-- `‖K(· + z) - K‖₂² = |B Δ (B - z)| / |B| ≤ C min(1, |z|)`. -/
theorem ballKernel_modulus (z : Space d) : ∫ x, (ballKernel d (x + z) - ballKernel d x) ^ 2 ≤ (d * 2 ^ d + 2 ^ d) * min 1 (‖z‖ ^ (2 * (1 / 2 : ℝ))) := by
  set V := volume.real (closedBall (0 : Space d) 1) with hV
  have hV0 : 0 < V := ball_vol_pos
  have hvol : ∀ r : ℝ, 0 ≤ r → volume.real (closedBall (0 : Space d) r) = r ^ d * V := fun r hr => by
    rw [hV, Measure.addHaar_real_closedBall' volume 0 hr, finrank_euclideanSpace_fin, Measure.addHaar_real_closedBall' volume 0 zero_le_one, finrank_euclideanSpace_fin, one_pow, one_mul]
  have hfin : ∀ r : ℝ, volume (closedBall (0 : Space d) r) ≠ ⊤ := fun r => measure_closedBall_lt_top.ne
  set r := min 1 ‖z‖ with hr
  have hr0 : 0 ≤ r := le_min zero_le_one (norm_nonneg _)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hexp : min 1 (‖z‖ ^ (2 * (1 / 2 : ℝ))) = r := by norm_num [hr]
  rw [hexp]
  have h01 : ∀ x : Space d, ballKernel d x = (closedBall (0 : Space d) 1).indicator (fun _ => (√V)⁻¹) x := fun _ => rfl
  by_cases hz : ‖z‖ ≤ 1
  · have hrz : r = ‖z‖ := min_eq_right hz
    let A : Set (Space d) := closedBall 0 (1 + r) \ closedBall 0 (1 - r)
    have hA : MeasurableSet A := measurableSet_closedBall.diff measurableSet_closedBall
    have hAfin : volume A ≠ ⊤ := measure_ne_top_of_subset sdiff_subset (hfin _)
    have hpt : ∀ x, (ballKernel d (x + z) - ballKernel d x) ^ 2 ≤ A.indicator (fun _ => V⁻¹) x := fun x => by
      have hsq : ((√V)⁻¹) ^ 2 = V⁻¹ := by rw [inv_pow, Real.sq_sqrt hV0.le]
      have t1 : ‖x + z‖ ≤ ‖x‖ + ‖z‖ := norm_add_le _ _
      have t2 : ‖x‖ ≤ ‖x + z‖ + ‖z‖ := by simpa using norm_sub_le (x + z) z
      have hnn : 0 ≤ A.indicator (fun _ => V⁻¹) x := indicator_nonneg (fun _ _ => (inv_pos.2 hV0).le) x
      simp only [h01]
      by_cases a : x + z ∈ closedBall (0 : Space d) 1 <;> by_cases b : x ∈ closedBall (0 : Space d) 1
      · rw [indicator_of_mem a, indicator_of_mem b, sub_self, zero_pow two_ne_zero]; exact hnn
      · rw [indicator_of_mem a, indicator_of_notMem b, sub_zero, hsq, indicator_of_mem]
        rw [mem_closedBall_zero_iff] at a b
        exact ⟨by rw [mem_closedBall_zero_iff]; linarith, by rw [mem_closedBall_zero_iff]; linarith⟩
      · by_cases hx : x ∈ closedBall (0 : Space d) (1 - r)
        · rw [mem_closedBall_zero_iff] at hx a
          exact absurd (t1.trans (by linarith)) a
        · rw [indicator_of_notMem a, indicator_of_mem b, zero_sub, neg_sq, hsq, indicator_of_mem]
          rw [mem_closedBall_zero_iff] at b
          exact ⟨by rw [mem_closedBall_zero_iff]; linarith, hx⟩
      · rw [indicator_of_notMem a, indicator_of_notMem b, sub_self, zero_pow two_ne_zero]; exact hnn
    calc ∫ x, (ballKernel d (x + z) - ballKernel d x) ^ 2 ≤ ∫ x, A.indicator (fun _ => V⁻¹) x :=
          integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _) ((integrable_indicator_iff hA).2 (integrableOn_const hAfin)) (Eventually.of_forall hpt)
      _ = volume.real A * V⁻¹ := by rw [integral_indicator hA, setIntegral_const, smul_eq_mul]
      _ = (1 + r) ^ d - (1 - r) ^ d := by
          rw [measureReal_sdiff (closedBall_subset_closedBall (by linarith)) measurableSet_closedBall (hfin _), hvol _ (by linarith), hvol _ (by linarith)]
          field_simp
      _ ≤ d * 2 ^ d * r := pow_diff_le r hr0 hr1 d
      _ ≤ (d * 2 ^ d + 2 ^ d) * r := by gcongr; exact le_add_of_nonneg_right (by positivity)
  · have hrz : r = 1 := min_eq_left (not_le.1 hz).le
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; exact absurd (by rw [Subsingleton.elim z 0, norm_zero]; exact zero_le_one) hz
    · have i1 : Integrable fun x => ballKernel d x ^ 2 := by
        simp only [ballKernel_sq]; exact (integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const (hfin 1))
      have i2 : ∫ x, ballKernel d x ^ 2 = 1 := by
        simp only [ballKernel_sq]; rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]; exact mul_inv_cancel₀ hV0.ne'
      calc ∫ x, (ballKernel d (x + z) - ballKernel d x) ^ 2 ≤ ∫ x, (ballKernel d (x + z) ^ 2 + ballKernel d x ^ 2) := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _) ((i1.comp_add_right z).add i1) (Eventually.of_forall fun x => ?_)
            have p1 : 0 ≤ ballKernel d (x + z) := indicator_nonneg (fun _ _ => by positivity) _
            have p2 : 0 ≤ ballKernel d x := indicator_nonneg (fun _ _ => by positivity) _
            change (ballKernel d (x + z) - ballKernel d x) ^ 2 ≤ ballKernel d (x + z) ^ 2 + ballKernel d x ^ 2
            nlinarith [mul_nonneg p1 p2]
        _ = 2 := by rw [integral_add (i1.comp_add_right z) i1, integral_add_right_eq_self (fun x => ballKernel d x ^ 2) z, i2]; norm_num
        _ ≤ (d * 2 ^ d + 2 ^ d) * r := by
            have h2 : (2 : ℝ) ^ 1 ≤ 2 ^ d := pow_le_pow_right₀ one_le_two h
            have h3 : (0 : ℝ) ≤ d * 2 ^ d := by positivity
            rw [hrz, mul_one]; linarith

/-- **The normalized indicator of a ball is a kernel of Section 2**, for every `d`. -/
theorem isBandKernel_ballKernel : IsBandKernel (ballKernel d) where
  measurable := measurable_const.indicator measurableSet_closedBall
  radial x y h := by
    unfold ballKernel
    by_cases hx : x ∈ closedBall (0 : Space d) 1
    · have hy : y ∈ closedBall (0 : Space d) 1 := by rw [mem_closedBall_zero_iff] at hx ⊢; rwa [← h]
      rw [indicator_of_mem hx, indicator_of_mem hy]
    · have hy : y ∉ closedBall (0 : Space d) 1 := by rw [mem_closedBall_zero_iff] at hx ⊢; rwa [← h]
      rw [indicator_of_notMem hx, indicator_of_notMem hy]
  nonneg x := indicator_nonneg (fun _ _ => by positivity) x
  support x hx := indicator_of_notMem (by rw [mem_closedBall_zero_iff]; exact not_le.2 hx) _
  norm_sq := by
    simp only [ballKernel_sq]
    rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]
    exact mul_inv_cancel₀ ball_vol_pos.ne'
  modulus := ⟨1 / 2, d * 2 ^ d + 2 ^ d, by norm_num, by norm_num, ballKernel_modulus⟩

/-- **The hypotheses of `first_formula` can be satisfied**, in every dimension. -/
theorem exists_bands (d : ℕ) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (W : WhiteNoiseIndex d → Ω → ℝ) (H : ℕ → Space d → Ω → ℝ),
    IsWhiteNoise P W ∧ IsBandSequence P W (ballKernel d) H := by
  obtain ⟨W, hW⟩ := HigherDimLFPP.exists_isWhiteNoise d
  obtain ⟨H, hH⟩ := exists_isBandSequence isBandKernel_ballKernel hW
  exact ⟨_, _, _, hW.isProbabilityMeasure, W, H, hW, hH⟩

end ThickPoints.ST
