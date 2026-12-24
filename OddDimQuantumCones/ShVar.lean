import OddDimQuantumCones.ShTop
import OddDimQuantumCones.VkIsometry
import OddDimQuantumCones.VbTop

/-!
# The variance of the increments of the top derivative: `c r² log(1/|r|) ≤ E (Δ_r)² ≤ C r² log(1/|r|)`

This is (7.2) for the moving average. No spectral representation is used.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open GMCTilings

namespace OddDimQuantumCones.Sh

variable {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : Ω → C(ℝ, ℝ)}

lemma integrable_weight_top (hm : 1 ≤ m) :
    Integrable (fun u => Kd.qdD (2 * m + 1) (m - 1) u * (1 + |u|)) (volume.restrict (Ioi 0)) :=
  Kd.integrableOn_qdD_mul (by omega) (C := 1) (N := 1) (Continuous.aestronglyMeasurable (by fun_prop))
    fun u hu => by
      rw [abs_of_pos hu, abs_of_pos (by linarith : (0 : ℝ) < 1 + u)]
      simp

lemma memLp_topConv_incr (hm : 1 ≤ m) (hB : IsBMPath B P) (s t : ℝ) :
    MemLp (fun ω => topConv m (B ω) s - topConv m (B ω) t) 2 P := by
  have h := Vk.memLp_kernelComb hB (integrable_weight_top hm) Finset.univ ![1, -1] ![s, t]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_mul, ← sub_eq_add_neg] at h
  exact h

lemma integral_sq_topConv_incr (hm : 1 ≤ m) (hB : IsBMPath B P) (s t : ℝ) :
    ∫ ω, (topConv m (B ω) s - topConv m (B ω) t) ^ 2 ∂P =
      ∫ x, (Vb.kPrim (Kd.qdD (2 * m + 1) (m - 1)) (s - x) - Vb.kPrim (Kd.qdD (2 * m + 1) (m - 1)) (t - x)) ^ 2 := by
  have h := Vk.integral_sq_kernelComb hB (integrable_weight_top hm) ![1, -1] ![s, t] (by simp)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_mul, ← sub_eq_add_neg] at h
  exact h

/-- Both bounds, uniformly in `t`. -/
theorem topConv_incr_bounds (hm : 1 ≤ m) : ∃ c C r₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < r₀ ∧ r₀ < 1 ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : Ω → C(ℝ, ℝ)}, IsBMPath B P →
      ∀ t r : ℝ, r ≠ 0 → |r| ≤ r₀ →
      c * (r ^ 2 * Real.log (1 / |r|)) ≤ ∫ ω, (topConv m (B ω) (t + r) - topConv m (B ω) t) ^ 2 ∂P ∧
      ∫ ω, (topConv m (B ω) (t + r) - topConv m (B ω) t) ^ 2 ∂P ≤ C * (r ^ 2 * Real.log (1 / |r|)) := by
  obtain ⟨c, C, r₀, hc, hC, hr₀, hr₁, h⟩ := Vb.qdD_incr_sq_bounds hm
  refine ⟨c, C, r₀, hc, hC, hr₀, by linarith, fun hB t r hr hrr => ?_⟩
  rw [integral_sq_topConv_incr hm hB]
  exact (h t r hr hrr).2

end OddDimQuantumCones.Sh
