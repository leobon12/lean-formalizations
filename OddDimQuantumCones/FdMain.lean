import OddDimQuantumCones.FdLower
import OddDimQuantumCones.VkIsometry
import GMCTilings.Field.MovingAverageLaw

/-!
# Second moments of the finite differences of `S` at `0`

For `d = 2m+1`: `E |Δ_r^j S_0|² ≤ C r^{2j} log (1/r)` for `1 ≤ j ≤ m`, and `E |Δ_r^m S_0|² ≥ c r^{2m} log (1/r)`, as `r → 0+`.
The logarithm distinguishes `S` from the output of a finite linear system (Proposition 7.2).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology

namespace OddDimQuantumCones.Fd

open GMCTilings

/-- The coefficients of the `j`-th difference. -/
noncomputable def cf (j k : ℕ) : ℝ := (-1 : ℝ) ^ (j - k) * (j.choose k : ℝ)

lemma iter_eq_sum (j : ℕ) (r : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    (fwdDiff r)^[j] f y = ∑ k ∈ Finset.range (j + 1), cf j k * f (y + k * r) := by
  rw [fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [zsmul_eq_mul, cf]

lemma sum_cf {j : ℕ} (hj : 1 ≤ j) : ∑ k ∈ Finset.range (j + 1), cf j k = 0 := by
  have h := iter_eq_sum j 1 (fun _ => 1) 0
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  rw [Function.iterate_succ_apply, fwdDiff_const] at h
  have h0 : ∀ n : ℕ, (fwdDiff (1 : ℝ))^[n] (fun _ => (0 : ℝ)) = fun _ => 0 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, fwdDiff_const, ih]
  rw [h0] at h
  simpa using h.symm

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : Ω → C(ℝ, ℝ)}

/-- The second moment of a finite difference of `S` is a square integral of the difference of the kernel. -/
theorem integral_sq_iter_Sd (hB : IsBMPath B P) {m j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) (r : ℝ) :
    ∫ ω, ((fwdDiff r)^[j] (Sd (2 * m + 1) (B ω)) 0) ^ 2 ∂P = ∫ x, ((fwdDiff r)^[j] (chain m 0) x) ^ 2 := by
  have hk : Integrable (fun u => qd (2 * m + 1) u * (1 + |u|)) (volume.restrict (Ioi 0)) := by
    have := Kd.integrableOn_qdD_mul (m := m) (j := 0) (by omega) (g := fun u => 1 + |u|)
      (Continuous.aestronglyMeasurable (by fun_prop)) (C := 1) (N := 1) fun u hu => by
        rw [abs_of_pos hu, abs_of_pos (by linarith)]; simp
    rw [Kd.qdD_zero] at this
    exact this
  have h := Vk.integral_sq_kernelComb_finset hB hk (Finset.range (j + 1)) (cf j) (fun k => k * r) (sum_cf hj)
  have e1 : ∫ ω, ((fwdDiff r)^[j] (Sd (2 * m + 1) (B ω)) 0) ^ 2 ∂P =
      ∫ ω, (∑ k ∈ Finset.range (j + 1), cf j k *
        ∫ u in Ioi (0 : ℝ), qd (2 * m + 1) u * B ω (k * r - u)) ^ 2 ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hB.ae_polyGrowth] with ω hω
    simp only [iter_eq_sum, zero_add]
    congr 1
    simp only [Sd_eq_sub (by omega : 3 ≤ 2 * m + 1) (B ω).continuous hω, mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, sum_cf hj, zero_mul, sub_zero]
  rw [e1, h, ← integral_neg_eq_self]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [iter_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show (k : ℝ) * r - -x = x + k * r by ring, chain, Kd.qdD_zero]
  rfl

/-- **Upper bound**: `E |Δ_r^j S_0|² ≤ C r^{2j} log (1/r)` for `1 ≤ j ≤ m`, `d = 2m+1`. -/
theorem finDiff_Sd_sq_le (hB : IsBMPath B P) {m j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 / 2 →
      ∫ ω, ((fwdDiff r)^[j] (Sd (2 * m + 1) (B ω)) 0) ^ 2 ∂P ≤ C * (r ^ (2 * j) * Real.log (1 / r)) := by
  obtain ⟨C, hC, h⟩ := integral_sq_chain_le hj hjm
  exact ⟨C, hC, fun r hr hr2 => (integral_sq_iter_Sd hB hj hjm r).le.trans (h r hr hr2)⟩

/-- **Lower bound**: `E |Δ_r^m S_0|² ≥ c r^{2m} log (1/r)`, `d = 2m+1`. -/
theorem finDiff_Sd_sq_ge (hB : IsBMPath B P) {m : ℕ} (hm : 1 ≤ m) :
    ∃ c r₀ : ℝ, 0 < c ∧ 0 < r₀ ∧ r₀ ≤ 1 / 2 ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      c * (r ^ (2 * m) * Real.log (1 / r)) ≤ ∫ ω, ((fwdDiff r)^[m] (Sd (2 * m + 1) (B ω)) 0) ^ 2 ∂P := by
  obtain ⟨c, r₀, hc, hr₀, hr₀2, h⟩ := integral_sq_chain_ge hm
  exact ⟨c, r₀, hc, hr₀, hr₀2, fun r hr hr2 => (h r hr hr2).trans (integral_sq_iter_Sd hB hm le_rfl r).ge⟩

/-- The upper bound for `f ∼ twoSidedWienerLaw`, `r → 0+` (the form `Rs.DiffLe`). -/
theorem finDiff_Sd_sq_le_eventually {m j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) : ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ),
    ∫ f : C(ℝ, ℝ), ((fwdDiff r)^[j] (Sd (2 * m + 1) f) 0) ^ 2 ∂twoSidedWienerLaw ≤
      C * (r ^ (2 * j) * Real.log (1 / r)) := by
  obtain ⟨C, _, h⟩ := finDiff_Sd_sq_le isBMPath_id hj hjm
  exact ⟨C, by filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r hr using h r hr.1 hr.2⟩

/-- The lower bound for `f ∼ twoSidedWienerLaw`, `r → 0+` (the form `Rs.DiffGe`). -/
theorem finDiff_Sd_sq_ge_eventually {m : ℕ} (hm : 1 ≤ m) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
    c * (r ^ (2 * m) * Real.log (1 / r)) ≤
      ∫ f : C(ℝ, ℝ), ((fwdDiff r)^[m] (Sd (2 * m + 1) f) 0) ^ 2 ∂twoSidedWienerLaw := by
  obtain ⟨c, r₀, hc, hr₀, _, h⟩ := finDiff_Sd_sq_ge isBMPath_id hm
  exact ⟨c, hc, by filter_upwards [Ioc_mem_nhdsGT hr₀] with r hr using h r hr.1 hr.2⟩

end OddDimQuantumCones.Fd
