import NonposCharge.Proofs.S08MeanLen

/-!
# Proposition 8.5 (`prop:conc`), part 6: the kernel

`bk K n z q = k_{0,n,z}(q)` as a function: measurability, bounds, support.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge.Proofs.Mean

variable {d : ℕ}

/-- `k_{0,n,z}` -/
def bk (K : NoiseKernel d) (n : ℕ) (z : Space d) (q : ℝ × Space d) : ℝ := HigherDimLFPP.bandKernel K.1 ((2 : ℝ) ^ (-(n : ℝ))) ((2 : ℝ) ^ (-(0 : ℝ))) z q

theorem bk_of_mem (K : NoiseKernel d) (n : ℕ) (z : Space d) {q : ℝ × Space d} (hq : q.1 ∈ Ioo ((2 : ℝ) ^ (-(n : ℝ))) 1) :
    bk K n z q = q.1 ^ (-((d : ℝ) + 1) / 2) * K.1 (q.1⁻¹ • (z - q.2)) := by
  rw [bk, HigherDimLFPP.bandKernel, neg_zero, Real.rpow_zero, indicator_of_mem hq]; rfl

theorem bk_of_notMem (K : NoiseKernel d) (n : ℕ) (z : Space d) {q : ℝ × Space d} (hq : q.1 ∉ Ioo ((2 : ℝ) ^ (-(n : ℝ))) 1) : bk K n z q = 0 := by
  rw [bk, HigherDimLFPP.bandKernel, neg_zero, Real.rpow_zero, indicator_of_notMem hq]

theorem bk_nonneg (K : NoiseKernel d) (n : ℕ) (z : Space d) (q : ℝ × Space d) : 0 ≤ bk K n z q := by
  by_cases hq : q.1 ∈ Ioo ((2 : ℝ) ^ (-(n : ℝ))) 1
  · rw [bk_of_mem K n z hq]
    exact mul_nonneg (Real.rpow_nonneg ((scale_pos _).trans hq.1).le _) (K.2.nonneg _)
  · rw [bk_of_notMem K n z hq]

theorem measurable_bk (K : NoiseKernel d) (n : ℕ) : Measurable fun p : Space d × (ℝ × Space d) => bk K n p.1 p.2 := by
  have hK : Measurable K.1 := K.2.contDiff.continuous.measurable
  have h1 : Measurable fun p : Space d × (ℝ × Space d) => p.2.1 ^ (-((d : ℝ) + 1) / 2) * K.1 (p.2.1⁻¹ • (p.1 - p.2.2)) :=
    (measurable_snd.fst.pow_const _).mul (hK.comp (measurable_snd.fst.inv.smul (measurable_fst.sub measurable_snd.snd)))
  have h2 : (fun p : Space d × (ℝ × Space d) => bk K n p.1 p.2) = {p : Space d × (ℝ × Space d) | p.2.1 ∈ Ioo ((2 : ℝ) ^ (-(n : ℝ))) 1}.indicator
      fun p => p.2.1 ^ (-((d : ℝ) + 1) / 2) * K.1 (p.2.1⁻¹ • (p.1 - p.2.2)) := by
    funext p
    by_cases hq : p.2.1 ∈ Ioo ((2 : ℝ) ^ (-(n : ℝ))) 1
    · rw [indicator_of_mem (show p ∈ {p : Space d × (ℝ × Space d) | p.2.1 ∈ Ioo ((2 : ℝ) ^ (-(n : ℝ))) 1} from hq), bk_of_mem K n _ hq]
    · rw [indicator_of_notMem (show p ∉ {p : Space d × (ℝ × Space d) | p.2.1 ∈ Ioo ((2 : ℝ) ^ (-(n : ℝ))) 1} from hq), bk_of_notMem K n _ hq]
  rw [h2]
  exact h1.indicator (measurable_snd.fst measurableSet_Ioo)

theorem exists_kernel_bound (K : NoiseKernel d) : ∃ B : ℝ, 0 < B ∧ ∀ x, K.1 x ≤ B := by
  obtain ⟨B, hB⟩ := K.2.contDiff.continuous.bounded_above_of_compact_support K.2.hasCompactSupport
  exact ⟨max B 1, by positivity, fun x => ((le_abs_self _).trans (hB x)).trans (le_max_left _ _)⟩

theorem exists_bk_bound (K : NoiseKernel d) (n : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ z q, bk K n z q ≤ B := by
  obtain ⟨B, hB, h⟩ := exists_kernel_bound K
  refine ⟨((2 : ℝ) ^ (-(n : ℝ))) ^ (-((d : ℝ) + 1) / 2) * B, by positivity, fun z q => ?_⟩
  by_cases hq : q.1 ∈ Ioo ((2 : ℝ) ^ (-(n : ℝ))) 1
  · rw [bk_of_mem K n z hq]
    refine mul_le_mul (Real.rpow_le_rpow_of_nonpos (scale_pos _) hq.1.le ?_) (h _) (K.2.nonneg _) (by positivity)
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  · rw [bk_of_notMem K n z hq]; positivity

/-- The kernel vanishes at distance more than `R σ`. -/
theorem bk_eq_zero {K : NoiseKernel d} {R : ℝ} (hR : IsKernelRadius K R) (n : ℕ) {z : Space d} {q : ℝ × Space d} (h : R * q.1 < ‖z - q.2‖) : bk K n z q = 0 := by
  by_cases hq : q.1 ∈ Ioo ((2 : ℝ) ^ (-(n : ℝ))) 1
  · have h0 : 0 < q.1 := (scale_pos _).trans hq.1
    rw [bk_of_mem K n z hq, hR.2, mul_zero]
    rw [norm_smul, norm_inv, Real.norm_of_nonneg h0.le, lt_inv_mul_iff₀ h0, mul_comm]; exact h
  · exact bk_of_notMem K n z hq

theorem inner_bandKer_eq_integral (K : NoiseKernel d) (n : ℕ) (v : WhiteNoiseIndex d) (z : Space d) :
    ⟪v, bandKer K 0 (n : ℝ) z⟫ = ∫ q, bk K n z q * v q := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [HigherDimLFPP.coeFn_bandVec K.2 (scale_pos (-(n : ℝ))) ((2 : ℝ) ^ (-(0 : ℝ))) z] with q hq
  rw [hq]; simp [bk]

/-- a bounded region which contains all noise that is used -/
def region (d n : ℕ) (R : ℝ) : Set (ℝ × Space d) := Ioo ((2 : ℝ) ^ (-(n : ℝ))) 1 ×ˢ Metric.closedBall 0 (√d * 9 + R)

theorem measurableSet_region (n : ℕ) (R : ℝ) : MeasurableSet (region d n R) := measurableSet_Ioo.prod Metric.isClosed_closedBall.measurableSet

theorem volume_region (n : ℕ) (R : ℝ) : volume (region d n R) ≠ ∞ := by
  rw [region, Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_ne_top (by simp) measure_closedBall_lt_top.ne

theorem norm_add_le {z u : Space d} (hz : z ∈ obox (0 : Space d) 8) (hu : u ∈ cbox (0 : Space d) 1) : ‖z + u‖ ≤ √d * 9 := by
  refine norm_le_of_forall_abs_le (by norm_num) fun i => ?_
  have h1 := hz i
  have h2 := hu i
  simp only [PiLp.zero_apply, sub_zero] at h1 h2
  rw [PiLp.add_apply]
  exact (abs_add_le _ _).trans (by linarith)

theorem bk_region {K : NoiseKernel d} {R : ℝ} (hR : IsKernelRadius K R) (n : ℕ) {z u : Space d} (hz : z ∈ obox (0 : Space d) 8) (hu : u ∈ cbox (0 : Space d) 1)
    {q : ℝ × Space d} (hq : q ∉ region d n R) : bk K n (z + u) q = 0 := by
  by_cases h1 : q.1 ∈ Ioo ((2 : ℝ) ^ (-(n : ℝ))) 1
  · refine bk_eq_zero hR n ?_
    have h2 : √d * 9 + R < ‖q.2‖ := by
      by_contra h
      exact hq ⟨h1, mem_closedBall_zero_iff.2 (not_lt.1 h)⟩
    have h3 := norm_add_le hz hu
    have h4 : ‖q.2‖ ≤ ‖z + u‖ + ‖z + u - q.2‖ := by
      have := norm_sub_le (z + u) (z + u - q.2); rwa [sub_sub_cancel] at this
    have h5 : R * q.1 ≤ R * 1 := mul_le_mul_of_nonneg_left h1.2.le (zero_le_one.trans hR.1)
    linarith
  · exact bk_of_notMem K n _ h1

theorem isFinite_graph {A : Set (Space d)} (hA : A ∈ segGraphs d) : IsFiniteMeasure ((H1 d).restrict A) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  have h := graphLen_lt_top 0 0 (f := fun _ => 0) continuous_const hA
  refine lt_of_le_of_lt ?_ h
  rw [graphLen, ← setLIntegral_one]
  exact lintegral_mono fun x => by simp [phiW]

end NonposCharge.Proofs.Mean
