import PositiveQMetric.Prelim.E24Kernel
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Positive convolution preserves the actual coarse kernel estimates. A
probability measure includes both a positive mollifier and the sharp case. -/

noncomputable section

open MeasureTheory Set Filter HigherDimLFPP
open scoped RealInnerProductSpace

namespace PositiveQMetric

theorem e24_coarse_continuous {d : ℕ} (K : NoiseKernel d) (c : Scale) :
    Continuous (fun p : Rd d × Rd d => e24CoarseVector K c p.1 p.2) := by
  obtain ⟨H, hH, hn⟩ := e24_coarse_norm_le K
  have hc0 := c.2
  have hx (z : Rd d) : LipschitzWith ⟨H / c.1, by positivity⟩
      (fun x => e24CoarseVector K c x z) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, e24_coarse_sub, dist_eq_norm]
    change ‖e24CoarseVector K c x y‖ ≤ (H / c.1) * ‖x-y‖
    exact (hn c x y).trans_eq (by ring)
  have he (x z : Rd d) : e24CoarseVector K c x z =
      e24CoarseVector K c x 0 - e24CoarseVector K c z 0 := (e24_coarse_sub K c x z 0).symm
  have hcont := ((hx 0).continuous.comp continuous_fst).sub ((hx 0).continuous.comp continuous_snd)
  convert hcont using 1
  funext p
  exact he p.1 p.2

theorem e24_coarse_integrable_shift {d : ℕ} (K : NoiseKernel d) (c : Scale)
    (μ : Measure (Rd d)) [IsProbabilityMeasure μ] (x z : Rd d) :
    Integrable (fun v => e24CoarseVector K c (x-v) (z-v)) μ := by
  obtain ⟨H, hH, hn⟩ := e24_coarse_norm_le K
  apply Integrable.of_bound ((e24_coarse_continuous K c).comp
    ((continuous_const.sub continuous_id).prodMk (continuous_const.sub continuous_id))).aestronglyMeasurable
    (H * ‖x-z‖ / c.1)
  exact ae_of_all _ fun v => by
    change ‖e24CoarseVector K c (x-v) (z-v)‖ ≤ _
    simpa only [sub_sub_sub_cancel_right] using hn c (x-v) (z-v)

/-- Averaged coarse increment. For a mollifier μ this is the exact convolution
of the source increment kernel; μ=δ₀ is the sharp coarse increment. -/
def e24AveragedCoarse {d : ℕ} (K : NoiseKernel d) (c : Scale)
    (μ : ProbabilityMeasure (Rd d)) (x z : Rd d) : WN d :=
  ∫ v, e24CoarseVector K c (x-v) (z-v) ∂(μ : Measure (Rd d))

@[simp] theorem e24_averaged_self {d : ℕ} (K : NoiseKernel d) (c : Scale)
    (μ : ProbabilityMeasure (Rd d)) (x : Rd d) : e24AveragedCoarse K c μ x x = 0 := by
  simp [e24AveragedCoarse, e24CoarseVector, bandVecM_self]

theorem e24_averaged_sub {d : ℕ} (K : NoiseKernel d) (c : Scale)
    (μ : ProbabilityMeasure (Rd d)) (x y z : Rd d) :
    e24AveragedCoarse K c μ x z - e24AveragedCoarse K c μ y z =
      e24AveragedCoarse K c μ x y := by
  rw [e24AveragedCoarse, e24AveragedCoarse,
    ← integral_sub (e24_coarse_integrable_shift K c μ x z) (e24_coarse_integrable_shift K c μ y z)]
  simp_rw [e24_coarse_sub]
  rfl

theorem e24_averaged_sharp {d : ℕ} (K : NoiseKernel d) (c : Scale) (x z : Rd d) :
    e24AveragedCoarse K c (Measure.dirac 0).toProbabilityMeasure x z = e24CoarseVector K c x z := by
  simp [e24AveragedCoarse]

/-- The integrated translation estimate is uniform in the mollification
measure. Positivity and total mass one are the only smoothing facts used. -/
theorem e24_averaged_norm_le {d : ℕ} (K : NoiseKernel d) :
    ∃ H : ℝ, 0 < H ∧ ∀ (c : Scale) (μ : ProbabilityMeasure (Rd d)) (x z : Rd d),
      ‖e24AveragedCoarse K c μ x z‖ ≤ H * ‖x-z‖ / c.1 := by
  obtain ⟨H, hH, hn⟩ := e24_coarse_norm_le K
  refine ⟨H, hH, fun c μ x z => ?_⟩
  exact (norm_integral_le_integral_norm _).trans
    ((integral_mono (e24_coarse_integrable_shift K c μ x z).norm
      (integrable_const _) (fun v => by
        simpa only [sub_sub_sub_cancel_right] using hn c (x-v) (z-v))).trans_eq (by simp))

/-- The absolute cross-covariance estimate survives two possibly different
positive convolutions, including sharp/mollified mixed pairs. -/
theorem e24_averaged_inner_bound {d : ℕ} (K : NoiseKernel d) :
    ∃ A : ℝ, 0 < A ∧ ∀ (c c' : Scale) (μ ν : ProbabilityMeasure (Rd d)) (x z y w : Rd d),
      |⟪e24AveragedCoarse K c μ x z, e24AveragedCoarse K c' ν y w⟫| ≤
        A * ‖x-z‖ * ‖y-w‖ / (max c.1 c'.1)^2 := by
  obtain ⟨A, hA, hi⟩ := e24_coarse_inner_bound K
  refine ⟨A, hA, fun c c' μ ν x z y w => ?_⟩
  let M := A * ‖x-z‖ * ‖y-w‖ / (max c.1 c'.1)^2
  have hb (u v : Rd d) :
      |⟪e24CoarseVector K c (x-u) (z-u), e24CoarseVector K c' (y-v) (w-v)⟫| ≤ M := by
    simpa only [sub_sub_sub_cancel_right] using hi c c' (x-u) (z-u) (y-v) (w-v)
  have hv (u : Rd d) :
      |⟪e24CoarseVector K c (x-u) (z-u), e24AveragedCoarse K c' ν y w⟫| ≤ M := by
    change |⟪e24CoarseVector K c (x-u) (z-u),
      ∫ v, e24CoarseVector K c' (y-v) (w-v) ∂(ν : Measure (Rd d))⟫| ≤ M
    rw [← integral_inner (e24_coarse_integrable_shift K c' ν y w)]
    refine abs_integral_le_integral_abs.trans ?_
    have hint := (e24_coarse_integrable_shift K c' ν y w).const_inner (𝕜 := ℝ)
      (e24CoarseVector K c (x-u) (z-u))
    exact (integral_mono hint.abs (integrable_const _) (hb u)).trans_eq (by simp [M])
  rw [real_inner_comm]
  change |⟪e24AveragedCoarse K c' ν y w,
    ∫ u, e24CoarseVector K c (x-u) (z-u) ∂(μ : Measure (Rd d))⟫| ≤ M
  rw [← integral_inner (e24_coarse_integrable_shift K c μ x z)]
  refine abs_integral_le_integral_abs.trans ?_
  exact (integral_mono
    ((e24_coarse_integrable_shift K c μ x z).const_inner (𝕜 := ℝ) _).abs
    (integrable_const _) (fun u => by rw [real_inner_comm]; exact hv u)).trans_eq (by simp [M])

#print axioms e24_averaged_norm_le
#print axioms e24_averaged_inner_bound

end PositiveQMetric
