import PositiveQMetric.Field.Realization
import HigherDimLQGMetric.Sharp.W2Gaussian
import LQGMetric.Field.CircleAvgIndep

/-! # Gaussian spherical pairing and its finite variance -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
namespace PositiveQMetric
open HigherDimLQGMetric

/-- The spherical pairing is the actual almost-sure limit of smooth pairings. For a centered
Gaussian distribution, that limit is centered Gaussian and has a finite second moment. -/
theorem gaussian_sphere_pairing {d : ℕ} (hd : 2 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {H : Ω → Distribution d} (hH : IsWholeSpaceLGF H P)
    (hG : IsGaussianProcess (fun (φ : Test d) ω => H ω φ) P)
    (h0 : ∀ φ : Test d, ∫ ω, H ω φ ∂P = 0) (r : Scale) (z : Space d) :
    HasGaussianLaw (fun ω => sphereAvg (H ω) r.1 z) P ∧
      (∫ ω, sphereAvg (H ω) r.1 z ∂P) = 0 ∧
      MemLp (fun ω => sphereAvg (H ω) r.1 z) 2 P := by
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => H ω (sphMol ((2 : ℝ) ^ n)⁻¹ z r.1))
      atTop (𝓝 (sphereAvg (H ω) r.1 z)) := by
    filter_upwards [hH.ae_exists_tendsto_sphereAvgSeq hd r.2 z] with ω hω
    have ht := tendsto_sphereAvgSeq_sphereAvg hω
    change Tendsto (fun n => sphereAvgSeq (H ω) r.1 z n) atTop
      (𝓝 (sphereAvg (H ω) r.1 z)) at ht
    simpa only [sphereAvgSeq_eq_apply_sphMol] using ht
  obtain ⟨hGauss, hmean, -⟩ := LQGMetric.CircleAvgIndep.gaussian_of_ae_tendsto
    (fun n => hG.hasGaussianLaw_eval (sphMol ((2 : ℝ) ^ n)⁻¹ z r.1))
    (fun n => h0 _) ((measurable_sphereAvg_left r.1 z).comp hH.measurable).aemeasurable hlim
  exact ⟨hGauss, hmean, hGauss.memLp_two⟩

/-- A Gaussian upper tail for the spherical pairing, including the degenerate case. -/
theorem gaussian_sphere_pairing_tail {d : ℕ} (hd : 2 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {H : Ω → Distribution d} (hH : IsWholeSpaceLGF H P)
    (hG : IsGaussianProcess (fun (φ : Test d) ω => H ω φ) P)
    (h0 : ∀ φ : Test d, ∫ ω, H ω φ ∂P = 0) (r : Scale) (z : Space d) :
    ∃ v : ℝ, 0 < v ∧ ∀ t : ℝ, 0 ≤ t →
      P {ω | t < |sphereAvg (H ω) r.1 z|} ≤
        ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * v))) := by
  obtain ⟨hGauss, hmean, -⟩ := gaussian_sphere_pairing hd hH hG h0 r z
  let v := 1 + Var[fun ω => sphereAvg (H ω) r.1 z; P]
  have hv : 0 < v := by dsimp [v]; linarith [variance_nonneg (fun ω => sphereAvg (H ω) r.1 z) P]
  refine ⟨v, hv, fun t ht => ?_⟩
  have hb := w2_gaussian_abs_tail hGauss hmean
    (V := v) (T := t) (s := t / v) (by dsimp [v]; linarith) (div_nonneg ht hv.le)
  convert hb using 2 <;> congr 2 <;> field_simp <;> ring

end PositiveQMetric
