import PositiveQMetric.Field.Mollifier
import HigherDimLQGMetric.LGF.Density
import HigherDimLQGMetric.LGF.Exists
import HigherDimLQGMetric.LGF.Law

/-! # Arbitrary-kernel white-noise vectors of mean-zero test functions

The all-scale covariance theorem of HigherDimLFPP already allows every admissible kernel.
These adapters retain that parameter instead of specializing it to `kappa0`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace PositiveQMetric

abbrev ZeroMeanTest (d : ℕ) := HigherDimLQGMetric.TestRd0 d

theorem allScale_pairable {d : ℕ} [NeZero d] (K : NoiseKernel d)
    {f : Space d → ℝ} {M D : ℝ} (hf : HigherDimLQGMetric.IsBddSupp f M D)
    (hf0 : ∫ x, f x = 0) :
    HigherDimLFPP.IsPairable K.1 (Ioi 0) (HigherDimLQGMetric.posM f)
      (HigherDimLQGMetric.posM (-f)) := by
  have := HigherDimLQGMetric.isFiniteMeasure_posM hf
  have := HigherDimLQGMetric.isFiniteMeasure_posM hf.neg
  exact (HigherDimLFPP.scaleCov_eq_logCov K.2
    (HigherDimLQGMetric.posM_real_univ_eq hf hf0)
    (HigherDimLQGMetric.posM_real_univ_eq hf hf0)
    (HigherDimLQGMetric.logPairable_posM hf hf)).1

theorem test_allScale_pairable {d : ℕ} [NeZero d] (K : NoiseKernel d) (φ : ZeroMeanTest d) :
    HigherDimLFPP.IsPairable K.1 (Ioi 0) (HigherDimLQGMetric.posM φ.1)
      (HigherDimLQGMetric.posM (-(φ.1 : Space d → ℝ))) := by
  obtain ⟨M, D, hφ⟩ := HigherDimLQGMetric.exists_isBddSupp_testOn φ.1
  exact allScale_pairable K hφ φ.2

/-- The all-scale stochastic integrand for a mean-zero test, with proved integrability. -/
def testNoiseVector {d : ℕ} [NeZero d] (K : NoiseKernel d) (φ : ZeroMeanTest d) : WhiteNoiseIndex d :=
  (test_allScale_pairable K φ).toLp _

theorem testNoiseVector_eq_bandVecM {d : ℕ} [NeZero d] (K : NoiseKernel d) (φ : ZeroMeanTest d) :
    testNoiseVector K φ = HigherDimLFPP.bandVecM K.1 (Ioi 0)
      (HigherDimLQGMetric.posM φ.1) (HigherDimLQGMetric.posM (-(φ.1 : Space d → ℝ))) := by
  rw [HigherDimLFPP.bandVecM, dite_eq_left (test_allScale_pairable K φ)]
  rfl

theorem inner_testNoiseVector {d : ℕ} [NeZero d] (K : NoiseKernel d) (φ ψ : ZeroMeanTest d) :
    ⟪testNoiseVector K φ, testNoiseVector K ψ⟫ = HigherDimLQGMetric.logCovRd φ.1 ψ.1 := by
  obtain ⟨M, D, hφ⟩ := HigherDimLQGMetric.exists_isBddSupp_testOn φ.1
  obtain ⟨M', D', hψ⟩ := HigherDimLQGMetric.exists_isBddSupp_testOn ψ.1
  have := HigherDimLQGMetric.isFiniteMeasure_posM hφ
  have := HigherDimLQGMetric.isFiniteMeasure_posM hφ.neg
  have := HigherDimLQGMetric.isFiniteMeasure_posM hψ
  have := HigherDimLQGMetric.isFiniteMeasure_posM hψ.neg
  rw [testNoiseVector_eq_bandVecM, testNoiseVector_eq_bandVecM]
  change HigherDimLFPP.scaleCov K.1 (Ioi 0) _ _ _ _ = _
  rw [(HigherDimLFPP.scaleCov_eq_logCov K.2
    (HigherDimLQGMetric.posM_real_univ_eq hφ φ.2)
    (HigherDimLQGMetric.posM_real_univ_eq hψ ψ.2)
    (HigherDimLQGMetric.logPairable_posM hφ hψ)).2.2,
    HigherDimLQGMetric.logCov_posM hφ hψ,
    HigherDimLQGMetric.logCovRd_eq_logCovF hφ hψ]

/-- Smooth-test anchoring is only an intermediate pinning, before adding the source correction. -/
def smoothPinnedTest {d : ℕ} (φ : Test d) : ZeroMeanTest d :=
  HigherDimLQGMetric.subMean (HigherDimLQGMetric.integral_theta (d := d)) φ

theorem smoothPinnedTest_apply {d : ℕ} (φ : Test d) (x : Space d) :
    (smoothPinnedTest φ).1 x = HigherDimLQGMetric.subTheta φ x := rfl

end PositiveQMetric
