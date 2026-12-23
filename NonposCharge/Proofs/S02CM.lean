import NonposCharge.Defs.S02
import QuantumZipper.Proofs.Probability.CameronMartin

/-!
# The Cameron-Martin theorem for white noise (Theorem 2.2, `inp:CM`)

It is derived from the general Gaussian version `QuantumZipper.CameronMartin.map_tiltMeasure_path`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge

variable {d : ℕ}

/-- **Theorem 2.2** (`inp:CM`): for `v ∈ L²` the law of `W + v` has the density `exp(W(v) - ‖v‖²/2)` with respect to the law of `W`. The noise is the
family of its values `W(f)`, `f ∈ L²`, and `(W + v)(f) = W(f) + ⟨v, f⟩`; the laws are measures on `ℝ^{L²}` with the product `σ`-algebra. -/
theorem whiteNoise_cameronMartin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (v : WhiteNoiseIndex d) :
    P.map (fun ω f => W f ω + ⟪v, f⟫) =
      (P.map fun ω f => W f ω).withDensity fun w => ENNReal.ofReal (Real.exp (w v - ‖v‖ ^ 2 / 2)) := by
  classical
  have hm : Measurable fun ω (f : WhiteNoiseIndex d) => W f ω := measurable_pi_iff.2 hW.measurable
  have hshift : ∀ f, QuantumZipper.CameronMartin.covShift W P (Finsupp.single v 1) f = ⟪v, f⟫ := fun f => by
    rw [QuantumZipper.CameronMartin.covShift, Finsupp.support_single _ one_ne_zero, Finset.sum_singleton,
      Finsupp.single_eq_same, one_mul, QuantumZipper.CameronMartin.covK, hW.cov_eq, real_inner_comm]
  have hdens : ∀ ω, QuantumZipper.CameronMartin.tiltDensity W P (Finsupp.single v 1) ω =
      Real.exp (W v ω - ‖v‖ ^ 2 / 2) := fun ω => by
    rw [QuantumZipper.CameronMartin.tiltDensity, QuantumZipper.CameronMartin.comb,
      QuantumZipper.CameronMartin.covNorm, Finsupp.support_single _ one_ne_zero, Finset.sum_singleton,
      Finset.sum_singleton, Finsupp.single_eq_same, hshift, real_inner_self_eq_norm_sq, one_mul, one_mul]
  have h := QuantumZipper.CameronMartin.map_tiltMeasure_path hW.isGaussianProcess hW.measurable hW.integral_eq_zero
    (Finsupp.single v 1)
  simp only [hshift] at h
  rw [← h, QuantumZipper.CameronMartin.tiltMeasure]
  refine Measure.ext fun s hs => ?_
  have hg : Measurable fun w : WhiteNoiseIndex d → ℝ => ENNReal.ofReal (Real.exp (w v - ‖v‖ ^ 2 / 2)) :=
    (Real.measurable_exp.comp ((measurable_pi_apply v).sub_const _)).ennreal_ofReal
  rw [Measure.map_apply hm hs, withDensity_apply _ (hm hs), withDensity_apply _ hs, setLIntegral_map hs hg hm]
  exact lintegral_congr fun ω => by rw [hdens]; rfl

end NonposCharge
