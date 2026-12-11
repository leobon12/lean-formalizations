import PositiveQMetric.Field.ExponentBounds
import PositiveQMetric.Field.StationaryRealization

/-!
# Compact Gaussian tails for the fine field needed by I02

The fine term in the smoothing-scale decomposition is a rescaled copy of
the stationary convolution at depth zero. Its compact supremum has a
Gaussian tail by the already proved compact Gaussian Fernique theorem.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PositiveQMetric.Interfaces

/-- The actual stationary convolution restricted to a compact set has a
Gaussian exponential-square moment. This applies to the actual fine
distribution from the joint construction, with no error estimate assumed. -/
theorem i02_stationary_compact_fernique
    {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {F : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ F)
    (ρ : Mollifier d) (t : ℝ≥0) (V : TopologicalSpace.Compacts (Space d)) :
    ∃ c : ℝ, 0 < c ∧ Integrable
      (fun ω => Real.exp (c * ‖compactMollifiedField ρ (dyadicScale t) V (F ω)‖ ^ 2)) P := by
  have := hW.isProbabilityMeasure
  have : CompactSpace V := isCompact_iff_compactSpace.mp V.isCompact
  let X : Ω → C(V, ℝ) := compactMollifiedField ρ (dyadicScale t) V ∘ F
  let μ := P.map X
  have hX : Measurable X :=
    (measurable_compactMollifiedField ρ (dyadicScale t) V).comp hF.measurable
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have hG : IsGaussianProcess (fun x : V => fun f : C(V, ℝ) => f x) μ := by
    constructor
    intro I
    have hm : Measurable (fun f : C(V, ℝ) => I.restrict (fun x => f x)) :=
      measurable_pi_iff.mpr fun i => (continuous_eval_const i.1).measurable
    refine ⟨hm.aemeasurable, ?_⟩
    rw [Measure.map_map hm hX]
    exact (((isGaussianProcess_stationaryField hW K hF ρ t).comp_right
      (fun x : V => x.1)).hasGaussianLaw I).isGaussian_map
  have hzero : ∀ x : V, ∫ f : C(V, ℝ), f x ∂μ = 0 := by
    intro x
    rw [integral_map hX.aemeasurable
      (continuous_eval_const x).measurable.aestronglyMeasurable]
    change (∫ ω, F ω (mollifierTest ρ (dyadicScale t) x.1) ∂P) = 0
    rw [integral_congr_ae (hF.ae_pairing _), hW.integral_eq_zero]
  obtain ⟨c, hc, hint⟩ := compactGaussian_fernique μ hG hzero
  exact ⟨c, hc, hint.comp_aemeasurable hX.aemeasurable⟩

/-- A quantitative Gaussian compact-supremum tail for the source stationary
field, obtained from the proved exponential-square moment. -/
theorem i02_stationary_compact_tail
    {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {F : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ F)
    (ρ : Mollifier d) (t : ℝ≥0) (V : TopologicalSpace.Compacts (Space d)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ T : ℝ, 0 ≤ T →
      P {ω | T ≤ ‖compactMollifiedField ρ (dyadicScale t) V (F ω)‖} ≤
        ENNReal.ofReal (C * Real.exp (-c * T ^ 2)) := by
  have := hW.isProbabilityMeasure
  obtain ⟨c, hc, hint⟩ := i02_stationary_compact_fernique hW K hF ρ t V
  let C := ∫ ω, Real.exp (c * ‖compactMollifiedField ρ (dyadicScale t) V (F ω)‖ ^ 2) ∂P
  have hC : 1 ≤ C := by
    calc (1 : ℝ) = ∫ _ : Ω, (1 : ℝ) ∂P := by simp
      _ ≤ C := integral_mono (integrable_const _) hint fun ω =>
        Real.one_le_exp (by positivity)
  refine ⟨c, C, hc, by linarith, fun T hT => ?_⟩
  have ht := (hint.const_mul (Real.exp (-c * T ^ 2))).measure_le_integral
    (ae_of_all _ fun _ => by positivity)
    (s := {ω | T ≤ ‖compactMollifiedField ρ (dyadicScale t) V (F ω)‖}) (fun ω hω => ?_)
  · simpa only [integral_const_mul, mul_comm C] using ht
  · rw [← Real.exp_add]
    apply Real.one_le_exp
    have hsq := pow_le_pow_left₀ hT hω 2
    nlinarith

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i02_stationary_compact_fernique
#print axioms PositiveQMetric.Interfaces.i02_stationary_compact_tail
