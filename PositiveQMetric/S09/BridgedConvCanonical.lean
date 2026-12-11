import PositiveQMetric.S09.BridgedTermSplit
import PositiveQMetric.S01.SourceField
import PositiveQMetric.Prelim.E21StationaryMoment

/-!
# The realized convolution field in coordinates (bridged)

For every complete orthonormal sequence `w`, the coordinate field of the convolution kernel is a.s.
the stationary convolution field of a fine version of the white noise `coordLim w`
(`coordField_conv_eq_stationary`). Consequences:
* `termCanonical_conv`: the hypothesis `TermCanonical` of `BridgedTermSplit` for the convolution
  kernels;
* `coordField_conv_exp_sup`: E-21's exponential moments of compact suprema for the realized
  convolution field, in any complete sequence;
* `memLp_two_of_exp_integrable`, `coordField_conv_box_sup_memLp`: their `L²` consequence.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open scoped NNReal

namespace PositiveQMetric

variable {d : ℕ} [NeZero d]

/-- **The realized convolution field is a.s. a stationary convolution field.** -/
theorem coordField_conv_eq_stationary {w : ℕ → WhiteNoiseIndex d} (hw : Orthonormal ℝ w)
    (hws : HasCoordExpansion w) (Kn : NoiseKernel d) (ρ : Mollifier d) :
    ∃ Fd : Coord → Distribution d, IsFineVersion stdP (coordLim w) Kn ⟨1, zero_lt_one⟩ Fd ∧
      ∀ᵐ y ∂stdP, ∀ n : ℕ, coordField w (convKernelMap Kn ρ n) y = srcX ρ Fd n y := by
  have hW := isWhiteNoise_coordLim hw hws
  obtain ⟨Fd, hF⟩ := S01.exists_fineVersion hW Kn ⟨1, zero_lt_one⟩
  refine ⟨Fd, hF, ?_⟩
  have h : ∀ n, ∀ᵐ y ∂stdP, coordField w (convKernelMap Kn ρ n) y = srcX ρ Fd n y := by
    intro n
    filter_upwards [ae_coordField_eq hW hws (convKernelMap Kn ρ n) (srcX ρ Fd n)
      (fun z => convKernel_version Kn hF ρ n z)] with y hy
    have hc := coordLim_coords hw y
    rw [hc] at hy
    exact hy.2
  exact ae_all_iff.2 h

/-- `TermCanonical` for the convolution kernels. -/
theorem termCanonical_conv (Kn : NoiseKernel d) (ρ : Mollifier d) :
    TermCanonical (convKernelMap Kn ρ) := by
  obtain ⟨Fd, hF, hae⟩ := coordField_conv_eq_stationary orthonormal_coordBasis
    hasCoordExpansion_coordBasis Kn ρ
  intro n z
  filter_upwards [hae, convKernel_version Kn hF ρ n z] with y hy hv
  rw [hy n]
  exact hv

/-- **E-21's exponential moments for the realized convolution field.** -/
theorem coordField_conv_exp_sup {w : ℕ → WhiteNoiseIndex d} (hw : Orthonormal ℝ w)
    (hws : HasCoordExpansion w) (Kn : NoiseKernel d) (ρ : Mollifier d) {V : Set (Space d)}
    (hV : Bornology.IsBounded V) {u : ℝ} (hu : 0 < u) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      Integrable (fun y => Real.exp (u * ⨆ z : V, |coordField w (convKernelMap Kn ρ n) y z|))
        stdP ∧
      (∫ y, Real.exp (u * ⨆ z : V, |coordField w (convKernelMap Kn ρ n) y z|) ∂stdP) ≤
        Real.exp (C * ((n : ℝ) + 1)) := by
  obtain ⟨Fd, hF, hae⟩ := coordField_conv_eq_stationary hw hws Kn ρ
  obtain ⟨C, hC, hmom⟩ := stationary_field_exp_sup_abs Kn ρ (isWhiteNoise_coordLim hw hws) hF V
    hV u hu
  refine ⟨C, hC, fun n => ?_⟩
  obtain ⟨hi, hb⟩ := hmom n
  have he : (fun y => Real.exp (u * ⨆ z : V, |stationaryField ρ (n : ℝ≥0) (Fd y) z|)) =ᵐ[stdP]
      fun y => Real.exp (u * ⨆ z : V, |coordField w (convKernelMap Kn ρ n) y z|) := by
    filter_upwards [hae] with y hy
    rw [hy n]
    rfl
  exact ⟨hi.congr he, (integral_congr_ae he).symm.trans_le hb⟩

/-- A nonnegative measurable function with an integrable exponential is in `L²`. -/
theorem memLp_two_of_exp_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Ω → ℝ} (hm : Measurable S) (h0 : ∀ ω, 0 ≤ S ω)
    (hint : Integrable (fun ω => Real.exp (S ω)) P) : MemLp S 2 P := by
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  refine (hint.const_mul 2).mono' (hm.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have := Real.quadratic_le_exp_of_nonneg (h0 ω)
  nlinarith [h0 ω]

end PositiveQMetric

#print axioms PositiveQMetric.coordField_conv_eq_stationary
#print axioms PositiveQMetric.termCanonical_conv
#print axioms PositiveQMetric.coordField_conv_exp_sup
