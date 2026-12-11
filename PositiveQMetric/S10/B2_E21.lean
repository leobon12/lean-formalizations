import PositiveQMetric.S10.FractionalConcrete
import PositiveQMetric.Prelim.E21SharpMoment
import PositiveQMetric.S03.SourceBridge

/-!
# §10's input `E21RealDepthSupMomentInput`, proved for the actual sharp fields

Packet PR-SV-10-B2 (actual-field instantiation of §10). §10's named input
`E21RealDepthSupMomentInput` (`S10/FractionalConcrete.lean`; producing step SV-02.3–02.6 /
E-21, Lemma 2.5(1), text lines 355–369: "On fixed bounded regions, field supremum exponential
moments grow exponentially in `m`") asks, at **every real depth** `t ≥ 0`, for
`E exp(u sup_{cbox(0,r)} |H_t|) ≤ exp(C(t+1))`.

For the actual sharp fields `H_t = sourceSharp Hs` (continuous versions of the white-noise
integral (2.1) on the band `(2^{-t},1)`, F-0's `IsSharpVersion`) this is E-21's landed
`sharp_field_exp_sup_abs` (`Prelim/E21SharpMoment.lean`), which is stated for an arbitrary
lower scale `a ∈ (0,1]` with the bound `exp(C(log(1/a)+1))`; at `a = 2^{-t}`,
`log(1/a) = t log 2 ≤ t`. No input.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set
open HigherDimLFPP.DGZ (cbox)
open scoped ENNReal NNReal

namespace PositiveQMetric

/-- **`E21RealDepthSupMomentInput` for the actual sharp fields, no input.** For every white
noise, kernel and family of continuous sharp versions `H_t` (every real `t ≥ 0`), the
two-sided supremum of `H_t` on every cube `cbox(0,r)` has exponential moments at most
`exp(C(t+1))`, with `C` depending only on `u, r` and the kernel. -/
theorem s10b2_e21RealDepthSupMoment_source {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Hs : ℝ≥0 → Space d → Ω → ℝ}
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) :
    E21RealDepthSupMomentInput P (sourceSharp Hs fun k => (hH k).continuous) := by
  intro u r hu hr
  obtain ⟨C, hC, hbound⟩ := sharp_field_exp_sup_abs K.2 hr.le hu
  refine ⟨C, hC, fun t => ?_⟩
  obtain ⟨hint, hle⟩ := hbound hW (dyadicScale t).2 (dyadicScale_le_one t) (hH t) (0 : Space d)
  refine ⟨hint, hle.trans (Real.exp_le_exp.mpr ?_)⟩
  rw [log_inv_dyadicScale]
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have ht : (0 : ℝ) ≤ t := t.2
  have : (t : ℝ) * Real.log 2 ≤ t := by
    calc (t : ℝ) * Real.log 2 ≤ t * 1 := mul_le_mul_of_nonneg_left hl2 ht
      _ = t := mul_one _
  nlinarith

end PositiveQMetric

#print axioms PositiveQMetric.s10b2_e21RealDepthSupMoment_source
