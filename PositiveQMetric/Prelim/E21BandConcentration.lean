import HigherDimLQGMetric.DGZ.Concentration

/-! Lemma 2.4 specialized to sup-Lipschitz functionals of sharp band fields.
This reuses the field vocabulary that F-0 can directly specialize. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set
open HigherDimLFPP

namespace PositiveQMetric

/-- Gaussian concentration for any compact-region sup-Lipschitz functional
of a continuous white-noise band field. The variance factor is exactly
`L² log(b/a)`. In particular there is no Q assumption. -/
theorem gaussian_concentration_band
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WN d → Ω → ℝ} {κ : Rd d → ℝ} {a b : ℝ}
    {X : Rd d → Ω → ℝ}
    (hκ : IsLFPPKernel κ) (hW : IsWhiteNoise P W)
    (ha : 0 < a) (hab : a ≤ b) (hX : IsBandVersion P W κ a b X)
    {K : Set (Rd d)} (hK : IsCompact K)
    {F : (Rd d → ℝ) → ℝ} {L : ℝ}
    (hF : HigherDimLQGMetric.DGZ.IsSupLipschitzOn K L F)
    {u : ℝ} (hu : 0 ≤ u) :
    P {ω | u ≤ |F (fun z => X z ω) - ∫ ω', F (fun z => X z ω') ∂P|} ≤
      ENNReal.ofReal (2 * Real.exp (-u ^ 2 / (2 * L ^ 2 * Real.log (b / a)))) := by
  exact HigherDimLQGMetric.DGZ.measure_abs_sub_integral_ge_le_of_isSupLipschitzOn
    hκ hW ha hab hX hK hF hu

end PositiveQMetric

#print axioms PositiveQMetric.gaussian_concentration_band
