import PositiveQMetric.Interfaces.I06Inputs
import PositiveQMetric.S10.RealRatios
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# I06: quantitative output from the outstanding section inputs

The stochastic inputs are listed individually in `I06Inputs`. Here the
already checked SV-10.10 flooring argument supplies real normalizer ratios,
and the exact parametrization `ε = 2⁻ᵗ` supplies every `0 < ε ≤ 1`.
No theorem in this module asserts that those analytic inputs are proved.
-/

set_option autoImplicit false
noncomputable section
open Set TopologicalSpace MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.Interfaces

open Assembly

/-- Every physical cutoff at most one has a nonnegative real dyadic time.
This includes the initial cutoff one; no integer rounding is used. -/
theorem i06_exists_dyadicScale (ε : Scale) (hε : ε.1 ≤ 1) :
    ∃ t : ℝ≥0, dyadicScale t = ε := by
  let t : ℝ≥0 := ⟨-Real.logb 2 ε.1,
    neg_nonneg.mpr (Real.logb_nonpos (by norm_num) ε.2.le hε)⟩
  refine ⟨t, Subtype.ext ?_⟩
  change (2 : ℝ) ^ (-(-Real.logb 2 ε.1)) = ε.1
  rw [neg_neg, Real.rpow_logb (by norm_num) (by norm_num) ε.2]

/-- A finite extended bound can be enlarged to a strictly positive real
bound without interpreting an infinite value as a real number. -/
private theorem finite_bound (K : ℝ≥0∞) (hK : K < ∞) :
    ∃ C : ℝ, 0 < C ∧ K ≤ ENNReal.ofReal C := by
  refine ⟨K.toReal + 1, by positivity, ?_⟩
  calc
    K = ENNReal.ofReal K.toReal := (ENNReal.ofReal_toReal hK.ne).symm
    _ ≤ ENNReal.ofReal (K.toReal + 1) := ENNReal.ofReal_le_ofReal (by linarith)

/-- The real-ratio part of I06, reusing the checked SV-10.10 adapter.
Only positivity from I01 is needed in this deterministic conversion. -/
theorem i06_real_normalizer_ratios (p : Parameters)
    (hNormalizer : NormalizerStatement p)
    (hInteger : I06IntegerNormalizerRatiosInput p)
    (hFractional : I06FractionalNormalizerBridgeInput p) :
    ∀ η : ℝ, 0 < η → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ s t : ℝ≥0, s ≤ t →
        c * (2 : ℝ) ^ ((χ p - η) * (t - s)) ≤
            a p (dyadicScale s) / a p (dyadicScale t) ∧
        a p (dyadicScale s) / a p (dyadicScale t) ≤
            C * (2 : ℝ) ^ ((χ p + η) * (t - s)) := by
  intro η hη
  obtain ⟨clo, chi, hclo, hchi, hint⟩ := hInteger η hη
  obtain ⟨k, K, hk, hK, hfrac⟩ := hFractional
  let b : ℝ → ℝ := fun t => a p
    ⟨(2 : ℝ) ^ (-t), Real.rpow_pos_of_pos (by norm_num) _⟩
  have hb : ∀ t : ℝ, 0 ≤ t → 0 < b t := fun _ _ => hNormalizer.1 _
  have hf : ∀ (n : ℕ) (θ : ℝ), 0 ≤ θ → θ ≤ 1 →
      k * b n ≤ b ((n : ℝ) + θ) ∧ b ((n : ℝ) + θ) ≤ K * b n := by
    intro n θ hθ hθ₁
    exact hfrac n ⟨θ, hθ⟩ hθ₁
  obtain ⟨c, C, hc, hC, hreal⟩ := s10_real_ratios_of_fractional_bridge b hb
    hk hK hclo hchi hf hint
  exact ⟨c, C, hc, hC, fun s t hst => hreal s t s.2 hst⟩

/-- I06, conditional on the four named section-result contracts in
`I06Inputs`. The positive-Q range is the source's standing hypothesis.
I01–I05 remain exactly the predecessors in `QuantitativeOutputStatement`;
the other predecessors are used by the outstanding stochastic producers,
whereas the deterministic ratio adapter itself uses I01's positivity. -/
theorem i06_holds (p : Parameters) (_hQ : 0 < Q p)
    (hInteger : I06IntegerNormalizerRatiosInput p)
    (hFractional : I06FractionalNormalizerBridgeInput p)
    (hInverse : I06InverseCrossingMomentsInput p)
    (hEndpoint : I06EndpointMomentsInput p) :
    QuantitativeOutputStatement p := by
  intro hNormalizer _hExponent _hAnnular _hPoint _hComparison
  refine ⟨i06_real_normalizer_ratios p hNormalizer hInteger hFractional, ?_, ?_⟩
  · intro A q hq
    obtain ⟨K, hK, hbound⟩ := hInverse A q hq
    obtain ⟨C, hC, hKC⟩ := finite_bound K hK
    refine ⟨C, hC, ?_⟩
    intro ε hε
    obtain ⟨t, rfl⟩ := i06_exists_dyadicScale ε hε
    exact (hbound t).trans hKC
  · obtain ⟨q, β, hq, hβ, hpoint, hlocal⟩ := hEndpoint
    refine ⟨q, β, hq, hβ, ?_, ?_⟩
    · intro U hU x y hx hy
      obtain ⟨K, hK, hbound⟩ := hpoint U hU x y hx hy
      obtain ⟨C, hC, hKC⟩ := finite_bound K hK
      refine ⟨C, hC, ?_⟩
      intro ε hε
      obtain ⟨t, rfl⟩ := i06_exists_dyadicScale ε hε
      exact (hbound t).trans hKC
    · intro U hU K hK hKU
      obtain ⟨C, r, hC, hr, hbound⟩ := hlocal U hU K hK hKU
      refine ⟨C, r, hC, hr, ?_⟩
      intro ε hε x hx y hy hxy
      obtain ⟨t, rfl⟩ := i06_exists_dyadicScale ε hε
      exact hbound t x hx y hy hxy

end PositiveQMetric.Interfaces
