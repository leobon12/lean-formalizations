import PositiveQMetric.Interfaces.I04Inputs
import PositiveQMetric.Interfaces.I02Reference
import PositiveQMetric.S04.AnnularLimit

/-!
# IF-04-c: the exponent input of interface I04 is a theorem

`I04UpperPointExponentInput p` (SV-02.9 with SV-04.4): for every noise kernel and every family of
actual sharp versions `H_n` on any white-noise space, the lower median `b_n` of the sharp reference
point distance `D_n(0,e₁;B₂(0))` has bounded normalized logarithms and
`limsup log b_n / (n log 2) = -(1 - ξ Q)`, with the literal `Q = Assembly.Q p` of (2.9).

Proof (no input, no `Q > 0`):
* IF-02's `i02_reference_bound_on` (Lemma 2.7 with Lemma 2.6 and (2.3), reference geometry):
  `|log b_n − log a_{2^{-n}}| ≤ C √(n+1)` for sharp versions at every real cutoff; the integer family
  of the input is reached through realization independence of the sharp quantiles
  (`HigherDimLFPP.IsBandVersion.lowerQuantile_lfppDistance_eq`);
* IF-02's `i02_exponent` (I02, proved): `log a_ε / log ε → χ = 1 − ξ Q` along `ε → 0`, read along
  `ε = 2^{-n}`;
* S04's numerical `normalized_limit_of_sqrt_log_error`.
So `log b_n/(n log 2) → −χ`: the limsup is a limit, and the boundedness clause follows.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology TopologicalSpace MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.Interfaces

open Assembly

/-- Dyadic physical scales tend to zero. -/
theorem i04c_tendsto_dyadicScale :
    Tendsto (fun n : ℕ => dyadicScale (n : ℝ≥0)) atTop smallScales := by
  apply tendsto_comap_iff.mpr
  have h : Tendsto (fun n : ℕ => ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, dyadicScale, NNReal.coe_natCast,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, inv_pow]

/-- `log a_{2^{-n}} / log 2 / n → −χ`, from the proved I02 exponent statement. -/
theorem i04c_dyadic_normalizer_limit (p : Parameters) :
    Tendsto (fun n : ℕ => Real.log (a p (dyadicScale (n : ℝ≥0))) / Real.log 2 / n)
      atTop (𝓝 (-χ p)) := by
  have h := ((i02_exponent p).comp i04c_tendsto_dyadicScale).neg
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hl : Real.log (dyadicScale (n : ℝ≥0)).1 = -((n : ℝ) * Real.log 2) := by
    have := log_inv_dyadicScale (n : ℝ≥0)
    rw [one_div, Real.log_inv, NNReal.coe_natCast] at this
    linarith
  simp only [Function.comp_apply, hl]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp

/-- **`I04UpperPointExponentInput` holds**, for every parameter (no `Q > 0` needed). -/
theorem I04UpperPointExponentInput_holds (p : Parameters) : I04UpperPointExponentInput p := by
  intro K Ω _ P W hW H hH
  have := hW.isProbabilityMeasure
  choose H' hH' using fun t : ℝ≥0 => exists_sharpVersion hW K t
  obtain ⟨C, hC, hcomp⟩ := i02_reference_bound_on p K hW H' hH'
  -- the reference median as a quantile of the law
  have hb : ∀ n : ℕ, i04SharpReference P p.ξ.1 H n =
      LQGMetric.lowerQuantile
        (P.map fun ω => HigherDimLFPP.lfppDistance p.d p.ξ.1 (fun z => H' (n : ℝ≥0) z ω))
        (2⁻¹ : ℝ≥0∞) := by
    intro n
    rw [i04SharpReference, HigherDimLQGMetric.l6a_lowerMedian_eq_lowerQuantile_map P _
      (HigherDimLFPP.measurable_lfppDistance (hH n).continuous (hH n).measurable p.ξ.1).aemeasurable]
    exact HigherDimLFPP.IsBandVersion.lowerQuantile_lfppDistance_eq (hH n) (hH' (n : ℝ≥0)) hW hW
      p.ξ.1 2⁻¹
  have herr : ∀ n : ℕ, |Real.log (i04SharpReference P p.ξ.1 H n) -
      Real.log (a p (dyadicScale (n : ℝ≥0)))| ≤ C * Real.sqrt ((n : ℝ) + 1) := by
    intro n
    have h := hcomp (n : ℝ≥0) 0 (by simp) (by simp)
    have he : (⟨((n : ℝ≥0) : ℝ) + 0, by simp⟩ : ℝ≥0) = (n : ℝ≥0) := by
      apply NNReal.eq
      change ((n : ℝ≥0) : ℝ) + 0 = ((n : ℝ≥0) : ℝ)
      exact add_zero _
    rw [he, NNReal.coe_natCast] at h
    rw [hb n]
    exact h
  have hlim : Tendsto (fun n : ℕ => Real.log (i04SharpReference P p.ξ.1 H n) / Real.log 2 / n)
      atTop (𝓝 (-χ p)) :=
    normalized_limit_of_sqrt_log_error herr (i04c_dyadic_normalizer_limit p)
  have hlim' : Tendsto (fun n : ℕ =>
      Real.log (i04SharpReference P p.ξ.1 H n) / (Real.log 2 * (n : ℝ))) atTop
      (𝓝 (-(1 - p.ξ.1 * Q p))) := by
    simpa only [div_div, χ] using hlim
  exact ⟨hlim'.isBoundedUnder_le, hlim'.limsup_eq⟩

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.I04UpperPointExponentInput_holds
