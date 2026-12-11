import PositiveQMetric.Prelim.E22CutoffTransfer

/-! # A field-error event transfers LFPP point quantiles

An adapter used by Lemma 2.7. It proves the distance/quantile consequence
of a field-error estimate, without assuming a quantile comparison.
The field-error estimate itself is the input from Lemma 2.6.
-/

set_option autoImplicit false

open MeasureTheory Set
open HigherDimLFPP HigherDimLFPP.Conc
open scoped ENNReal

namespace PositiveQMetric

/-- A uniform field error on U controls the same fixed quantile of its
actual LFPP point distance. U may be nonconvex; no Q is involved. -/
theorem e22_lfpp_quantile_of_field_error
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WN d → Ω → ℝ} {κ : Rd d → ℝ} {a b ξ : ℝ}
    {X Z : Rd d → Ω → ℝ}
    (hκ : IsLFPPKernel κ) (hW : IsWhiteNoise P W)
    (ha : 0 < a) (hab : a < b) (hX : IsBandVersion P W κ a b X)
    (hZc : ∀ ω, Continuous fun z => Z z ω) (hZm : ∀ z, Measurable (Z z))
    {U : Set (Rd d)} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {x y : Rd d} (hxy : x ≠ y) (hj : PcwJoined U x y) (hξ : 0 < ξ)
    {M : ℝ} (hM : 0 ≤ M) {δ : ℝ≥0∞}
    (herror : P {ω | ∃ z ∈ U, M < |Z z ω - X z ω|} ≤ δ)
    {p lo hi : ℝ≥0∞} (hp0 : 0 < p) (hp1 : p < 1)
    (hlo0 : 0 < lo) (hlo1 : lo < 1) (hhi0 : 0 < hi) (hhi1 : hi < 1)
    (hlevels_upper : p + δ ≤ hi) (hlevels_lower : lo + δ < p) :
    |Real.log (LQGMetric.lowerQuantile
        (P.map fun ω => lfppDistOn ξ (fun z => Z z ω) U x y) p) -
      Real.log (LQGMetric.lowerQuantile
        (P.map fun ω => lfppDistOn ξ (fun z => X z ω) U x y) p)| ≤
        ξ * M + ξ * Real.sqrt (Real.log (b / a)) *
          (quantileConst lo.toReal + quantileConst hi.toReal +
            2 * quantileConst p.toReal) := by
  have := hW.isProbabilityMeasure
  have hσ : 0 < ξ * Real.sqrt (Real.log (b / a)) :=
    mul_pos hξ (Real.sqrt_pos.mpr (Real.log_pos ((one_lt_div ha).mpr hab)))
  have hσsq : 2 * (ξ * Real.sqrt (Real.log (b / a))) ^ 2 =
      2 * ξ ^ 2 * Real.log (b / a) := by
    rw [mul_pow, Real.sq_sqrt (Real.log_nonneg ((one_le_div ha).mpr hab.le))]
    ring
  refine e22_log_quantile_cutoff_transfer
    (m := ∫ ω, Real.log (lfppDistOn ξ (fun z => X z ω) U x y) ∂P)
    (measurable_lfppDistOn hZc hZm hU ξ x y).aemeasurable
    (measurable_lfppDistOn hX.continuous hX.measurable hU ξ x y).aemeasurable
    (ae_of_all _ fun ω => lfppDistOn_pos (hZc ω) hxy hj)
    (ae_of_all _ fun ω => lfppDistOn_pos (hX.continuous ω) hxy hj)
    herror (mul_nonneg hξ.le hM) ?_ ?_
    hp0 hp1 hlo0 hlo1 hhi0 hhi1 hlevels_upper hlevels_lower hσ ?_
  · intro ω hω
    have hsup : ∀ z ∈ U, |Z z ω - X z ω| ≤ M := by
      intro z hz
      exact not_lt.mp fun h => hω ⟨z, hz, h⟩
    simpa only [abs_of_pos hξ] using
      (lfppDistOn_le_exp_mul (ζ := ξ) (V := U) (x := x) (y := y)
        (hZc ω) (hX.continuous ω) hsup)
  · intro ω hω
    have hsup : ∀ z ∈ U, |X z ω - Z z ω| ≤ M := by
      have hsup' : ∀ z ∈ U, |Z z ω - X z ω| ≤ M := by
        intro z hz
        exact not_lt.mp fun h => hω ⟨z, hz, h⟩
      intro z hz
      rw [abs_sub_comm]
      exact hsup' z hz
    have hcomp := lfppDistOn_le_exp_mul (ζ := ξ) (V := U) (x := x) (y := y)
      (hX.continuous ω) (hZc ω) hsup
    rw [abs_of_pos hξ] at hcomp
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    exact hcomp
  · intro t ht
    rw [hσsq]
    exact hX.measure_abs_log_lfppDistOn_sub_ge_le hκ hW ha hab.le ξ hUb hj.mem_left y ht

end PositiveQMetric

#print axioms PositiveQMetric.e22_lfpp_quantile_of_field_error
