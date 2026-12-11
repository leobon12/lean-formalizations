import PositiveQMetric.Field.LFPP
import HigherDimLFPP.Exist.Quantile
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Positivity at a finite cutoff

SV-07.1, (7.1), paper text lines 1498–1506. The positive moment
root is justified only after integrability of the power is supplied.
The point-distance specialization uses the actual joined reference cube.
-/

noncomputable section
open MeasureTheory Set

namespace PositiveQMetric

theorem positive_moment_root {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ : ∀ᵐ ω ∂P, 0 < Z ω) {p : ℝ}
    (hfinite : Integrable (fun ω => (Z ω) ^ p) P) :
    0 < (∫ ω, (Z ω) ^ p ∂P) ^ (1 / p) := by
  have hpow : ∀ᵐ ω ∂P, 0 < (Z ω) ^ p := hZ.mono fun _ h => Real.rpow_pos_of_pos h _
  have hs : P (Function.support (fun ω => (Z ω) ^ p)) = 1 := by
    rw [← measure_univ (μ := P)]
    apply measure_congr
    filter_upwards [hpow] with ω hω
    change (Z ω ^ p ≠ 0) = True
    exact propext (iff_true_intro hω.ne')
  have hi : 0 < ∫ ω, (Z ω) ^ p ∂P :=
    (integral_pos_iff_support_of_nonneg_ae (hpow.mono fun _ h => h.le) hfinite).mpr
      (by rw [hs]; exact zero_lt_one)
  exact Real.rpow_pos_of_pos hi _

theorem reference_point_moment_root_pos {d : ℕ} (hd : 3 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ξ p : ℝ) (X : Space d → Ω → ℝ) (hX : ∀ ω, Continuous (fun x => X x ω))
    (hfinite : Integrable (fun ω =>
      (HigherDimLFPP.lfppDistance d ξ (fun x => X x ω)) ^ p) P) :
    0 < (∫ ω, (HigherDimLFPP.lfppDistance d ξ (fun x => X x ω)) ^ p ∂P) ^ (1 / p) := by
  apply positive_moment_root _ hfinite
  apply Filter.Eventually.of_forall
  intro ω
  rw [HigherDimLFPP.lfppDistance_eq_lfppDistOn]
  exact HigherDimLFPP.lfppDistOn_pos (hX ω)
    (Ne.symm (HigherDimLFPP.e₁_ne_zero (by omega))) (HigherDimLFPP.pcwJoined_cube d)

end PositiveQMetric
