import PositiveQMetric.S08.DepthArithmetic
import Mathlib.Tactic

/-!+# Moment estimates at a field-dependent depth

SV-08.8 and SV-08.10, Proposition 8.2, text lines 1711–1735.
Cauchy–Schwarz is applied to the `q`th power for every real `q>0`.
There is no independence requirement and no use of Minkowski for `q<1`.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace PositiveQMetric

theorem ofReal_exp_rpow (t q : ℝ) :
    (ENNReal.ofReal (Real.exp t)) ^ q = ENNReal.ofReal (Real.exp (t * q)) := by
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]

/-- The exact exponential Cauchy–Schwarz calculation for one selected-depth or
terminal-failure event. Both factors may depend on the same field. -/
theorem indicator_moment_le_exp_of_moment_and_tail
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {E : Set Ω}
    (hE : MeasurableSet E) {Z : Ω → ℝ≥0∞} (hZ : AEMeasurable Z μ)
    (q a b : ℝ)
    (hmoment : ∫⁻ ω, Z ω ^ (2 * q) ∂μ ≤ ENNReal.ofReal (Real.exp a))
    (htail : μ E ≤ ENNReal.ofReal (Real.exp b)) :
    ∫⁻ ω, E.indicator (fun ω => Z ω ^ q) ω ∂μ ≤
      ENNReal.ofReal (Real.exp ((a + b) / 2)) := by
  calc
    _ ≤ (μ E) ^ (1 / 2 : ℝ) * (∫⁻ ω, Z ω ^ (2 * q) ∂μ) ^ (1 / 2 : ℝ) :=
      lintegral_indicator_rpow_le_cauchySchwarz μ hE hZ q
    _ ≤ (ENNReal.ofReal (Real.exp b)) ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal (Real.exp a)) ^ (1 / 2 : ℝ) :=
      mul_le_mul' (ENNReal.rpow_le_rpow htail (by norm_num))
        (ENNReal.rpow_le_rpow hmoment (by norm_num))
    _ = _ := by
      rw [ofReal_exp_rpow, ofReal_exp_rpow,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 2
      ring

/-- Raising an event-truncated nonnegative variable to a positive real power
preserves the event truncation. -/
theorem indicator_rpow_of_pos {Ω : Type*} (E : Set Ω) (Z : Ω → ℝ≥0∞)
    {q : ℝ} (hq : 0 < q) (ω : Ω) :
    (E.indicator Z ω) ^ q = E.indicator (fun ω => Z ω ^ q) ω := by
  classical
  by_cases hω : ω ∈ E <;> simp [hω, ENNReal.zero_rpow_of_pos hq]

/-- A positive constant and a bounded `N`-factor can be absorbed into `exp(CL)`
uniformly for every integer `L≥1`. -/
theorem exp_linear_add_const_le {A K : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L →
      Real.exp (A * (L + 1)) + K ≤ Real.exp (C * L) := by
  let C := 2 * A + Real.log (1 + K) + 1
  have hlog : 0 ≤ Real.log (1 + K) := Real.log_nonneg (by linarith)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun L hL => ?_⟩
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hexp1 : 1 ≤ Real.exp (A * ((L : ℝ) + 1)) := Real.one_le_exp (by positivity)
  calc
    _ ≤ (1 + K) * Real.exp (A * ((L : ℝ) + 1)) := by nlinarith
    _ = Real.exp (Real.log (1 + K) + A * ((L : ℝ) + 1)) := by
      rw [Real.exp_add, Real.exp_log (by linarith : 0 < 1 + K)]
    _ ≤ Real.exp (C * L) := by
      apply Real.exp_le_exp.mpr
      have h1 := mul_le_mul_of_nonneg_left hLr hA
      have h2 := mul_le_mul_of_nonneg_left hLr hlog
      dsimp [C]
      nlinarith

/-- Terminal failure absorption: the full fallback moment may grow
exponentially in `N`, but the weighted failure moment is uniform in `N`.
This is the analytic conclusion of SV-08.10, with its precise quantitative
inputs displayed rather than an independence assumption. -/
theorem fallback_on_terminalFailure_moment
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {A D c q : ℝ} (hA : 0 ≤ A) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N L : ℕ), 1 ≤ L →
      ∀ (F : Ω → ℝ≥0∞) (E : Set Ω), AEMeasurable F μ → MeasurableSet E →
        (∫⁻ ω, F ω ^ (2 * q) ∂μ) ≤
          ENNReal.ofReal (Real.exp (A * (N + L + 1))) →
        μ E ≤ ENNReal.ofReal (Real.exp (D - c * armDepthRate N)) →
        (∫⁻ ω, E.indicator (fun ω => F ω ^ q) ω ∂μ) ≤
          ENNReal.ofReal (Real.exp (C * L)) := by
  let w : ℕ → ℝ := fun n => Real.exp (A / 2 * n - c / 2 * armDepthRate n)
  have hw : Summable w := summable_armDepth_weight (by linarith : 0 < c / 2)
  let K := Real.exp ((A + D) / 2) * ∑' n, w n
  have hK : 0 ≤ K := mul_nonneg (Real.exp_nonneg _) (tsum_nonneg (fun _ => Real.exp_nonneg _))
  let C := A / 2 + Real.log (1 + K) + 1
  have hlog : 0 ≤ Real.log (1 + K) := Real.log_nonneg (by linarith)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun N L hL F E hF hE hm ht => ?_⟩
  have hcs := indicator_moment_le_exp_of_moment_and_tail μ hE hF q
    (A * (N + L + 1)) (D - c * armDepthRate N) hm ht
  have hterm : w N ≤ ∑' n, w n := hw.le_tsum N (fun _ _ => Real.exp_nonneg _)
  have hfactor : Real.exp ((A * (N + L + 1) + (D - c * armDepthRate N)) / 2) ≤
      Real.exp (A / 2 * L) * K := by
    calc
      _ = Real.exp (A / 2 * L) * Real.exp ((A + D) / 2) * w N := by
        dsimp [w]
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        push_cast
        ring
      _ ≤ Real.exp (A / 2 * L) * K := by
        dsimp [K]
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hterm
          (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
  have hfin : Real.exp (A / 2 * (L : ℝ)) * K ≤ Real.exp (C * L) := by
    calc
      _ ≤ Real.exp (A / 2 * L) * (1 + K) := by
        exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)
      _ = Real.exp (A / 2 * L + Real.log (1 + K)) := by
        rw [Real.exp_add, Real.exp_log (by linarith : 0 < 1 + K)]
      _ ≤ Real.exp (C * L) := by
        apply Real.exp_le_exp.mpr
        have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
        have hscaled := mul_le_mul_of_nonneg_left hLr hlog
        dsimp [C]
        nlinarith
  exact hcs.trans (ENNReal.ofReal_le_ofReal (hfactor.trans hfin))

end PositiveQMetric

#print axioms PositiveQMetric.indicator_moment_le_exp_of_moment_and_tail
#print axioms PositiveQMetric.fallback_on_terminalFailure_moment
