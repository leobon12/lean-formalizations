import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace PositiveQMetric.Lit

/-- The final variance limit in Proposition 13.10, p.62: vanishing
influences bounded by the total nonnegative mass force zero variance.
Apply under each conditional probability law; only its `L²` hypothesis is
needed. The uniform small-ball mass limit is the geometric predecessor. -/
theorem variance_eq_zero_of_dominated_influences
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : MemLp X 2 P) (hX0 : ∀ᵐ ω ∂P, 0 ≤ X ω)
    {U : ℕ → Ω → ℝ} (hU : ∀ n, AEStronglyMeasurable (U n) P)
    (hUbound : ∀ n, ∀ᵐ ω ∂P, 0 ≤ U n ω ∧ U n ω ≤ X ω)
    (hUlim : ∀ᵐ ω ∂P, Tendsto (fun n => U n ω) atTop (𝓝 0))
    {c : ℝ} (hvar : ∀ n, Var[X; P] ≤ c ^ 2 * ∫ ω, X ω * U n ω ∂P) :
    Var[X; P] = 0 := by
  have hlim : Tendsto (fun n => ∫ ω, X ω * U n ω ∂P) atTop (𝓝 0) := by
    have hh := tendsto_integral_of_dominated_convergence (fun ω => X ω ^ 2)
      (fun n => hX.aestronglyMeasurable.mul (hU n)) hX.integrable_sq
      (fun n => ?_) (show ∀ᵐ ω ∂P, Tendsto (fun n => X ω * U n ω) atTop (𝓝 0) from ?_)
    · simpa only [integral_zero, Pi.mul_apply] using hh
    · filter_upwards [hX0, hUbound n] with ω hx hu
      simp only [Pi.mul_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx hu.1)]
      nlinarith
    · filter_upwards [hUlim] with ω hω
      simpa only [mul_zero] using tendsto_const_nhds.mul hω
  apply le_antisymm _ (variance_nonneg X P)
  have hh := ge_of_tendsto (tendsto_const_nhds.mul hlim) (Filter.Eventually.of_forall hvar)
  simpa only [mul_zero] using hh

end PositiveQMetric.Lit
