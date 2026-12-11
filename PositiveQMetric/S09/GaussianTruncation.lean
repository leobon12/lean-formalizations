import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

/-!
# SV-09.14: positive-Q Gaussian truncation

The unnumbered Gaussian estimate in the proof of Proposition 9.3, used in
(9.12), at paper text lines 1910–1920. The variable is evaluated at a
deterministic mesh center, and its law has variance `K * log 2`.

The proof uses the Gaussian MGF and the same threshold as the blueprint.
A pointwise exponential majorant implements the threshold/Chernoff split
without introducing indicator functions. It also covers `K = 0`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace PositiveQMetric

/-- The explicit positive rate in SV-09.14. -/
def gaussianTruncationRate (a ξ : ℝ) : ℝ :=
  min (a * Real.log 2) (a ^ 2 * Real.log 2 / (8 * ξ ^ 2))

theorem gaussianTruncationRate_pos {a ξ : ℝ} (ha : 0 < a) (hξ : 0 < ξ) :
    0 < gaussianTruncationRate a ξ := by
  unfold gaussianTruncationRate
  apply lt_min <;> positivity

private theorem truncation_exp_majorant {u ξ s : ℝ} (hξ : 0 < ξ) (hs : 0 ≤ s)
    (x : ℝ) :
    (min 1 (Real.exp (-u + ξ * x))) ^ 2 ≤
      Real.exp (-u) + Real.exp (s * (x - u / (2 * ξ))) := by
  have hmin : 0 ≤ min 1 (Real.exp (-u + ξ * x)) := by positivity
  by_cases hx : x ≤ u / (2 * ξ)
  · have hξx : ξ * x ≤ u / 2 := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * ξ)).mp hx
      nlinarith
    have hsquare : (min 1 (Real.exp (-u + ξ * x))) ^ 2 ≤
        Real.exp (-u + ξ * x) ^ 2 := by
      gcongr
      exact min_le_right _ _
    have hexp : Real.exp (-u + ξ * x) ^ 2 ≤ Real.exp (-u) := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      norm_num
      linarith
    exact hsquare.trans (hexp.trans (le_add_of_nonneg_right (Real.exp_nonneg _)))
  · have hone : (min 1 (Real.exp (-u + ξ * x))) ^ 2 ≤ 1 := by
      have := min_le_left 1 (Real.exp (-u + ξ * x))
      nlinarith
    have hexp : 1 ≤ Real.exp (s * (x - u / (2 * ξ))) := by
      apply Real.one_le_exp_iff.mpr
      exact mul_nonneg hs (by linarith)
    exact hone.trans (hexp.trans (le_add_of_nonneg_left (Real.exp_nonneg _)))

/-- SV-09.14, the Gaussian estimate used in (9.12): the square of the
truncated positive-Q weight has exponential decay, with the displayed rate.
There is no restriction excluding the zero-variance case `K = 0`. -/
theorem gaussian_truncated_exp_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {a ξ : ℝ} (K : ℕ)
    (ha : 0 < a) (hξ : 0 < ξ)
    (hX : HasLaw X (gaussianReal 0 ((K : ℝ) * Real.log 2).toNNReal) μ) :
    (∫ ω, (min 1 ((2 : ℝ) ^ (-a * (K : ℝ)) * Real.exp (ξ * X ω))) ^ 2 ∂μ) ≤
      2 * Real.exp (-gaussianTruncationRate a ξ * (K : ℝ)) := by
  let _ : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  let u : ℝ := a * (K : ℝ) * Real.log 2
  let s : ℝ := a / (2 * ξ)
  let T : ℝ := u / (2 * ξ)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hvar : 0 ≤ (K : ℝ) * Real.log 2 := by positivity
  have hXm := hX.aemeasurable
  have hexpint : Integrable (fun ω => Real.exp (s * X ω)) μ := by
    exact hX.integrable_fun_comp (integrable_exp_mul_gaussianReal s)
  have hshift : (fun ω => Real.exp (s * (X ω - T))) =
      (fun ω => Real.exp (-s * T) * Real.exp (s * X ω)) := by
    funext ω
    rw [← Real.exp_add]
    congr 1
    ring
  have hshiftint : Integrable (fun ω => Real.exp (s * (X ω - T))) μ := by
    rw [hshift]
    exact hexpint.const_mul _
  have htruncmeas : AEStronglyMeasurable
      (fun ω => (min 1 (Real.exp (-u + ξ * X ω))) ^ 2) μ := by
    fun_prop
  have htruncint : Integrable
      (fun ω => (min 1 (Real.exp (-u + ξ * X ω))) ^ 2) μ := by
    apply (integrable_const (1 : ℝ)).mono_nonneg htruncmeas
    · exact Filter.Eventually.of_forall fun ω => sq_nonneg _
    · apply Filter.Eventually.of_forall
      intro ω
      have hm : 0 ≤ min 1 (Real.exp (-u + ξ * X ω)) := by positivity
      have hle := min_le_left 1 (Real.exp (-u + ξ * X ω))
      nlinarith
  have hmajorant :
      (∫ ω, (min 1 (Real.exp (-u + ξ * X ω))) ^ 2 ∂μ) ≤
        Real.exp (-u) + Real.exp (-(a ^ 2 * Real.log 2 / (8 * ξ ^ 2)) * K) := by
    calc
      _ ≤ ∫ ω, Real.exp (-u) + Real.exp (s * (X ω - T)) ∂μ := by
        apply integral_mono htruncint ((integrable_const _).add hshiftint)
        intro ω
        exact truncation_exp_majorant hξ (by dsimp [s]; positivity) (X ω)
      _ = Real.exp (-u) + Real.exp (-(a ^ 2 * Real.log 2 / (8 * ξ ^ 2)) * K) := by
        rw [integral_add (integrable_const _) hshiftint, integral_const]
        simp only [probReal_univ, one_smul]
        congr 1
        rw [hshift, integral_const_mul]
        change Real.exp (-s * T) * mgf X μ s = _
        rw [mgf_gaussianReal hX, Real.coe_toNNReal _ hvar, ← Real.exp_add]
        congr 1
        dsimp [s, T, u]
        field_simp
        ring
  have hfirst : Real.exp (-u) ≤ Real.exp (-gaussianTruncationRate a ξ * K) := by
    apply Real.exp_le_exp.mpr
    dsimp [u]
    have hb := min_le_left (a * Real.log 2) (a ^ 2 * Real.log 2 / (8 * ξ ^ 2))
    unfold gaussianTruncationRate
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show (0 : ℝ) ≤ K by positivity)]
  have hsecond : Real.exp (-(a ^ 2 * Real.log 2 / (8 * ξ ^ 2)) * K) ≤
      Real.exp (-gaussianTruncationRate a ξ * K) := by
    apply Real.exp_le_exp.mpr
    have hb := min_le_right (a * Real.log 2) (a ^ 2 * Real.log 2 / (8 * ξ ^ 2))
    unfold gaussianTruncationRate
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show (0 : ℝ) ≤ K by positivity)]
  have hrpow (ω : Ω) :
      (2 : ℝ) ^ (-a * (K : ℝ)) * Real.exp (ξ * X ω) =
        Real.exp (-u + ξ * X ω) := by
    rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_add]
    congr 1
    dsimp [u]
    ring
  simp_rw [hrpow]
  linarith

end PositiveQMetric

#print axioms PositiveQMetric.gaussianTruncationRate_pos
#print axioms PositiveQMetric.gaussian_truncated_exp_sq_le
