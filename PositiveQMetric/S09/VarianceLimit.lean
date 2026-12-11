import PositiveQMetric.S09.ObjectiveIncrement
import PositiveQMetric.S09.PenaltyEnergy
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Finite resampling errors and their zero-error limit

SV-09.20, paper Proposition 9.3, (9.14)–(9.15), text lines 1934–1956.
The block family is finite before the error is sent to zero. No limit of
networks, graph-dependent arms, or individual approximate optimizers occurs.
-/

noncomputable section

open MeasureTheory Filter Topology

namespace PositiveQMetric

/-- The four terms in the finite-error resampling bound are squared together. -/
theorem resampling_four_sq_le (a b c e : ℝ) :
    (a + b + c + e) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2) := by
  have h := add_sq_le (a := a + b) (b := c + e)
  have h₁ := add_sq_le (a := a) (b := b)
  have h₂ := add_sq_le (a := c) (b := e)
  nlinarith

/-- Finite summation and expectation of a nonnegative four-part increment.
Integrability of every squared increment is proved by domination. -/
theorem sum_resampling_integral_sq_le_four_parts
    {ι Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (s : Finset ι) (d a b c : ι → Ω → ℝ) {e : ℝ}
    (hdm : ∀ i ∈ s, Measurable (d i))
    (hai : ∀ i ∈ s, Integrable (fun ω => a i ω ^ 2) P)
    (hbi : ∀ i ∈ s, Integrable (fun ω => b i ω ^ 2) P)
    (hci : ∀ i ∈ s, Integrable (fun ω => c i ω ^ 2) P)
    (hd : ∀ ω i, i ∈ s → 0 ≤ d i ω)
    (hbound : ∀ ω i, i ∈ s → d i ω ≤ a i ω + b i ω + c i ω + e) :
    (∀ i ∈ s, Integrable (fun ω => d i ω ^ 2) P) ∧
      (∑ i ∈ s, ∫ ω, d i ω ^ 2 ∂P) ≤
        4 * ((∑ i ∈ s, ∫ ω, a i ω ^ 2 ∂P) +
          (∑ i ∈ s, ∫ ω, b i ω ^ 2 ∂P) +
          (∑ i ∈ s, ∫ ω, c i ω ^ 2 ∂P) + s.card * e ^ 2) := by
  let B : Ω → ℝ := fun ω =>
    4 * (∑ i ∈ s, (a i ω ^ 2 + b i ω ^ 2 + c i ω ^ 2 + e ^ 2))
  have hterms : ∀ i ∈ s,
      Integrable (fun ω => a i ω ^ 2 + b i ω ^ 2 + c i ω ^ 2 + e ^ 2) P :=
    fun i hi => (((hai i hi).add (hbi i hi)).add (hci i hi)).add (integrable_const _)
  have hBi : Integrable B P :=
    (integrable_finsetSum _ hterms).const_mul 4
  have hpoint : ∀ ω, (∑ i ∈ s, d i ω ^ 2) ≤ B ω := by
    intro ω
    dsimp only [B]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    exact ((sq_le_sq₀ (hd ω i hi) ((hd ω i hi).trans (hbound ω i hi))).mpr
      (hbound ω i hi)).trans (resampling_four_sq_le _ _ _ _)
  obtain ⟨hdi, hsum⟩ := sum_integral_sq_le_of_sum_sq_le P s d B
    (fun i hi => (hdm i hi).aestronglyMeasurable) hBi
    (Filter.Eventually.of_forall hpoint)
  refine ⟨hdi, hsum.trans_eq ?_⟩
  change (∫ ω, 4 * ∑ i ∈ s,
    (a i ω ^ 2 + b i ω ^ 2 + c i ω ^ 2 + e ^ 2) ∂P) = _
  rw [integral_const_mul, integral_finsetSum _ hterms]
  have hint : ∀ i ∈ s,
      (∫ ω, a i ω ^ 2 + b i ω ^ 2 + c i ω ^ 2 + e ^ 2 ∂P) =
        (∫ ω, a i ω ^ 2 ∂P) + (∫ ω, b i ω ^ 2 ∂P) +
          (∫ ω, c i ω ^ 2 ∂P) + e ^ 2 := by
    intro i hi
    have habi : Integrable (fun ω => a i ω ^ 2 + b i ω ^ 2) P :=
      (hai i hi).add (hbi i hi)
    have habci : Integrable (fun ω => a i ω ^ 2 + b i ω ^ 2 + c i ω ^ 2) P :=
      habi.add (hci i hi)
    rw [integral_add habci (integrable_const (e ^ 2)),
      integral_add habi (hci i hi),
      integral_add (hai i hi) (hbi i hi)]
    simp
  rw [Finset.sum_congr rfl hint]
  simp [Finset.sum_add_distrib, nsmul_eq_mul]

/-- The finite block count times the squared logarithmic error vanishes.
Only the variance inequality is passed to the limit. -/
theorem variance_le_of_nearMin_errors {V A D Cn : ℝ} (hCn : 0 < Cn)
    (hbound : ∀ ε : ℝ, 0 < ε → ε ≤ 2 * Cn →
      V ≤ A + D * Real.log (1 + ε / (2 * Cn)) ^ 2) : V ≤ A := by
  let ε : ℕ → ℝ := fun j => 2 * Cn / ((j : ℝ) + 1)
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa only [mul_zero, mul_one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * Cn)
  have herr := (nearMin_log_error_tendsto_zero Cn).comp hε
  have hlim : Tendsto
      (fun j => A + D * Real.log (1 + ε j / (2 * Cn)) ^ 2) atTop (𝓝 A) := by
    simpa only [Function.comp_apply, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] using
      tendsto_const_nhds.add ((herr.pow 2).const_mul D)
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds hlim
  intro j
  apply hbound (ε j)
  · dsimp [ε]
    positivity
  · dsimp [ε]
    apply (div_le_iff₀ (by positivity : 0 < (j : ℝ) + 1)).mpr
    have := Nat.cast_nonneg (α := ℝ) j
    nlinarith

end PositiveQMetric

#print axioms PositiveQMetric.sum_resampling_integral_sq_le_four_parts
#print axioms PositiveQMetric.variance_le_of_nearMin_errors
