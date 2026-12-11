import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

/-!
# SV-09.23: the Bernstein tail assembly

The last paragraph of the proof of Proposition 9.3, (9.8), paper text
lines 1961–1967. These are general analytic lemmas for an actual random
variable and its square-integrable approximation. They do not define or
postulate the source's network objective.

The generic assembly takes the coarse and full cutoff tail estimates as
explicit inequalities. It derives the approximation's tail from its
variance by Mathlib's Chebyshev inequality, uses the same expectation
in both events, and includes all `0 ≤ t < 1`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace PositiveQMetric

/-- The event decomposition in SV-09.23, for the actual midpoint `g`. -/
theorem abs_sub_tail_subset_union {Ω : Type*} (Y g : Ω → ℝ) (a t : ℝ) :
    {ω | t < |Y ω - a|} ⊆
      {ω | t / 2 < |Y ω - g ω|} ∪ {ω | t / 2 < |g ω - a|} := by
  intro ω hω
  change t < |Y ω - a| at hω
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at h
  have := abs_sub_le (Y ω) (g ω) a
  linarith only [h.1, h.2, this, hω]

theorem deviation_tail_le_sum {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (Y g : Ω → ℝ) (a t : ℝ) :
    μ.real {ω | t < |Y ω - a|} ≤
      μ.real {ω | t / 2 < |Y ω - g ω|} + μ.real {ω | t / 2 < |g ω - a|} := by
  exact (measureReal_mono (abs_sub_tail_subset_union Y g a t)).trans
    (measureReal_union_le _ _)

/-- Chebyshev for the matching mean in SV-09.23. The factor four comes
from the deviation threshold `t/2`. -/
theorem approximation_mean_tail_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {g : Ω → ℝ} (hg : MemLp g 2 μ)
    {a t C c u : ℝ} (ht : 0 < t) (hmean : (∫ ω, g ω ∂μ) = a)
    (hvariance : variance g μ ≤ C * Real.exp (-c * u)) :
    μ.real {ω | t / 2 < |g ω - a|} ≤
      (4 * C / t ^ 2) * Real.exp (-c * u) := by
  have hcheb := meas_ge_le_variance_div_sq hg (by positivity : 0 < t / 2)
  rw [hmean] at hcheb
  have hreal : μ.real {ω | t / 2 ≤ |g ω - a|} ≤ variance g μ / (t / 2) ^ 2 :=
    ENNReal.toReal_le_of_le_ofReal
      (div_nonneg (variance_nonneg g μ) (sq_nonneg _)) hcheb
  calc
    μ.real {ω | t / 2 < |g ω - a|} ≤ μ.real {ω | t / 2 ≤ |g ω - a|} :=
      measureReal_mono (show {ω | t / 2 < |g ω - a|} ⊆
        {ω | t / 2 ≤ |g ω - a|} from by
          intro ω hω
          change t / 2 < |g ω - a| at hω
          change t / 2 ≤ |g ω - a|
          exact hω.le)
    _ ≤ variance g μ / (t / 2) ^ 2 := hreal
    _ ≤ (C * Real.exp (-c * u)) / (t / 2) ^ 2 :=
      div_le_div_of_nonneg_right hvariance (sq_nonneg _)
    _ = (4 * C / t ^ 2) * Real.exp (-c * u) := by
      field_simp
      ring

/-- Absorb the coarse Gaussian and fine Chebyshev terms into one
Bernstein exponent. The constants do not depend on `t` or `u`. -/
theorem bernstein_two_term_tail_le {Cg C c t u : ℝ}
    (hCg : 0 < Cg) (hC : 0 ≤ C) (hc : 0 < c)
    (ht : 1 ≤ t) (hu : 0 < u) (htu : t ≤ u) :
    2 * Real.exp (-(t ^ 2) / (Cg * u)) +
        (C / t ^ 2) * Real.exp (-c * u) ≤
      (2 + C) * Real.exp (-(min Cg⁻¹ c) * t ^ 2 / u) := by
  let q : ℝ := t ^ 2 / u
  let b : ℝ := min Cg⁻¹ c
  have ht₀ : 0 ≤ t := by linarith only [ht]
  have hq₀ : 0 ≤ q := by dsimp [q]; positivity
  have hq : q ≤ u := by
    apply (div_le_iff₀ hu).mpr
    have := (sq_le_sq₀ ht₀ hu.le).mpr htu
    nlinarith only [this]
  have hbCg : b ≤ Cg⁻¹ := min_le_left _ _
  have hbc : b ≤ c := min_le_right _ _
  have hcoarse : Real.exp (-(t ^ 2) / (Cg * u)) ≤ Real.exp (-b * q) := by
    apply Real.exp_le_exp.mpr
    have hid : -(t ^ 2) / (Cg * u) = -Cg⁻¹ * q := by
      dsimp [q]
      field_simp
    rw [hid]
    have := mul_le_mul_of_nonneg_right hbCg hq₀
    linarith only [this]
  have hfineexp : Real.exp (-c * u) ≤ Real.exp (-b * q) := by
    apply Real.exp_le_exp.mpr
    have hbq := mul_le_mul_of_nonneg_right hbc hq₀
    have hcq := mul_le_mul_of_nonneg_left hq hc.le
    linarith only [hbq, hcq]
  have hdiv : C / t ^ 2 ≤ C := by
    apply (div_le_iff₀ (by positivity : 0 < t ^ 2)).mpr
    have ht₂ : 1 ≤ t ^ 2 := by nlinarith only [ht]
    nlinarith only [mul_le_mul_of_nonneg_left ht₂ hC]
  have hfine : C / t ^ 2 * Real.exp (-c * u) ≤ C * Real.exp (-b * q) := by
    exact mul_le_mul hdiv hfineexp (Real.exp_nonneg _) hC
  have hid : -(min Cg⁻¹ c) * t ^ 2 / u = -b * q := by dsimp [b, q]; ring
  rw [hid]
  nlinarith only [hcoarse, hfine]

/-- The analytic assembly of SV-09.23. The first input is the actual
coarse-tail/variance approximation when the chosen depth is below `n`;
the second is the direct full-cutoff Gaussian estimate otherwise.
The constants are fixed before all cutoffs, penalties and tail sizes.

This theorem is an internal probability lemma, not a source-facing
network theorem: its two tail inputs must be supplied by SV-09.20–22. -/
theorem exists_bernstein_constants_of_cutoff_estimates
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Cg Cᵥ cᵥ : ℝ} (hCg : 0 < Cg) (hCᵥ : 0 ≤ Cᵥ) (hcᵥ : 0 < cᵥ) :
    ∃ C b : ℝ, 0 < C ∧ 0 < b ∧
      ∀ (s lam A : ℝ) (n : ℕ) (Y : Ω → ℝ),
        Integrable Y μ → 0 < A → 1 ≤ s → 1 ≤ lam →
        (∀ t : ℝ, 1 ≤ t → ⌈A * (s + lam ^ 2 + t)⌉₊ ≤ n →
          ∃ g : Ω → ℝ, MemLp g 2 μ ∧
            (∫ ω, g ω ∂μ) = ∫ ω, Y ω ∂μ ∧
            variance g μ ≤ Cᵥ * Real.exp (-cᵥ * (s + lam ^ 2 + t)) ∧
            μ.real {ω | t / 2 < |Y ω - g ω|} ≤
              2 * Real.exp (-(t ^ 2) / (Cg * (s + lam ^ 2 + t)))) →
        (∀ t : ℝ, 1 ≤ t → n < ⌈A * (s + lam ^ 2 + t)⌉₊ →
          μ.real {ω | t < |Y ω - ∫ ω', Y ω' ∂μ|} ≤
            2 * Real.exp (-(t ^ 2) / (Cg * (s + lam ^ 2 + t)))) →
        ∀ t : ℝ, 0 ≤ t →
          μ {ω | t < |Y ω - ∫ ω', Y ω' ∂μ|} ≤
            ENNReal.ofReal (C * Real.exp (-b * t ^ 2 / (s + lam ^ 2 + t))) := by
  let b : ℝ := min Cg⁻¹ cᵥ
  have hb : 0 < b := lt_min (inv_pos.mpr hCg) hcᵥ
  let C : ℝ := 2 + 4 * Cᵥ + Real.exp (b / 2)
  have hC : 0 < C := by dsimp [C]; positivity
  have hClarge : 2 + 4 * Cᵥ ≤ C := by
    dsimp [C]
    linarith only [Real.exp_nonneg (b / 2)]
  have hCsmall : Real.exp (b / 2) ≤ C := by dsimp [C]; linarith only [hCᵥ]
  refine ⟨C, b, hC, hb, ?_⟩
  intro s lam A n Y _hY _hA hs hlam hcoarse hfull t ht
  let u : ℝ := s + lam ^ 2 + t
  have hlam₂ : 1 ≤ lam ^ 2 := by nlinarith only [hlam]
  have hu₂ : 2 ≤ u := by dsimp [u]; linarith only [hs, hlam₂, ht]
  have hu : 0 < u := by linarith only [hu₂]
  have htu : t ≤ u := by dsimp [u]; linarith only [hs, hlam₂]
  have hreal : μ.real {ω | t < |Y ω - ∫ ω', Y ω' ∂μ|} ≤
      C * Real.exp (-b * t ^ 2 / u) := by
    by_cases ht₁ : 1 ≤ t
    · have hnum := bernstein_two_term_tail_le hCg
        (show 0 ≤ 4 * Cᵥ by positivity) hcᵥ ht₁ hu htu
      have hlarge : μ.real {ω | t < |Y ω - ∫ ω', Y ω' ∂μ|} ≤
          (2 + 4 * Cᵥ) * Real.exp (-b * t ^ 2 / u) := by
        by_cases hKn : ⌈A * u⌉₊ ≤ n
        · obtain ⟨g, hg, hmean, hvar, htail⟩ := hcoarse t ht₁ hKn
          have hmeanTail := approximation_mean_tail_le hg
            (by linarith only [ht₁] : 0 < t) hmean hvar
          exact ((deviation_tail_le_sum Y g (∫ ω, Y ω ∂μ) t).trans
            (add_le_add htail hmeanTail)).trans hnum
        · have htail := hfull t ht₁ (lt_of_not_ge hKn)
          have hnonneg : 0 ≤ (4 * Cᵥ / t ^ 2) * Real.exp (-cᵥ * u) := by positivity
          exact (htail.trans (le_add_of_nonneg_right hnonneg)).trans hnum
      exact hlarge.trans (mul_le_mul_of_nonneg_right hClarge (Real.exp_nonneg _))
    · have htlt : t < 1 := lt_of_not_ge ht₁
      have ht₂ : t ^ 2 ≤ 1 := by
        simpa only [one_pow] using (sq_le_sq₀ ht zero_le_one).mpr htlt.le
      have hq : t ^ 2 / u ≤ 1 / 2 := by
        apply (div_le_iff₀ hu).mpr
        linarith only [ht₂, hu₂]
      have hexp : 1 ≤ Real.exp (b / 2) * Real.exp (-b * t ^ 2 / u) := by
        rw [← Real.exp_add]
        apply Real.one_le_exp_iff.mpr
        have hmul := mul_le_mul_of_nonneg_left hq hb.le
        rw [show b / 2 + -b * t ^ 2 / u = b / 2 - b * (t ^ 2 / u) by ring]
        linarith only [hmul]
      exact measureReal_le_one.trans (hexp.trans
        (mul_le_mul_of_nonneg_right hCsmall (Real.exp_nonneg _)))
  have hraw := ENNReal.ofReal_le_ofReal hreal
  change ENNReal.ofReal ((μ {ω | t < |Y ω - ∫ ω', Y ω' ∂μ|}).toReal) ≤ _ at hraw
  rw [ENNReal.ofReal_toReal (measure_ne_top μ _)] at hraw
  exact hraw

end PositiveQMetric

#print axioms PositiveQMetric.approximation_mean_tail_le
#print axioms PositiveQMetric.bernstein_two_term_tail_le
#print axioms PositiveQMetric.exists_bernstein_constants_of_cutoff_estimates
