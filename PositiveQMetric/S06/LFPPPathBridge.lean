import PositiveQMetric.Field.LFPP
import HigherDimLQGMetric.Metric.Reparam

/-!
# From source LFPP integrals to metric weighted lengths

The source piecewise `C¹` predicate controls the variation on every parameter
subinterval. This gives domination of the lower Darboux–Stieltjes weighted
length by the derivative integral used in the definition of LFPP.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

/-- Domination of every unweighted subinterval by an integral gives the
corresponding domination of the weighted Darboux–Stieltjes length. -/
theorem metricWeightedLength_le_lintegral_of_curveLength_le
    {X : Type*} [PseudoEMetricSpace X] {P : ℝ → X} {w : X → ℝ}
    {g : ℝ → ℝ≥0∞} {a b : ℝ}
    (hlen : ∀ u t, a ≤ u → u ≤ t → t ≤ b →
      curveLength P u t ≤ ∫⁻ τ in Ioc u t, g τ) :
    HigherDimLQGMetric.weightedLength w P a b ≤
      ∫⁻ τ in Icc a b, ENNReal.ofReal (w (P τ)) * g τ := by
  open HigherDimLQGMetric in
  refine partitionSup_le fun p => ?_
  have hmono : Monotone fun i => p.t (min i p.n) := fun i j hij =>
    p.le_t (min_le_min_right p.n hij) (min_le_right _ _)
  calc
    p.sum (fun u t => infAlong w P u t * curveLength P u t) ≤
        ∑ i ∈ Finset.range p.n, ∫⁻ τ in Ioc (p.t (min i p.n))
          (p.t (min (i + 1) p.n)), ENNReal.ofReal (w (P τ)) * g τ := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      rw [min_eq_left hi'.le, min_eq_left (by omega)]
      obtain ⟨h1, h2, h3⟩ := p.step hi'
      calc
        infAlong w P (p.t i) (p.t (i + 1)) *
            curveLength P (p.t i) (p.t (i + 1)) ≤
            infAlong w P (p.t i) (p.t (i + 1)) *
              ∫⁻ τ in Ioc (p.t i) (p.t (i + 1)), g τ :=
          mul_le_mul' le_rfl (hlen _ _ h1 h2 h3)
        _ = ∫⁻ τ in Ioc (p.t i) (p.t (i + 1)),
            infAlong w P (p.t i) (p.t (i + 1)) * g τ :=
          (lintegral_const_mul' _ _ (infAlong_ne_top h2)).symm
        _ ≤ _ := setLIntegral_mono' measurableSet_Ioc fun τ hτ =>
          mul_le_mul' (infAlong_le ⟨hτ.1.le, hτ.2⟩) le_rfl
    _ = ∫⁻ τ in Ioc (p.t 0) (p.t p.n),
        ENNReal.ofReal (w (P τ)) * g τ := by
      rw [sum_setLIntegral_Ioc _ hmono p.n]
      simp only [Nat.zero_min, min_self]
    _ ≤ ∫⁻ τ in Icc a b, ENNReal.ofReal (w (P τ)) * g τ := by
      rw [p.zero, p.last]
      exact lintegral_mono_set Ioc_subset_Icc_self

/-- Source piecewise `C¹` paths have variation bounded by the ordinary
integral of their speed, on every subinterval of `[0,1]`. -/
theorem curveLength_le_lintegral_norm_deriv {d : ℕ} {P : ℝ → Space d}
    {x y : Space d} (hP : HigherDimLQGMetric.IsPiecewiseC1Path P x y)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    curveLength P a b ≤ ∫⁻ t in Icc a b, ENNReal.ofReal ‖deriv P t‖ := by
  apply eVariationOn_le_lintegral
  intro s t hs hst ht
  have hi := HigherDimLFPP.intervalIntegrable_of_sub
    hP.intervalIntegrable_deriv.norm (ha.trans hs) hst (ht.trans hb)
  have hi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).1 hi
  rw [← ofReal_integral_eq_lintegral_ofReal hi'
    (Filter.Eventually.of_forall (fun _ => norm_nonneg _)),
    ← intervalIntegral.integral_of_le hst, edist_dist, dist_eq_norm_sub']
  exact ENNReal.ofReal_le_ofReal (hP.norm_sub_le_integral (ha.trans hs) hst (ht.trans hb))

/-- The metric weighted length of any source competitor is at most its
literal LFPP derivative integral. No field regularity is needed for this
one-sided bridge. -/
theorem metricWeightedLength_le_lfppLen {d : ℕ} {P : ℝ → Space d}
    {x y : Space d} (hP : HigherDimLQGMetric.IsPiecewiseC1Path P x y)
    (ξ : ℝ) (φ : Space d → ℝ) :
    HigherDimLQGMetric.weightedLength (fun z => Real.exp (ξ * φ z)) P 0 1 ≤
      PositiveQMetric.weightedLength ξ φ P := by
  have hlen : ∀ u t : ℝ, 0 ≤ u → u ≤ t → t ≤ 1 →
      curveLength P u t ≤ ∫⁻ τ in Ioc u t, ENNReal.ofReal ‖deriv P τ‖ := by
    intro u t hu _ ht
    rw [setLIntegral_congr Ioc_ae_eq_Icc]
    exact curveLength_le_lintegral_norm_deriv hP hu ht
  have h := metricWeightedLength_le_lintegral_of_curveLength_le
    (w := fun z => Real.exp (ξ * φ z)) hlen
  simpa only [PositiveQMetric.weightedLength, HigherDimLQGMetric.lfppLen,
    ENNReal.ofReal_mul (Real.exp_pos _).le] using h

end PositiveQMetric
