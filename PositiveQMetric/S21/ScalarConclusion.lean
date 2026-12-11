import PositiveQMetric.S01.Strong

/-!
# SV-21.19: the concluding scalar and the common Weyl event

Theorem 13.46, paper p. 97, text lines 5139–5141. This file proves
the last logical implication after finite-canonical-distance discrepancies
have been excluded. The exclusion itself is SV-21.18, not an axiom and not
proved here. The full all-strong uniqueness theorem is not asserted here.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace PositiveQMetric

/-- Excluding strict discrepancies on all finite canonical pairs gives
equality on every pair, including pairs at infinite distance. -/
theorem s21_all_pair_equality_of_no_finite_discrepancy {X : Type*}
    (D E : ExtMetric X) {C : ℝ}
    (hcomp : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (hno : ∀ x y, E (x, y) ≠ ⊤ →
      ¬ E (x, y) < ENNReal.ofReal C * D (x, y)) :
    ∀ x y, E (x, y) = ENNReal.ofReal C * D (x, y) := by
  intro x y
  refine le_antisymm (hcomp x y) ?_
  by_cases he : E (x, y) = ⊤
  · rw [he]
    exact le_top
  · exact le_of_not_gt (hno x y he)

/-- Convert `E=CD` to the source's `D=C⁻¹E`, without cancelling an
infinite distance or applying `toReal` to it. -/
theorem s21_inverse_scalar_identity {X : Type*} (D E : ExtMetric X)
    {C : ℝ} (hC : 0 < C)
    (heq : ∀ x y, E (x, y) = ENNReal.ofReal C * D (x, y)) :
    ∀ x y, D (x, y) = ENNReal.ofReal C⁻¹ * E (x, y) := by
  intro x y
  rw [heq x y, ENNReal.ofReal_inv_of_pos hC,
    ENNReal.inv_mul_cancel_left (ENNReal.ofReal_pos.mpr hC).ne' ENNReal.ofReal_ne_top]

/-- SV-21.19's last pathwise step, using the actual shared strong axioms.
The constant is deterministic and every continuous perturbation lies inside
one probability-one event. Its base equality must be supplied by SV-21.18. -/
theorem s21_same_event_weyl_of_base_equality {d : ℕ} {ξ Q C : ℝ}
    {D E : Distribution d → LSCMetric (Space d)}
    (hD : IsStrongAssignment d ξ Q D) (hE : IsStrongAssignment d ξ Q E)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h : Ω → Distribution d) (hh : HigherDimLQGMetric.IsLGFPlusCont h μ)
    (hC : 0 < C)
    (hbase : ∀ᵐ ω ∂μ, ∀ x y, E (h ω) (x, y) = ENNReal.ofReal C * D (h ω) (x, y)) :
    0 < C⁻¹ ∧ ∀ᵐ ω ∂μ, ∀ f : C(Space d, ℝ), ∀ x y,
      D (HigherDimLQGMetric.addFun (h ω) f) (x, y) =
        ENNReal.ofReal C⁻¹ * E (HigherDimLQGMetric.addFun (h ω) f) (x, y) := by
  refine ⟨inv_pos.mpr hC, ?_⟩
  apply strongAssignment_commonWeylEvent hE hD μ h hh C⁻¹ (inv_pos.mpr hC)
  filter_upwards [hbase] with ω hω
  exact s21_inverse_scalar_identity (D (h ω)).toExtMetric (E (h ω)).toExtMetric hC hω

end PositiveQMetric

#print axioms PositiveQMetric.s21_all_pair_equality_of_no_finite_discrepancy
#print axioms PositiveQMetric.s21_inverse_scalar_identity
#print axioms PositiveQMetric.s21_same_event_weyl_of_base_equality
