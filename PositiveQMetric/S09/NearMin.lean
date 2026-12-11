import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic

/-!
# Countable approximate minimizers for SV-09.6

Paper §9, proof of Proposition 9.3, text lines 1875–1896, together with the
countable-family assertion following (6.2), lines 1360–1372.

These are the measurable-selection and elementary objective-budget parts of
SV-09.6. The objective and its countable family are parameters: the construction
of the actual marked-network family belongs to SV-06.6. No attained infimum is
assumed. This file does not assert the separate square-integrability claim.
-/

noncomputable section

open MeasureTheory

namespace PositiveQMetric

/-- An indexed real infimum has a competitor within every positive error. -/
theorem countable_nearMin_exists {Ω : Type*} (objective : ℕ → Ω → ℝ)
    (F : Ω → ℝ) (hF : ∀ ω, F ω = ⨅ k, objective k ω)
    {ε : ℝ} (hε : 0 < ε) (ω : Ω) :
    ∃ k, objective k ω < F ω + ε := by
  apply exists_lt_of_ciInf_lt
  rw [← hF ω]
  exact lt_add_of_pos_right _ hε

/-- The literal least successful index, rather than an exact minimizer. -/
def countableNearMinIndex {Ω : Type*} (objective : ℕ → Ω → ℝ)
    (F : Ω → ℝ) (hF : ∀ ω, F ω = ⨅ k, objective k ω)
    {ε : ℝ} (hε : 0 < ε) (ω : Ω) : ℕ :=
  Nat.find (countable_nearMin_exists objective F hF hε ω)

/-- Measurability of the first successful competitor in the fixed enumeration. -/
theorem measurable_countableNearMinIndex {Ω : Type*} [MeasurableSpace Ω]
    (objective : ℕ → Ω → ℝ) (F : Ω → ℝ)
    (hF : ∀ ω, F ω = ⨅ k, objective k ω)
    (hobjective : ∀ k, Measurable (objective k)) (hFm : Measurable F)
    {ε : ℝ} (hε : 0 < ε) :
    Measurable (countableNearMinIndex objective F hF hε) := by
  classical
  exact measurable_find (countable_nearMin_exists objective F hF hε)
    (fun k => measurableSet_lt (hobjective k) (hFm.add_const ε))

/-- The selected competitor satisfies the strict approximate-minimum inequality. -/
theorem countableNearMinIndex_spec {Ω : Type*} (objective : ℕ → Ω → ℝ)
    (F : Ω → ℝ) (hF : ∀ ω, F ω = ⨅ k, objective k ω)
    {ε : ℝ} (hε : 0 < ε) (ω : Ω) :
    objective (countableNearMinIndex objective F hF hε ω) ω < F ω + ε :=
  Nat.find_spec (countable_nearMin_exists objective F hF hε ω)

/-- If `F ≥ 2 Cn` and `ε ≤ 2 Cn`, the same selected objective is at most `2 F`. -/
theorem countableNearMinIndex_le_two {Ω : Type*} (objective : ℕ → Ω → ℝ)
    (F : Ω → ℝ) (hF : ∀ ω, F ω = ⨅ k, objective k ω)
    {ε Cn : ℝ} (hε : 0 < ε) (hεC : ε ≤ 2 * Cn)
    (hFC : ∀ ω, 2 * Cn ≤ F ω) (ω : Ω) :
    objective (countableNearMinIndex objective F hF hε ω) ω ≤ 2 * F ω := by
  have h := countableNearMinIndex_spec objective F hF hε ω
  have := hFC ω
  linarith

/-- A nonnegative mass and the two additive penalties inherit the same objective budget. -/
theorem nearMin_component_budgets {M A₀ A₁ F ε Cn : ℝ}
    (hM : 0 ≤ M) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁)
    (hnear : M + A₀ + A₁ ≤ F + ε)
    (hεC : ε ≤ 2 * Cn) (hFC : 2 * Cn ≤ F) :
    M ≤ 2 * F ∧ A₀ ≤ 2 * F ∧ A₁ ≤ 2 * F := by
  constructor
  · linarith
  constructor <;> linarith

end PositiveQMetric

#print axioms PositiveQMetric.countable_nearMin_exists
#print axioms PositiveQMetric.measurable_countableNearMinIndex
#print axioms PositiveQMetric.countableNearMinIndex_spec
#print axioms PositiveQMetric.countableNearMinIndex_le_two
#print axioms PositiveQMetric.nearMin_component_budgets
