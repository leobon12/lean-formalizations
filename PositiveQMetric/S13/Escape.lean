import PositiveQMetric.S13.Confinement
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A deterministic sparse subsequence of escape barriers

Blueprint SV-13.7, paper Lemma 13.1, text lines 2795–2798. The selection
is deterministic and Borel–Cantelli requires no independence. This module
isolates the subsequence selection from the normalized-law estimate.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.S13

/-- SV-13.7's deterministic selection and almost-sure conclusion, from
divergence in probability. The input is the explicit meaning of that divergence. -/
theorem sparse_escape_subsequence {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ → Ω → ℝ≥0∞)
    (hlarge : ∀ (M : ℕ) (δ : ℝ), 0 < δ → ∀ᶠ r : ℝ in atTop,
      P {ω | X r ω ≤ M} ≤ ENNReal.ofReal δ) :
    ∃ R : ℕ → ℝ, Tendsto R atTop atTop ∧
      (∀ j, 0 < R j ∧ 4 * R j < R (j + 1)) ∧
      ∀ᵐ ω ∂P, ∀ᶠ j : ℕ in atTop, (j : ℝ≥0∞) < X (R j) ω := by
  have hnext : ∀ (j : ℕ) (A : ℝ), ∃ r : ℝ,
      max (4 * A) ((j : ℝ) + 1) < r ∧
        P {ω | X r ω ≤ j} ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 1)) := by
    intro j A
    exact ((eventually_gt_atTop (max (4 * A) ((j : ℝ) + 1))).and
      (hlarge j ((1 / 2 : ℝ) ^ (j + 1)) (by positivity))).exists
  choose next hbound hmeasure using hnext
  let R : ℕ → ℝ := fun j => Nat.rec (next 0 0) (fun j A => next (j + 1) A) j
  have hR0 : R 0 = next 0 0 := rfl
  have hRs : ∀ j, R (j + 1) = next (j + 1) (R j) := fun j => rfl
  have hRge : ∀ j : ℕ, (j : ℝ) + 1 < R j := by
    intro j
    cases j with
    | zero => exact (le_max_right _ _).trans_lt (hbound 0 0)
    | succ j => exact (le_max_right _ _).trans_lt (hbound (j + 1) (R j))
  have hR : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun j => (by linarith [hRge j] : (j : ℝ) ≤ R j))
      tendsto_natCast_atTop_atTop
  have hgap : ∀ j, 0 < R j ∧ 4 * R j < R (j + 1) := by
    intro j
    refine ⟨by linarith [hRge j, j.cast_nonneg (α := ℝ)], ?_⟩
    exact (le_max_left _ _).trans_lt (hbound (j + 1) (R j))
  let E : ℕ → Set Ω := fun j => {ω | X (R j) ω ≤ j}
  have hE : ∀ j, P (E j) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 1)) := by
    intro j
    cases j with
    | zero => exact hmeasure 0 0
    | succ j => exact hmeasure (j + 1) (R j)
  have hsummable : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1)) := by
    simpa only [pow_succ] using summable_geometric_two.mul_right (1 / 2 : ℝ)
  have hsum : (∑' j, P (E j)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hE)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsummable]
    exact ENNReal.ofReal_ne_top
  refine ⟨R, hR, hgap, ?_⟩
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  exact hω.mono (fun j hj => lt_of_not_ge hj)

end PositiveQMetric.S13

#print axioms PositiveQMetric.S13.sparse_escape_subsequence
