import PositiveQMetric.Field.LFPP
import HigherDimLQGMetric.Select.Internal

/-!
# LFPP path infima are internal metric distances

For a continuous weight and an open constraint set, the infimum over piecewise `C¹`
paths agrees with the internal metric of the global LFPP metric. This identifies
the two uses of `D_h^ε(·,·;U)` in §2, including disconnected domains and infinity.

The proof reuses the library's rational-chain formula for internal distances.
A chain step is shorter than the distance to the complement, so a near-minimizing
piecewise `C¹` path for that step stays in the constraint set.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set
open scoped ENNReal

namespace PositiveQMetric

open HigherDimLQGMetric

private theorem fieldDistIn_le_chainStep {d : ℕ} (ξ : ℝ) (φ : C(Space d, ℝ))
    (U : Set (Space d)) (x y : Space d) :
    fieldDistIn ξ φ U x y ≤ (fieldLfppMetric ξ φ).chainStep U x y := by
  let D := fieldLfppMetric ξ φ
  change fieldDistIn ξ φ U x y ≤ D.chainStep U x y
  unfold ContMetric.chainStep
  split_ifs with hsmall
  · rw [show edist (D.pt x) (D.pt y) = fieldLfppE ξ φ x y from
      fieldLfppMetric_edist ξ φ x y] at hsmall ⊢
    refine le_of_forall_gt fun b hb => ?_
    have hlt : fieldLfppE ξ φ x y < min b (D.bdDist U x) := lt_min hb hsmall
    unfold fieldLfppE at hlt
    obtain ⟨P, hPcost⟩ := iInf_lt_iff.1 hlt
    have hPU : MapsTo P.1 (Icc 0 1) U := by
      intro t ht
      by_contra hnot
      have hbd : D.bdDist U x ≤ edist (D.pt x) (D.pt (P.1 t)) :=
        Metric.infEDist_le_edist_of_mem (D.mem_compl_image_pt.2 hnot)
      have hpoint : edist (D.pt x) (D.pt (P.1 t)) ≤ lfppLen ξ φ P.1 := by
        rw [ContMetric.edist_pt]
        have hh := ((D.ofReal_le_len P.1 ht.1).trans (D.len_mono P.1 le_rfl ht.2)).trans
          (fieldLfppMetric_len_le_lfppLen (ξ := ξ) φ P.2 le_rfl le_rfl)
        simpa only [P.2.source, lfppLen, HigherDimLFPP.lfppIntegrand] using hh
      exact (not_le_of_gt (hPcost.trans_le (min_le_right _ _))) (hbd.trans hpoint)
    exact (fieldDistIn_le_lfppLen P.2 hPU).trans_lt (hPcost.trans_le (min_le_left _ _))
  · exact le_top

/-- Piecewise `C¹` competitors bound the actual internal metric, for any constraint. -/
theorem fieldLfppMetric_internal_le_weightedDistanceIn {d : ℕ} (ξ : ℝ)
    (φ : C(Space d, ℝ)) (U : Set (Space d)) (x y : Space d) :
    (fieldLfppMetric ξ φ).internal U x y ≤ weightedDistanceIn ξ φ U x y := by
  unfold weightedDistanceIn fieldDistIn
  refine le_iInf fun P => ?_
  have h := (fieldLfppMetric ξ φ).internal_le_len zero_le_one P.2.1.continuousOn P.2.2
  rw [P.2.1.source, P.2.1.target] at h
  exact h.trans (fieldLfppMetric_len_le_lfppLen (ξ := ξ) φ P.2.1 le_rfl le_rfl)

/-- For an open set, the literal piecewise `C¹` path infimum is the internal distance
of the whole-space LFPP metric. No connectedness assumption is needed. -/
theorem weightedDistanceIn_eq_internal {d : ℕ} (ξ : ℝ) (φ : C(Space d, ℝ))
    {U : Set (Space d)} (hU : IsOpen U) (x y : Space d) :
    weightedDistanceIn ξ φ U x y = (fieldLfppMetric ξ φ).internal U x y := by
  refine le_antisymm ?_ (fieldLfppMetric_internal_le_weightedDistanceIn ξ φ U x y)
  let D := fieldLfppMetric ξ φ
  change fieldDistIn ξ φ U x y ≤ D.internal U x y
  rw [D.internal_eq_chainInf (fieldLfppMetric_isLength ξ φ) hU]
  refine le_iInf fun l => ?_
  have hchain : ∀ (l : List (Space d)) (x y : Space d),
      fieldDistIn ξ φ U x y ≤ D.chainVal U x l y := by
    intro l
    induction l with
    | nil => exact fieldDistIn_le_chainStep ξ φ U
    | cons q l ih =>
      intro x y
      exact (fieldDistIn_triangle φ.continuous x q y).trans
        (add_le_add (fieldDistIn_le_chainStep ξ φ U x q) (ih q y))
  exact hchain _ x y

/-- The unbundled continuous-field form of the internal-distance identification. -/
theorem fieldDistIn_eq_internal {d : ℕ} (ξ : ℝ) {φ : Space d → ℝ}
    (hφ : Continuous φ) {U : Set (Space d)} (hU : IsOpen U) (x y : Space d) :
    fieldDistIn ξ φ U x y = (fieldLfppMetric ξ ⟨φ, hφ⟩).internal U x y :=
  weightedDistanceIn_eq_internal ξ ⟨φ, hφ⟩ hU x y

/-- The paper's constrained mollified LFPP formula is its actual internal metric. -/
theorem lfppDistanceIn_eq_internal {d : ℕ} (ξ : ℝ) (ρ : Mollifier d) (ε : Scale)
    (h : Distribution d) {U : Set (Space d)} (hU : IsOpen U) (x y : Space d) :
    lfppDistanceIn ξ ρ ε h U x y = (lfppMetric ξ ρ ε h).internal U x y :=
  weightedDistanceIn_eq_internal ξ (mollifiedField ρ ε h) hU x y

end PositiveQMetric
