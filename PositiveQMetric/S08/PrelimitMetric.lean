import PositiveQMetric.S12.PrelimitWeyl
import PositiveQMetric.S08.Proposition82

/-!
# The project's prelimit metric satisfies the two LFPP comparisons of Proposition 8.2

SV-08.1 (shared vocabulary) and SV-08.13. `proposition_8_2` takes the prelimit metric `D_N(ω)` as a
parameter with two properties: its internal distances in open sets are bounded by the constrained
LFPP distances of the terminal field, and its distances dominate the whole-space LFPP distance.
Both hold, with equality, for the shared prelimit metric `(approximationLSCMetric ξ ρ ε g).toExtMetric`
(V-0 carrier, S01/S12) with field `mollifiedField ρ ε g`.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open HigherDimLQGMetric (addFun)

variable {d : ℕ}

theorem perturbationMollified_zero (ρ : Mollifier d) (ε : Scale) :
    perturbationMollified ρ ε 0 = 0 := by
  ext x
  simp only [perturbationMollified, mollifiedField, ContinuousMap.coe_mk, ContinuousMap.zero_apply]
  change HigherDimLQGMetric.ofCont 0 (mollifierTest ρ ε x) = 0
  rw [HigherDimLQGMetric.ofCont_apply]
  simp

theorem mollify_addFun_zero (ρ : Mollifier d) (ε : Scale) (g : Distribution d) :
    mollify ρ ε (addFun g 0) = mollify ρ ε g := by
  funext x
  rw [mollify_addFun]
  have := congrArg (fun f : C(Space d, ℝ) => f x) (perturbationMollified_zero ρ ε)
  simp only [perturbationMollified, mollifiedField, ContinuousMap.coe_mk,
    ContinuousMap.zero_apply] at this
  rw [this, add_zero]

/-- Internal distances of the shared prelimit metric are the constrained LFPP distances. -/
theorem approximation_internal_le (ξ : ℝ) (ρ : Mollifier d) (ε : Scale) (g : Distribution d)
    {U : Set (Space d)} (hU : IsOpen U) (x y : Space d) (hx : x ∈ U) (hy : y ∈ U) :
    (approximationLSCMetric ξ ρ ε g).toExtMetric.internal U (⟨x, hx⟩, ⟨y, hy⟩) ≤
      weightedDistanceIn ξ (mollifiedField ρ ε g) U x y := by
  set E := (approximationLSCMetric ξ ρ ε g).toExtMetric
  have h := approximation_weighted_internal_eq_lfppDistanceIn ξ ρ ε g 0 hU ⟨x, hx⟩ ⟨y, hy⟩
  have hw : (fun z => Real.exp (ξ * perturbationMollified ρ ε 0 z)) = fun _ => (1 : ℝ) := by
    funext z; rw [perturbationMollified_zero]; simp
  rw [E.weighted_congr hw _ continuous_const _ (fun _ => one_pos),
    ExtMetric.internal_weighted_const E one_pos, ENNReal.ofReal_one, one_mul] at h
  rw [h]
  unfold lfppDistanceIn
  rw [mollify_addFun_zero]
  exact le_rfl

/-- Distances of the shared prelimit metric are the whole-space LFPP distances. -/
theorem approximation_lfppMetric_le (ξ : ℝ) (ρ : Mollifier d) (ε : Scale) (g : Distribution d)
    (x y : Space d) :
    ENNReal.ofReal (HigherDimLQGMetric.DGZ.lfppMetric ξ (mollifiedField ρ ε g) x y) ≤
      (approximationLSCMetric ξ ρ ε g).toExtMetric (x, y) := by
  change _ ≤ lfppDistance ξ ρ ε g x y
  unfold lfppDistance lfppDistanceIn
  rw [weightedDistanceIn_eq_ofReal ξ (continuous_mollify ρ ε g)
    (HigherDimLFPP.PcwJoined.of_convex convex_univ (mem_univ x) (mem_univ y))]
  rfl

end PositiveQMetric

#print axioms PositiveQMetric.approximation_internal_le
#print axioms PositiveQMetric.approximation_lfppMetric_le
