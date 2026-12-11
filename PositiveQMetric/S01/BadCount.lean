import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Data.Fintype.Powerset

/-!
# The finite bad-event count bound

SV-01.16; the consequence of (2.6), paper text lines 347–349.
This deterministic probability lemma isolates the finite-union argument
from the Gaussian restriction inequality in SV-01.15. The intersection
hypothesis is the indicator specialization of that inequality, and is
an explicit premise of this helper, not an assumed annular theorem.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal Classical

namespace PositiveQMetric

/-- The subset-union bound works for extended nonnegative probabilities,
including `q = 0`, without independence or measurability of the events. -/
theorem badCount_le_of_intersection_bounds {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (N : ℕ) (B : Fin N → Set Ω) {δ p : ℝ} (hp : 0 < p)
    (q : ℝ≥0∞) (hq : q ≤ 1)
    (hjoint : ∀ S : Finset (Fin N),
      P (⋂ i ∈ S, B i) ≤ q ^ ((S.card : ℝ) / p)) :
    P {ω | δ * N ≤ ((Finset.univ.filter (fun i => ω ∈ B i)).card : ℝ)} ≤
      (2 : ℝ≥0∞) ^ N * q ^ (δ * N / p) := by
  classical
  let C : Finset (Fin N) → Set Ω := fun S =>
    if δ * N ≤ (S.card : ℝ) then ⋂ i ∈ S, B i else ∅
  have hcover : {ω | δ * N ≤ ((Finset.univ.filter (fun i => ω ∈ B i)).card : ℝ)} ⊆
      ⋃ S : Finset (Fin N), C S := by
    intro ω hω
    let S := Finset.univ.filter (fun i => ω ∈ B i)
    refine mem_iUnion.mpr ⟨S, ?_⟩
    change ω ∈ if δ * N ≤ (S.card : ℝ) then ⋂ i ∈ S, B i else ∅
    have hω' : δ * N ≤ (S.card : ℝ) := hω
    rw [ite_eq_left hω']
    exact mem_iInter.mpr fun i => mem_iInter.mpr fun hi => (Finset.mem_filter.mp hi).2
  have hC (S : Finset (Fin N)) : P (C S) ≤ q ^ (δ * N / p) := by
    dsimp [C]
    split_ifs with hS
    · exact (hjoint S).trans (ENNReal.rpow_le_rpow_of_exponent_ge hq
        (div_le_div_of_nonneg_right hS hp.le))
    · simp
  calc
    _ ≤ P (⋃ S : Finset (Fin N), C S) := measure_mono hcover
    _ ≤ ∑ S : Finset (Fin N), P (C S) := measure_iUnion_fintype_le P C
    _ ≤ ∑ _S : Finset (Fin N), q ^ (δ * N / p) := Finset.sum_le_sum fun S _ => hC S
    _ = (2 : ℝ≥0∞) ^ N * q ^ (δ * N / p) := by
      simp [Finset.sum_const, Fintype.card_finset, nsmul_eq_mul]

/-- Real-number form of the source bound, retaining the source ranges. -/
theorem badCount_real_le_of_intersection_bounds {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (N : ℕ) (B : Fin N → Set Ω) {δ p q : ℝ}
    (_hN : 1 ≤ N) (hδ : 0 < δ ∧ δ ≤ 1) (hp : 1 < p) (hq : 0 ≤ q ∧ q ≤ 1)
    (hjoint : ∀ S : Finset (Fin N),
      P (⋂ i ∈ S, B i) ≤ (ENNReal.ofReal q) ^ ((S.card : ℝ) / p)) :
    P {ω | δ * N ≤ ((Finset.univ.filter (fun i => ω ∈ B i)).card : ℝ)} ≤
      ENNReal.ofReal ((2 : ℝ) ^ N * q ^ (δ * N / p)) := by
  have h := badCount_le_of_intersection_bounds P N B (δ := δ) (lt_trans zero_lt_one hp)
    (ENNReal.ofReal q) (by simpa using ENNReal.ofReal_le_ofReal hq.2) hjoint
  have hexp : 0 ≤ δ * N / p :=
    div_nonneg (mul_nonneg hδ.1.le (Nat.cast_nonneg N)) (le_of_lt (lt_trans zero_lt_one hp))
  simpa only [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ N),
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_rpow_of_nonneg hq.1 hexp] using h

#print axioms badCount_le_of_intersection_bounds
#print axioms badCount_real_le_of_intersection_bounds

end PositiveQMetric
