import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-!
# Summable errors and cutoff-uniform finite intersections

SV-05.7, the probability bookkeeping in Lemma 5.2 and equation (5.6),
paper text lines 1250–1265 (PDF pp. 23–24). The intersection is over
depths for one fixed cutoff; no common event over every cutoff is claimed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set

namespace PositiveQMetric

/-- The exact per-depth failure shape after the spatial mesh union bound. -/
def shellFailureWeight (d : ℕ) (C c : ℝ) (k : ℕ) : ℝ :=
  C * Real.exp ((d : ℝ) * k * Real.log 2 - c * (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2))

theorem summable_shellFailureWeight (d : ℕ) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) :
    Summable (shellFailureWeight d C c) := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2) / n) atTop (𝓝 0) := by
    have hl := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) 1 one_ne_zero).comp hnat
    simpa only [pow_one, one_mul, Function.comp_def, add_neg_cancel_right] using hl
  let D : ℝ := (d : ℝ) * Real.log 2 + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hsmall := hlog.eventually_lt_const (div_pos hc hD)
  have hbound : ∀ᶠ n : ℕ in atTop,
      shellFailureWeight d C c n ≤ C * Real.exp (-(n : ℝ)) := by
    filter_upwards [hsmall, eventually_ge_atTop (1 : ℕ)] with n hn hn1
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlpos : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (by linarith)
    have hh := (div_lt_iff₀ hn0).mp hn
    have hh' : Real.log ((n : ℝ) + 2) * D < c * n := by
      have hh'' := mul_lt_mul_of_pos_right hh hD
      field_simp at hh''
      nlinarith
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
    have hlower : D * n ≤ c * (n : ℝ) ^ 2 / Real.log ((n : ℝ) + 2) := by
      apply (le_div_iff₀ hlpos).mpr
      nlinarith
    dsimp [D] at hlower
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp hbound
  have hshift : Summable (fun n : ℕ => shellFailureWeight d C c (n + N)) := by
    apply Summable.of_nonneg_of_le (fun n => by dsimp [shellFailureWeight]; positivity)
      (fun n => (hN (n + N) (by omega)).trans ?_)
      (Real.summable_exp_neg_nat.mul_left C)
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) N]
  exact (summable_nat_add_iff N).mp hshift

/-- Only the depths between `m` and the fixed cutoff `n` enter this event. -/
def finiteDepthEvent {Ω : Type*} (E : ℕ → ℕ → Set Ω) (m n : ℕ) : Set Ω :=
  ⋂ j ∈ Finset.range (n + 1 - m), E (j + m) n

theorem measurableSet_finiteDepthEvent {Ω : Type*} [MeasurableSpace Ω]
    {E : ℕ → ℕ → Set Ω} (hE : ∀ k n, MeasurableSet (E k n)) (m n : ℕ) :
    MeasurableSet (finiteDepthEvent E m n) :=
  MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => hE _ _

/-- Explicit uniform-high-probability bookkeeping. This lemma is applied
after the fine-shell and field-oscillation events have been constructed. -/
theorem uniform_depth_event_probability {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → ℕ → Set Ω) (hE : ∀ k n, MeasurableSet (E k n))
    (w : ℕ → ℝ) (hw0 : ∀ k, 0 ≤ w k) (hw : Summable w)
    (hfail : ∀ k n, k ≤ n → P.real (E k n)ᶜ ≤ w k) :
    ∃ err : ℕ → ℝ, (∀ m, 0 ≤ err m) ∧ Tendsto err atTop (𝓝 0) ∧
      ∀ m n, m ≤ n →
        1 - err m ≤ P.real (finiteDepthEvent E m n) ∧
        ∀ ω ∈ finiteDepthEvent E m n, ∀ k, m ≤ k → k ≤ n → ω ∈ E k n := by
  let err := fun m => ∑' j : ℕ, w (j + m)
  refine ⟨err, fun m => tsum_nonneg fun j => hw0 _, tendsto_sum_nat_add w, ?_⟩
  intro m n hmn
  have hbad : P.real (finiteDepthEvent E m n)ᶜ ≤ err m := by
    have heq : (finiteDepthEvent E m n)ᶜ =
        ⋃ j ∈ Finset.range (n + 1 - m), (E (j + m) n)ᶜ := by
      ext ω
      simp only [finiteDepthEvent, mem_compl_iff, mem_iInter, not_forall,
        exists_prop, mem_iUnion, not_imp]
    rw [heq]
    calc
      _ ≤ ∑ j ∈ Finset.range (n + 1 - m), P.real (E (j + m) n)ᶜ :=
        measureReal_biUnion_finset_le _ _
      _ ≤ ∑ j ∈ Finset.range (n + 1 - m), w (j + m) :=
        Finset.sum_le_sum fun j hj => hfail _ _ (by simp only [Finset.mem_range] at hj; omega)
      _ ≤ err m := (hw.comp_injective (add_left_injective m)).sum_le_tsum _
        (fun j _ => hw0 _)
  constructor
  · rw [probReal_compl_eq_one_sub (measurableSet_finiteDepthEvent hE m n)] at hbad
    linarith
  · intro ω hω k hmk hkn
    have h := mem_iInter.mp (mem_iInter.mp hω (k - m))
      (Finset.mem_range.mpr (by omega))
    simpa only [Nat.sub_add_cancel hmk] using h

end PositiveQMetric

#print axioms PositiveQMetric.summable_shellFailureWeight
#print axioms PositiveQMetric.uniform_depth_event_probability
