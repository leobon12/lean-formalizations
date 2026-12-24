import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Group.Integral

/-!
# Changes of variables for the square integrals of increments
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory

namespace OddDimQuantumCones.Vb

/-- The reflected increment has the same square integral, for every `t`. -/
lemma integral_incr_sq_reflect (g : ℝ → ℝ) (t r : ℝ) :
    ∫ x, (g (t + r - x) - g (t - x)) ^ 2 = ∫ x, (g (x + r) - g x) ^ 2 := by
  rw [← integral_sub_left_eq_self (fun x => (g (x + r) - g x) ^ 2) volume t]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [show t - x + r = t + r - x by ring]

lemma integrable_incr_sq_reflect {g : ℝ → ℝ} {r : ℝ} (h : Integrable fun x => (g (x + r) - g x) ^ 2) (t : ℝ) :
    Integrable fun x => (g (t + r - x) - g (t - x)) ^ 2 := by
  refine (h.comp_sub_left t).congr (ae_of_all _ fun x => ?_)
  simp only [show t - x + r = t + r - x by ring]

/-- The increment by `-r` has the same square integral. -/
lemma integral_incr_sq_neg (g : ℝ → ℝ) (r : ℝ) :
    ∫ x, (g (x + -r) - g x) ^ 2 = ∫ x, (g (x + r) - g x) ^ 2 := by
  rw [← integral_add_right_eq_self (fun x => (g (x + -r) - g x) ^ 2) r]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [add_neg_cancel_right]
  ring

lemma integrable_incr_sq_neg {g : ℝ → ℝ} {r : ℝ} (h : Integrable fun x => (g (x + r) - g x) ^ 2) :
    Integrable fun x => (g (x + -r) - g x) ^ 2 := by
  refine (h.comp_add_right (-r)).congr (ae_of_all _ fun x => ?_)
  simp only [neg_add_cancel_right]
  ring

lemma integral_incr_sq_abs (g : ℝ → ℝ) (r : ℝ) :
    ∫ x, (g (x + |r|) - g x) ^ 2 = ∫ x, (g (x + r) - g x) ^ 2 := by
  rcases abs_choice r with h | h <;> rw [h]
  exact integral_incr_sq_neg g r

lemma integrable_incr_sq_of_abs {g : ℝ → ℝ} {r : ℝ} (h : Integrable fun x => (g (x + |r|) - g x) ^ 2) :
    Integrable fun x => (g (x + r) - g x) ^ 2 := by
  rcases abs_choice r with e | e <;> rw [e] at h
  · exact h
  · simpa using integrable_incr_sq_neg h

end OddDimQuantumCones.Vb
