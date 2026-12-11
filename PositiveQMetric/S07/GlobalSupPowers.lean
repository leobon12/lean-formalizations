import PositiveQMetric.S07.Inputs
import Mathlib.Tactic

/-!
# Global supremum powers for the selected core

SV-07.7, proof of Lemma 7.2 and (7.4), paper text lines 1544–1553.
This is the exponential-in-depth moment estimate before restriction to
the selected-depth event. No independence of that event is used.
-/

noncomputable section
open MeasureTheory

namespace PositiveQMetric

private theorem global_sup_power_identity {Ω : Type*} (Z : Ω → ℝ)
    {L c ξ q : ℝ} (hL : 0 ≤ L) (r : ℕ) :
    (fun ω => (L * Real.exp (c * r) * Real.exp (ξ * Z ω)) ^ q) =
      fun ω => (L ^ q * Real.exp (q * c * r)) * Real.exp (q * ξ * Z ω) := by
  funext ω
  rw [Real.mul_rpow (mul_nonneg hL (Real.exp_pos _).le) (Real.exp_pos _).le,
    Real.mul_rpow hL (Real.exp_pos _).le, ← Real.exp_mul, ← Real.exp_mul]
  congr 2 <;> ring

private theorem global_sup_power_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ} {L c ξ q C A : ℝ} (hL : 0 ≤ L)
    (hc : 0 ≤ c) (hq : 0 < q) (hC : 0 < C) (r : ℕ)
    (hInt : Integrable (fun ω => Real.exp (q * ξ * Z ω)) P)
    (hBound : (∫ ω, Real.exp (q * ξ * Z ω) ∂P) ≤ Real.exp (C * (r+1)))
    (hA : A = L ^ q + q * c + C + 1) :
    Integrable (fun ω => (L * Real.exp (c * r) * Real.exp (ξ * Z ω)) ^ q) P ∧
      (∫ ω, (L * Real.exp (c * r) * Real.exp (ξ * Z ω)) ^ q ∂P) ≤
        Real.exp (A * (r+1)) := by
  rw [global_sup_power_identity Z hL r]
  constructor
  · exact hInt.const_mul _
  · rw [integral_const_mul]
    calc
      L ^ q * Real.exp (q * c * r) * (∫ ω, Real.exp (q * ξ * Z ω) ∂P) ≤
          L ^ q * Real.exp (q * c * r) * Real.exp (C * (r+1)) :=
        mul_le_mul_of_nonneg_left hBound (by positivity)
      _ ≤ Real.exp (L ^ q) * Real.exp (q * c * r) * Real.exp (C * (r+1)) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
            (Real.add_one_le_exp _)) (Real.exp_pos _).le)
          (Real.exp_pos _).le
      _ = Real.exp (L ^ q + q * c * r + C * (r+1)) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (A * (r+1)) := by
        apply Real.exp_le_exp.mpr
        subst A
        have hLq : 0 ≤ L ^ q := Real.rpow_nonneg hL _
        have hqc : 0 ≤ q * c := mul_nonneg hq.le hc
        have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        nlinarith

/-- Both core and terminal branches have the same exponential depth
budget, directly from the earlier Gaussian supremum moment input. -/
theorem global_sup_power_moments {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {H X : ℕ → Ω → C(Space d, ℝ)}
    (hSup : S02GlobalSupMomentInput P H X)
    {L c ξ q R : ℝ} (hL : 0 ≤ L) (hc : 0 ≤ c) (hξ : 0 < ξ)
    (hq : 0 < q) (hR : 0 < R) :
    ∃ A : ℝ, 0 < A ∧ ∀ r : ℕ,
      (Integrable (fun ω =>
        (L * Real.exp (c * r) * Real.exp (ξ * s07_globalSup (H r ω) R)) ^ q) P ∧
       (∫ ω, (L * Real.exp (c * r) * Real.exp (ξ * s07_globalSup (H r ω) R)) ^ q ∂P)
         ≤ Real.exp (A * (r+1))) ∧
      (Integrable (fun ω =>
        (L * Real.exp (c * r) * Real.exp (ξ * s07_globalSup (X r ω) R)) ^ q) P ∧
       (∫ ω, (L * Real.exp (c * r) * Real.exp (ξ * s07_globalSup (X r ω) R)) ^ q ∂P)
         ≤ Real.exp (A * (r+1))) := by
  obtain ⟨C, hC, hBounds⟩ := hSup (q * ξ) R (mul_pos hq hξ) hR
  refine ⟨L ^ q + q * c + C + 1, by positivity, fun r => ?_⟩
  exact ⟨global_sup_power_bound hL hc hq hC r (hBounds r).1.1 (hBounds r).1.2 rfl,
    global_sup_power_bound hL hc hq hC r (hBounds r).2.1 (hBounds r).2.2 rfl⟩

end PositiveQMetric
