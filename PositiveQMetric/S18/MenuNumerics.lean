import PositiveQMetric.S04.RandomCore
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-!
# Numerical rate extraction for SV-18.3

The polynomial-contact-menu paragraph after Lemma 13.29, paper text lines
4235–4242. These lemmas extract all exponential rates from the predecessor's
`exp(-c m²/log(m+2))` bound and prove the exact logarithmic cutoff estimates.
They do not assume or assert that the geometric contact menus exist.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology
namespace PositiveQMetric

/-- The numerical part of SV-18.3(3), uniform in every index carried by the
predecessor tail bound. The stronger double-exponential tail is unnecessary. -/
theorem superexponential_tail_to_exponential {ι : Type*} (f : ι → ℕ → ℝ)
    {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hf : ∀ i m, f i m ≤ C * Real.exp
      (-c * (m : ℝ) ^ 2 / Real.log ((m : ℝ) + 2))) :
    ∀ A : ℝ, 0 < A → ∃ CA : ℝ, 0 < CA ∧
      ∀ i m, f i m ≤ CA * Real.exp (-A * (m : ℝ)) := by
  intro A _hA
  let w : ℕ → ℝ := fun m => Real.exp
    (A * (m : ℝ) - c * (m : ℝ) ^ 2 / Real.log ((m : ℝ) + 2))
  have hw : Summable w := summable_goodDepth_weight hc
  have hw0 : 0 < ∑' m, w m := by
    exact lt_of_lt_of_le (Real.exp_pos _) (hw.le_tsum 0 (fun _ _ => (Real.exp_pos _).le))
  refine ⟨C * ∑' m, w m, mul_pos hC hw0, fun i m => ?_⟩
  calc
    f i m ≤ C * Real.exp (-c * (m : ℝ) ^ 2 / Real.log ((m : ℝ) + 2)) := hf i m
    _ = C * w m * Real.exp (-A * (m : ℝ)) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ (C * ∑' j, w j) * Real.exp (-A * (m : ℝ)) := by
      gcongr
      exact hw.le_tsum m (fun _ _ => (Real.exp_pos _).le)

/-- At `mδ=ceil(a log δ⁻¹)` an exponential depth tail becomes a power of δ. -/
theorem exponential_depth_cutoff_le_rpow {δ a A : ℝ}
    (hδ : 0 < δ) (_hδ1 : δ < 1) (_ha : 0 < a) (hA : 0 ≤ A) :
    Real.exp (-A * (⌈a * Real.log δ⁻¹⌉₊ : ℝ)) ≤ δ ^ (A * a) := by
  rw [Real.rpow_def_of_pos hδ]
  apply Real.exp_le_exp.mpr
  have hceil := mul_le_mul_of_nonneg_left (Nat.le_ceil (a * Real.log δ⁻¹)) hA
  rw [Real.log_inv] at hceil ⊢
  nlinarith

/-- Exponential grid growth up to the logarithmic cutoff has polynomial size. -/
theorem exponential_grid_cutoff_le_rpow {δ a B : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) (ha : 0 ≤ a) (hB : 0 ≤ B) :
    Real.exp (B * (⌈a * Real.log δ⁻¹⌉₊ : ℝ)) ≤
      Real.exp B * δ ^ (-(a * B)) := by
  have hlog : 0 ≤ Real.log δ⁻¹ := by
    rw [Real.log_inv]
    exact neg_nonneg.mpr (Real.log_nonpos hδ.le hδ1.le)
  have hceil := Nat.ceil_lt_add_one (mul_nonneg ha hlog)
  rw [Real.rpow_def_of_pos hδ, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left hceil.le hB
  rw [Real.log_inv] at h ⊢
  nlinarith

/-- The spatial union bound in SV-18.3: the cutoff exponent pays for both
polynomially many candidates and the requested polynomial failure rate. -/
theorem polynomial_candidates_times_depth_tail {δ a A K Cgrid Ctail : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) (ha : 0 < a) (hA : 0 ≤ A)
    (hgrid : 0 ≤ Cgrid) (htail : 0 ≤ Ctail) :
    (Cgrid * δ ^ (-K)) *
        (Ctail * Real.exp (-A * (⌈a * Real.log δ⁻¹⌉₊ : ℝ))) ≤
      (Cgrid * Ctail) * δ ^ (A * a - K) := by
  calc
    _ ≤ (Cgrid * δ ^ (-K)) * (Ctail * δ ^ (A * a)) := by
      gcongr
      exact exponential_depth_cutoff_le_rpow hδ hδ1 ha hA
    _ = (Cgrid * Ctail) * δ ^ (A * a - K) := by
      rw [show A * a - K = -K + A * a by ring, Real.rpow_add hδ]
      ring

end PositiveQMetric

#print axioms PositiveQMetric.superexponential_tail_to_exponential
#print axioms PositiveQMetric.exponential_depth_cutoff_le_rpow
#print axioms PositiveQMetric.exponential_grid_cutoff_le_rpow
#print axioms PositiveQMetric.polynomial_candidates_times_depth_tail
