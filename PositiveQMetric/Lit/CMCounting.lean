import HigherDimLQGMetric.Sec8b.CountHolder

/-!
# Finite-class Gaussian counting

The change-of-measure and finite-sum Hölder step on pages 85 and 97.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory
open HigherDimLFPP (Rd)
open HigherDimLQGMetric

namespace PositiveQMetric.Lit

open Classical in
/-- Uniformly bounded deterministic shifts and a bound on the shifted count
give the paper's finite-class Hölder estimate, with its explicit constant. -/
theorem cameronMartin_counting_of_bound {d : ℕ} (hd : 2 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistRd d} (hh : IsNormalizedLGF h P)
    {ι : Type*} (S : Finset ι) (A : ι → Set (DistRd d))
    (hA : ∀ i, MeasurableSet (A i)) (F : ι → C(Rd d, ℝ))
    {C : ℝ} (hF : ∀ i, IsCMBounded (F i) C)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {K : ℝ} (hK : 0 ≤ K)
    (hcount : ∀ᵐ ω ∂P,
      ((S.filter (fun i => shiftNorm (h ω) (F i) ∈ A i)).card : ℝ) ≤ K) :
    ∑ i ∈ S, P.real {ω | h ω ∈ A i} ≤
      Real.exp (α * C ^ 2 / (2 * (1 - α))) *
        (S.card : ℝ) ^ (1 - α) * K ^ α := by
  classical
  let p : ℝ := (1 - α)⁻¹
  have hp : 1 < p := (one_lt_inv₀ (by linarith : 0 < 1 - α)).2 (by linarith)
  have hinv : p⁻¹ = 1 - α := inv_inv _
  have hexponent : 1 - p⁻¹ = α := by rw [hinv]; ring
  have hconstant : (p - 1) / 2 * C ^ 2 = α * C ^ 2 / (2 * (1 - α)) := by
    dsimp [p]
    field_simp [sub_ne_zero.mpr (ne_of_gt hα1)]
    ring
  have hbound := cm_holder_count hd hh S A hA F hF hp hK hcount
  rw [hexponent, hinv, hconstant] at hbound
  exact hbound

end PositiveQMetric.Lit
