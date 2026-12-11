import PositiveQMetric.Field.WholeSpace
import HigherDimLQGMetric.Sec8b.CountHolder
import Mathlib.Tactic

/-!
# Gaussian and power arithmetic for SV-18.22

Proposition 13.31, the unnumbered Gaussian bound following (13.31), paper
text lines 4483–4497. The Cameron–Martin/Hölder theorem is reused on the
actual normalized LGF carrier, with arbitrary signed continuous profiles
having the proved CM bound. The shifted events must be Borel representatives.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open HigherDimLQGMetric
namespace PositiveQMetric

open Classical in
/-- The checked CM finite-count inequality in the source parameter `α`.
`shiftNorm` includes the unit-sphere repinning; identifying its count with the
geometric output count is the separate pinning obligation of SV-18.22. -/
theorem cm_holder_count_alpha {d : ℕ} (hd : 2 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → Distribution d} (hh : IsNormalizedLGF h P)
    {ι : Type*} (S : Finset ι) (A : ι → Set (Distribution d))
    (hA : ∀ i, MeasurableSet (A i)) (F : ι → C(Space d, ℝ))
    {M α K : ℝ} (hF : ∀ i, IsCMBounded (F i) M)
    (hα0 : 0 < α) (hα1 : α < 1) (hK : 0 ≤ K)
    (hcount : ∀ᵐ ω ∂P,
      ((S.filter (fun i => shiftNorm (h ω) (F i) ∈ A i)).card : ℝ) ≤ K) :
    ∑ i ∈ S, P.real {ω | h ω ∈ A i} ≤
      Real.exp (α / (2 * (1 - α)) * M ^ 2) *
        (S.card : ℝ) ^ (1 - α) * K ^ α := by
  have hden : 0 < 1 - α := sub_pos.mpr hα1
  have hp : 1 < 1 / (1 - α) := (lt_div_iff₀ hden).mpr (by linarith)
  have hinv : (1 / (1 - α))⁻¹ = 1 - α := by simp
  have he : (1 / (1 - α) - 1) / 2 = α / (2 * (1 - α)) := by
    field_simp
    ring
  have hcm := cm_holder_count hd hh S A hA F hF hp hK hcount
  simpa only [hinv, he, sub_sub_cancel, mul_assoc] using hcm

/-- The source's choice of a Hölder exponent with strictly positive decay. -/
theorem exists_holder_exponent {d κ θ : ℝ} (hd : 0 ≤ d)
    (hκ : 0 < κ) (hθ : 0 < θ) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ 0 < α * κ * θ - 2 * d * (1 - α) := by
  have hprod : 0 < κ * θ := mul_pos hκ hθ
  have hden : 0 < 2 * d + κ * θ := by positivity
  let α : ℝ := (2 * d + κ * θ / 2) / (2 * d + κ * θ)
  refine ⟨α, div_pos (by positivity) hden, (div_lt_one hden).mpr (by linarith), ?_⟩
  have hid : α * κ * θ - 2 * d * (1 - α) = κ * θ / 2 := by
    dsimp [α]
    field_simp
    ring
  rw [hid]
  positivity

/-- The exact exponent absorption in SV-18.22, using `r ≥ κm` and the upper
microscopic-unit bound. The remaining `(1-α)m` is harmless positive reserve. -/
theorem microscopic_power_absorption {q ε α κ θ m r : ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1) (hε : 0 < ε)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hκ : 0 ≤ κ) (_hθ : 0 ≤ θ)
    (hm : 0 ≤ m) (hr : κ * m ≤ r) (hunit : q ≤ ε ^ θ) :
    q ^ (m - α * (m - r)) ≤ ε ^ (α * κ * θ * m) := by
  have hpow : α * κ * m ≤ m - α * (m - r) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hα1) hm,
      mul_nonneg hα0 (sub_nonneg.mpr hr)]
  have hexp : 0 ≤ α * κ * m := by positivity
  calc
    q ^ (m - α * (m - r)) ≤ q ^ (α * κ * m) :=
      Real.rpow_le_rpow_of_exponent_ge hq hq1 hpow
    _ ≤ (ε ^ θ) ^ (α * κ * m) := Real.rpow_le_rpow hq.le hunit hexp
    _ = ε ^ (α * κ * θ * m) := by
      rw [← Real.rpow_mul hε.le]
      congr 1
      ring

/-- The displayed positive power of ε after including the deterministic-label
cardinality cost. This is precisely the numerical conclusion of SV-18.22. -/
theorem gaussian_count_power_decay {q ε α κ θ m r d : ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1) (hε : 0 < ε)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hκ : 0 ≤ κ) (hθ : 0 ≤ θ)
    (hm : 0 ≤ m) (hr : κ * m ≤ r) (hunit : q ≤ ε ^ θ) :
    ε ^ (-2 * d * m * (1 - α)) * q ^ (m - α * (m - r)) ≤
      ε ^ ((α * κ * θ - 2 * d * (1 - α)) * m) := by
  calc
    _ ≤ ε ^ (-2 * d * m * (1 - α)) * ε ^ (α * κ * θ * m) :=
      mul_le_mul_of_nonneg_left
        (microscopic_power_absorption hq hq1 hε hα0 hα1 hκ hθ hm hr hunit)
        (Real.rpow_nonneg hε.le _)
    _ = _ := by
      rw [← Real.rpow_add hε]
      congr 1
      ring

end PositiveQMetric

#print axioms PositiveQMetric.cm_holder_count_alpha
#print axioms PositiveQMetric.exists_holder_exponent
#print axioms PositiveQMetric.microscopic_power_absorption
#print axioms PositiveQMetric.gaussian_count_power_decay
