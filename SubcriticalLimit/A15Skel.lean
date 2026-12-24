import SubcriticalLimit.A15Main
import SubcriticalLimit.A08Main
import SubcriticalLimit.A10Main
import SubcriticalLimit.A12Skel

/-!
# The statement `Skel.StA15`

* `of_A06_A09`: from the statements of `StA06` and `StA09`.
* `main`: `StA15 d`.
* `critical`: the form for `StA16` (`Λ = {ζ_c}`, `c₋ = ζ_c`, all `θ < ζ_c/(2√(2d))`); a test that the hypotheses can be met with the full range of `θ`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open PositiveQMetric NonposCharge
open AllChargeCovariance (IsStrongMetric)
open HigherDimLFPP.DGZ (cbox)
open SubcriticalLimit.Skel
open scoped ENNReal

namespace SubcriticalLimit.A15

variable {d : ℕ} [NeZero d]

/-- **`StA15`** from `StA06` and `StA09`. -/
theorem of_A06_A09 (hd : 3 ≤ d) (h6 : StA06 d) (h9 : StA09 d) : StA15 d := main_of hd (A08.of_A06 hd h6) (A10.main_of h9) A12.stA12

/-- **`StA15`, the family modulus.** -/
theorem main (hd : 3 ≤ d) : StA15 d := of_A06_A09 hd (A06.main hd) (A09.main hd)

/-- The form for one metric at the critical parameter. -/
theorem critical (hd : 3 ≤ d) (h : StA15 d) (K : NoiseKernel d) : ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P)
    (D : Distribution d → LSCMetric (Space d)), IsStrongMetric (zetaC d) (Q d (zetaC d)) D → ∀ (R θ ε A : ℝ), 0 < θ → θ < zetaC d / (2 * √(2 * d)) → 0 < ε → 0 < A →
      pE S (fun _ => D) {zetaC d} A ≤ ENNReal.ofReal p₀ → ∃ (m₀ : ℕ) (C₀ : ℝ) (E : Set Ω), 1 ≤ m₀ ∧ 0 < C₀ ∧ MeasurableSet E ∧ P Eᶜ ≤ ENNReal.ofReal ε ∧ ∀ ω ∈ E, ∀ m : ℕ, m₀ ≤ m →
        ∀ x ∈ cbox (0 : Space d) R, ∀ y ∈ cbox (0 : Space d) R, y ∈ cbox x (Real.exp (-m)) →
          intDist (D (S.Hfine ω)).toExtMetric (cbox x (10 * Real.exp (-m))) x y ≤ ENNReal.ofReal (C₀ * A * (m : ℝ) ^ (-θ)) := by
  obtain ⟨p₀, hp₀, h⟩ := h K
  refine ⟨p₀, hp₀, fun {Ω} _ {P} S D hD R θ ε A hθ hθc hε hA hpE => ?_⟩
  have hc : 0 < zetaC d := ST.zetaC_pos (by omega)
  obtain ⟨m₀, C₀, hm₀, hC₀, h⟩ := h S R (zetaC d) θ ε hc hθ hθc hε
  obtain ⟨E, hE, hPE, h⟩ := h {zetaC d} (fun _ => D) ⟨countable_singleton _, singleton_subset_iff.2 ⟨hc, le_rfl⟩, fun ζ hζ => by rw [mem_singleton_iff.1 hζ]; exact hD⟩
    (fun ζ hζ => (mem_singleton_iff.1 hζ).ge) A hA hpE
  exact ⟨m₀, C₀, E, hm₀, hC₀, hE, hPE, fun ω hω => h ω hω _ rfl⟩

end SubcriticalLimit.A15
