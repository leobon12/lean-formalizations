import ThickPoints.MgMain
import ThickPoints.MgOrder
import ThickPoints.MgBands
import ThickPoints.MaMain
import ThickPoints.MbMain
import ThickPoints.McMain
import ThickPoints.HaChoice
import ThickPoints.MgKolmMain
import ThickPoints.MdMain
import Mathlib

/-!
# Steps H12, H13, H14 without hypotheses

`main_H12`, `main_H13`, `main_H14` in the words of `SkelRT7.lean`; `graphs_in_thick_sets` is Theorem 11.1 word for word as in `Proofs.lean`;
`alphaC_order` ("`α_c(d)` has order `√d`") has the bounds `0 < α_c(d) ≤ √(2(d-1))` of Theorem 1.1 as its hypothesis, like `StH14`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set Asymptotics
open PositiveQMetric
open ThickPoints.RT7

namespace ThickPoints.Mg

universe u

/-- H9: `Mc.main_H9` with H4, H6, H7, H8 put in. -/
theorem main_H9 : StH9 := Mc.main_H9 Ha.main_H4 Kol.stH6 Ma.main_H7 Mb.main_H8

/-- **H12, Theorem 11.1, the graphs.** -/
theorem main_H12 : StH12 := main_H12_of main_H9 Md.main_H10 main_H11

/-- **H13, Theorem 11.1, the covering dimension.** -/
theorem main_H13 : StH13 := main_H13_of main_H12

/-- **H14, `α_c(d)` has order `√d`.** -/
theorem main_H14 : StH14 := main_H14_of main_H12

/-- **Theorem 11.1**, the statement of `Proofs.lean`. -/
theorem graphs_in_thick_sets : ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ c₀ < 1 ∧ 0 < c₁ ∧
    ∀ (d : ℕ) {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d) (_ : IsLogField h P) (ρ : SmoothDensity d),
      (∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ c₀ * d → ∀ᵐ ω ∂P, ∀ U : Set (Space d), IsOpen U → U.Nonempty →
        ∃ (a : Fin k → ℝ) (r : ℝ) (f : (Fin k → ℝ) → Fin (d - k) → ℝ), 0 < r ∧ ContinuousOn f (Icc a fun i => a i + r) ∧
          ∀ v ∈ Icc a fun i => a i + r, graphPoint v (f v) ∈ thick ρ (h ω) (c₁ * √d) ∩ U) ∧
      (1 ≤ c₀ * d → ∀ᵐ ω ∂P, ∀ U : Set (Space d), IsOpen U → U.Nonempty → ∀ α, 0 < α → α ≤ c₁ * √d →
        ((⌊c₀ * d⌋₊ : ℕ) : WithBot ℕ∞) ≤ coveringDim ↥(thick ρ (h ω) α ∩ U)) := graphs_and_dim_of_H12 main_H12

/-- "`α_c(d)` has order `√d`", from the bounds of Theorem 1.1. -/
theorem alphaC_order (hb : ∀ d : ℕ, 3 ≤ d → 0 < alphaC d ∧ alphaC d ≤ √(2 * ((d : ℝ) - 1))) : alphaC =Θ[atTop] fun d : ℕ => √d :=
  alphaC_order_of_H12 main_H12 hb

end ThickPoints.Mg
