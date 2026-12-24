import ChargeContinuity.B2Exit
import ChargeContinuity.B2Hold

/-!
# Exits and a Hölder lower bound

`main : Skel.StB1 d K → Skel.StB2 d K`. Part (a) is `exits` with `Φ(x) = 3x`; part (b) is `hoelder`, which needs only (a).
`main_a`, `main_b`: the two parts separately, with the allowance `pm` of `StB1`.
-/

set_option autoImplicit false
noncomputable section
open TopologicalSpace Set
open PositiveQMetric StrongConfluence
open NonposCharge (Setup)
open ChargeContinuity.Skel

namespace ChargeContinuity.B2
variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

/-- **`StB2`(a)**; the allowance is the one of `StB1` -/
theorem main_a (hB1 : StB1 d K) (hd : 2 ≤ d) : ∃ pm : ℝ, 0 < pm ∧ ∀ b Λ : ℝ, ExitSt K pm b Λ := by
  obtain ⟨pm, hpm, h⟩ := hB1 hd
  refine ⟨pm, hpm, fun b Λ F hF => ?_⟩
  obtain ⟨c, C, hc, hC, h1⟩ := exits hd (h b Λ) hF
  exact ⟨c, C, fun x => 3 * x, hc, hC, A1.InT.id.const_mul (by norm_num), h1⟩

/-- **`StB2`(b)** -/
theorem main_b (hB1 : StB1 d K) (hd : 2 ≤ d) : ∃ pm : ℝ, 0 < pm ∧ ∀ b Λ : ℝ, ∃ b₁ : ℝ, 0 < b₁ ∧ ∀ F : Set (Space d), Bornology.IsBounded F → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (T : Set ℝ) (θ : ℝ), IsPar K χ D b Λ T → 0 < θ → θ ≤ 1 → Low K D T θ pm →
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} (S : Setup K P) (g : Ω → Distr d), IsXh S g → ∀ n : ℕ,
        Off P (C * Real.exp (-c * n)) fun ω => ∀ t ∈ T, ∀ x ∈ F, ∀ y ∈ F, ENNReal.ofReal (θ * Real.exp (-C * n) * min ‖x - y‖ 1 ^ b₁) ≤ D t (g ω) (x, y) :=
  let ⟨pm, hpm, h⟩ := main_a hB1 hd
  ⟨pm, hpm, fun b Λ => hoelder hd (h b Λ)⟩

/-- **`StB2`**, from `StB1` -/
theorem main (hB1 : StB1 d K) : StB2 d K := fun hd =>
  let ⟨pm, hpm, h⟩ := main_a hB1 hd
  ⟨pm, hpm, fun b Λ => ⟨h b Λ, hoelder hd (h b Λ)⟩⟩

end ChargeContinuity.B2
