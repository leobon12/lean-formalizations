import SubcriticalLimit.A12Main
import SubcriticalLimit.SkelT1

/-! # The statement `Skel.StA12` -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox)
open scoped ENNReal

namespace SubcriticalLimit.A12

variable {d : ℕ} [NeZero d]

/-- **`StA12`**, with `a` between `θ/η` and `1/(2q)` -/
theorem field_event_between {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (R : ℝ) {η θ ε : ℝ}
    (hη : 0 < η) (hθ : 0 < θ) (hθη : θ < η / (2 * Mx.qd d)) (hε : 0 < ε) :
    ∃ (a C₀ : ℝ) (m₀ : ℕ) (F : Set Ω), θ / η < a ∧ a < 1 / (2 * Mx.qd d) ∧ 0 < C₀ ∧ 1 ≤ m₀ ∧ MeasurableSet F ∧ P Fᶜ ≤ ENNReal.ofReal ε ∧ ∀ ω ∈ F, ∀ m : ℕ, m₀ ≤ m →
      (∀ x ∈ cbox (0 : Space d) R, ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(η * Mx.V S (n + m : ℕ) x ω))) ≤ ENNReal.ofReal (C₀ * (m : ℝ) ^ (-θ))) ∧
      ∀ z ∈ Mx.mesh 1 m (cbox (0 : Space d) (R + 1)), Skel.OscLe S m z (Mx.V S m z ω ^ (3 / 4 : ℝ)) ω ∧ a * Real.log m ≤ Mx.V S m z ω := by
  obtain ⟨a, h1, h2⟩ := exists_between (show θ / η < 1 / (2 * Mx.qd d) by rw [div_lt_iff₀ hη]; exact hθη.trans_eq (by ring))
  obtain ⟨C₀, m₀, F, hC, hm₀, hF, hP, h⟩ := field_event S R hη hθ hθη h2 hε
  exact ⟨a, C₀, m₀, F, h1, h2, hC, hm₀, hF, hP, fun ω hω m hm => ⟨(h ω hω m hm).1, fun z hz => ⟨((h ω hω m hm).2 z hz).1 m le_rfl, ((h ω hω m hm).2 z hz).2⟩⟩⟩

/-- **`StA12`, the field event**; `3 ≤ d` is not needed. -/
theorem stA12 : Skel.StA12 d := by
  intro K Ω _ P S R η θ ε hη hθ hθη hε
  obtain ⟨a, C₀, m₀, F, h1, -, h⟩ := field_event_between S R hη hθ hθη hε
  exact ⟨a, C₀, m₀, F, (div_pos hθ hη).trans h1, h⟩

end SubcriticalLimit.A12
