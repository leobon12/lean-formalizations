import PositiveQMetric.Prelim.E22PinningCoupling

/-! Add the pinned field to the uniformly coupled approximation family. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open HigherDimLFPP
open scoped ENNReal

namespace PositiveQMetric

theorem e22_pinned_approximation
    {d : ℕ} {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {base : ℕ → Rd d → Ω → ℝ} {field : α → ℕ → Rd d → Ω → ℝ}
    {pinned : ℕ → Rd d → Ω → ℝ} (tag₀ : α)
    {ν : ℕ → Measure (Rd d)} {g : Rd d → Ω → ℝ} {pin : Ω → ℝ} {R T : ℝ}
    (happrox : E22ApproximationInput P base field R)
    (hpin : E22PinningInput P (field tag₀) pinned ν g pin R T) :
    E22ApproximationInput P base (Sum.elim field (fun _ : Unit => pinned)) R := by
  intro δ hδ0 hδ1
  let ε := δ / 2 / 2
  have hε0 : 0 < ε := ENNReal.half_pos (ENNReal.half_pos hδ0.ne').ne'
  have hεle : ε ≤ δ := (ENNReal.half_le_self (a := δ / 2)).trans (ENNReal.half_le_self (a := δ))
  have hε1 : ε < 1 := hεle.trans_lt hδ1
  have hbudget : ε + (ε + ε) ≤ δ := by
    calc
      _ ≤ (ε + ε) + (ε + ε) := add_le_add (le_add_self) le_rfl
      _ = δ := by dsimp [ε]; simp only [ENNReal.add_halves]
  obtain ⟨A, hA, herror⟩ := happrox ε hε0 hε1
  obtain ⟨B, hB, hpinned⟩ := e22_pinning_coupling hpin hε0 hε1
  refine ⟨A + 2 * B, by positivity, ?_⟩
  intro tag n
  have hS : 1 ≤ Real.sqrt ((n : ℝ) + 1) :=
    Real.one_le_sqrt.mpr (by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith)
  cases tag with
  | inl tag =>
      refine (measure_mono (t := {ω | ∃ z ∈ Osc.box (0 : Rd d) R,
        A * Real.sqrt ((n : ℝ) + 1) < |field tag n z ω - base n z ω|}) ?_).trans
        ((herror tag n).trans hεle)
      intro ω hω
      obtain ⟨z, hz, he⟩ := hω
      exact ⟨z, hz, lt_of_le_of_lt (by nlinarith) he⟩
  | inr tag =>
      refine (measure_mono (t := {ω | ∃ z ∈ Osc.box (0 : Rd d) R,
        A * Real.sqrt ((n : ℝ) + 1) < |field tag₀ n z ω - base n z ω|} ∪
        {ω | ∃ z ∈ Osc.box (0 : Rd d) R, 2 * B < |pinned n z ω - field tag₀ n z ω|}) ?_).trans
        ((measure_union_le _ _).trans ((add_le_add (herror tag₀ n) (hpinned n)).trans hbudget))
      intro ω hω
      obtain ⟨z, hz, he⟩ := hω
      by_cases ha : A * Real.sqrt ((n : ℝ) + 1) < |field tag₀ n z ω - base n z ω|
      · exact Or.inl ⟨z, hz, ha⟩
      · right
        refine ⟨z, hz, ?_⟩
        have ha' := not_lt.mp ha
        have htri := abs_sub_le (pinned n z ω) (field tag₀ n z ω) (base n z ω)
        change (A + 2 * B) * Real.sqrt ((n : ℝ) + 1) < |pinned n z ω - base n z ω| at he
        nlinarith

end PositiveQMetric

#print axioms PositiveQMetric.e22_pinned_approximation
