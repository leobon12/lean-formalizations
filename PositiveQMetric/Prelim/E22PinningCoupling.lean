import PositiveQMetric.Prelim.E22PinningInput

/-! Derive the pinned-field coupling from nonnegative probability smoothing. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open HigherDimLFPP
open scoped ENNReal

namespace PositiveQMetric

theorem e22_pinning_coupling
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {stationary pinned : ℕ → Rd d → Ω → ℝ}
    {ν : ℕ → Measure (Rd d)} {g : Rd d → Ω → ℝ} {pin : Ω → ℝ} {R T : ℝ}
    (hinput : E22PinningInput P stationary pinned ν g pin R T)
    {δ : ℝ≥0∞} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ,
      P {ω | ∃ z ∈ Osc.box (0 : Rd d) R, 2 * A < |pinned n z ω - stationary n z ω|} ≤ δ + δ := by
  obtain ⟨hν, hsupport, hformula, htail⟩ := hinput
  obtain ⟨A, hA, hgtail, hptail⟩ := htail δ hδ0 hδ1
  refine ⟨A, hA, ?_⟩
  intro n
  letI : IsProbabilityMeasure (ν n) := hν n
  refine (measure_mono (t := {ω | ∃ z ∈ Osc.box (0 : Rd d) (R + T), A < |g z ω|} ∪
    {ω | A < |pin ω|}) ?_).trans ((measure_union_le _ _).trans (add_le_add hgtail hptail))
  intro ω hω
  obtain ⟨z, hz, herr⟩ := hω
  by_cases hg : ∃ w ∈ Osc.box (0 : Rd d) (R + T), A < |g w ω|
  · exact Or.inl hg
  · right
    by_contra hp
    have hg' : ∀ w ∈ Osc.box (0 : Rd d) (R + T), |g w ω| ≤ A :=
      fun w hw => not_lt.mp fun h => hg ⟨w, hw, h⟩
    have hp' : |pin ω| ≤ A := not_lt.mp hp
    have hab : ∀ᵐ y ∂ν n, ‖g (z - y) ω‖ ≤ A := by
      filter_upwards [hsupport n] with y hy
      rw [Real.norm_eq_abs]
      apply hg'
      intro j
      have hzj := hz j
      have hyj := hy j
      simp only [PiLp.zero_apply, sub_zero] at hzj hyj ⊢
      change |z j - y j| ≤ R + T
      exact (abs_sub _ _).trans (add_le_add hzj hyj)
    have hi : |∫ y, g (z - y) ω ∂ν n| ≤ A := by
      simpa using norm_integral_le_of_norm_le_const hab
    rw [hformula] at herr
    have hdiff : stationary n z ω + (∫ y, g (z - y) ω ∂ν n) - pin ω - stationary n z ω =
        (∫ y, g (z - y) ω ∂ν n) - pin ω := by ring
    rw [hdiff] at herr
    exact (not_le.mpr herr) ((abs_sub _ _).trans (by linarith))

end PositiveQMetric

#print axioms PositiveQMetric.e22_pinning_coupling
