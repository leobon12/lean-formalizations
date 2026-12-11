import PositiveQMetric.Prelim.E21LocalOscillation

/-! Covering every center in a bounded working region by the existing
cutoff grid. The event uses all centers, rather than a finite selection. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set
open HigherDimLFPP

namespace PositiveQMetric

/-- The maximum enlarged-box oscillation over all centers in a fixed
working box has the local Gaussian tail times the cutoff-grid cardinality. -/
theorem sharp_field_working_oscillation_tail
    {d : ℕ} [NeZero d] {κ : Rd d → ℝ} (hκ : IsLFPPKernel κ)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ},
      IsWhiteNoise P W → ∀ {a b : ℝ}, 0 < a → a ≤ b → b ≤ 1 →
      ∀ {H : Rd d → Ω → ℝ}, IsBandVersion P W κ a 1 H →
      ∀ (x₀ : Rd d) {S t : ℝ}, 0 ≤ S → 0 ≤ t →
      P {ω | ∃ x ∈ Osc.box x₀ S, ∃ z ∈ Osc.box x (R * b),
        ∃ w ∈ Osc.box x (R * b),
        C * (Real.log (b / a) + 1) + t < |H z ω - H w ω|} ≤
        ENNReal.ofReal ((Osc.grid x₀ S a).card *
          (4 * Real.exp (-t ^ 2 / (C * (Real.log (b / a) + 1))))) := by
  obtain ⟨C, hC, hlocal⟩ := sharp_field_enlarged_oscillation_tail hκ
    (R := R + 1) (by linarith)
  refine ⟨C, hC, fun {Ω} _ {P W} hW {a b} ha hab hb1 {H} hH x₀ {S t} hS ht => ?_⟩
  classical
  let G := Osc.grid x₀ S a
  let E : Rd d → Set Ω := fun g =>
    {ω | ∃ z ∈ Osc.box g ((R + 1) * b), ∃ w ∈ Osc.box g ((R + 1) * b),
      C * (Real.log (b / a) + 1) + t < |H z ω - H w ω|}
  have hsub : {ω | ∃ x ∈ Osc.box x₀ S, ∃ z ∈ Osc.box x (R * b),
      ∃ w ∈ Osc.box x (R * b),
      C * (Real.log (b / a) + 1) + t < |H z ω - H w ω|} ⊆ ⋃ g ∈ G, E g := by
    rintro ω ⟨x, hx, z, hz, w, hw, hzw⟩
    let g := Osc.gridOf x₀ S a x
    have hg : g ∈ G := Osc.gridOf_mem_grid x₀ ha hx
    have hcontain : ∀ y ∈ Osc.box x (R * b), y ∈ Osc.box g ((R + 1) * b) := by
      intro y hy i
      have hxi := Osc.gridOf_coord x₀ ha hx i
      have htri : |y i - g i| ≤ |y i - x i| + |x i - g i| := by
        simpa only [sub_add_sub_cancel] using abs_add_le (y i - x i) (x i - g i)
      rw [abs_of_nonneg hxi.1] at htri
      have hyi := hy i
      dsimp [g] at *
      linarith
    exact mem_iUnion.mpr ⟨g, mem_iUnion.mpr ⟨hg,
      ⟨z, hcontain z hz, w, hcontain w hw, hzw⟩⟩⟩
  calc
    _ ≤ P (⋃ g ∈ G, E g) := measure_mono hsub
    _ ≤ ∑ g ∈ G, P (E g) := measure_biUnion_finset_le G E
    _ ≤ ∑ _g ∈ G, ENNReal.ofReal
        (4 * Real.exp (-t ^ 2 / (C * (Real.log (b / a) + 1)))) :=
      Finset.sum_le_sum fun g _ => hlocal hW ha hab hb1 hH g ht
    _ = ENNReal.ofReal (G.card *
        (4 * Real.exp (-t ^ 2 / (C * (Real.log (b / a) + 1))))) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
        Finset.sum_const, nsmul_eq_mul]

end PositiveQMetric

#print axioms PositiveQMetric.sharp_field_working_oscillation_tail
