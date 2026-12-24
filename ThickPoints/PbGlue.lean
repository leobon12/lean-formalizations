import ThickPoints.SkelRT4

/-! Gluing two short tails to a middle part (step P2c). -/

set_option autoImplicit false
noncomputable section
open Filter Topology Set
open PositiveQMetric
open scoped unitInterval NNReal

namespace ThickPoints.Pb

/-- Uniform continuity of a curve, with a small step. -/
theorem exists_step {X : Type*} [PseudoMetricSpace X] (P : C(I, X)) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ u v : I, |(u : ℝ) - v| ≤ τ → dist (P u) (P v) < ε := by
  obtain ⟨τ, hτ, h⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous P.continuous) ε hε
  exact ⟨τ / 2, by positivity, fun u v huv => h (by rw [Subtype.dist_eq, Real.dist_eq]; linarith)⟩

/-- **Step P2c**: two short tails and a middle part near `P` give a curve near `P` with the endpoints of `P`. -/
theorem main_P2c : RT4.StP2c := by
  intro d P M A B η η' hη' hA0 hB0 hA1 hB1 hM hA hB
  obtain ⟨τ₀, hτ₀, hP₀⟩ := exists_step P hη'
  obtain ⟨τ, hτ, hτ4, hττ⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 / 4 ∧ τ ≤ τ₀ := ⟨min (1 / 4) τ₀, by positivity, min_le_left _ _, min_le_right _ _⟩
  have hP : ∀ u v : I, |(u : ℝ) - v| ≤ τ → ‖P u - P v‖ < η' := fun u v h => by
    rw [← dist_eq_norm]; exact hP₀ u v (h.trans hττ)
  let c : ℝ → I := projIcc 0 1 zero_le_one
  have hc : Continuous c := continuous_projIcc
  have hcv : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → (c s : ℝ) = s := fun s h0 h1 => by
    simp [c, projIcc_of_mem zero_le_one (⟨h0, h1⟩ : s ∈ Icc (0 : ℝ) 1)]
  have hc0 : c 0 = 0 := Subtype.ext (hcv 0 le_rfl zero_le_one)
  have hc1 : c 1 = 1 := Subtype.ext (hcv 1 zero_le_one le_rfl)
  have h2 : (0 : ℝ) < 1 - 2 * τ := by linarith
  have h2n : 1 - 2 * τ ≠ 0 := h2.ne'
  let g : ℝ → Space d := fun u => if u ≤ τ then A (c (u / τ)) else if u ≤ 1 - τ then M (c ((u - τ) / (1 - 2 * τ))) else B (c ((1 - u) / τ))
  have hg : Continuous g := by
    refine Continuous.if_le (by fun_prop) (Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ?_) (by fun_prop) (by fun_prop) ?_
    · intro u hu
      rw [hu, show (1 - τ - τ) / (1 - 2 * τ) = 1 by rw [div_eq_one_iff_eq h2.ne']; ring, show (1 - (1 - τ)) / τ = 1 by rw [div_eq_one_iff_eq hτ.ne']; ring, hc1, hB1]
    · intro u hu
      rw [hu, ite_eq_left (by linarith), div_self hτ.ne', sub_self, zero_div, hc1, hc0, hA1]
  have key : ∀ u : I, ‖g u - P u‖ < η + η' ∧ (u ∈ Ioo (0 : I) 1 → g u ∈ range M ∨ (∃ s, s ≠ 0 ∧ g u = A s) ∨ ∃ s, s ≠ 0 ∧ g u = B s) := by
    intro u
    have hu0 := u.2.1
    have hu1 := u.2.2
    have tri : ∀ a b : Space d, ‖a - b‖ ≤ η → ‖b - P u‖ < η' → ‖a - P u‖ < η + η' := fun a b h1 h2 =>
      (norm_sub_le_norm_sub_add_norm_sub a b (P u)).trans_lt (by linarith)
    by_cases h : (u : ℝ) ≤ τ
    · have e : g u = A (c (u / τ)) := ite_eq_left h
      refine ⟨e ▸ tri _ (P 0) (hA _) (hP 0 u ?_), fun hu => Or.inr (Or.inl ⟨_, fun h0 => ?_, e⟩)⟩
      · simpa [abs_of_nonneg hu0] using h
      · have h3 := hcv (u / τ) (by positivity) ((div_le_one hτ).2 h)
        rw [h0] at h3
        have : (0 : ℝ) < u / τ := div_pos hu.1 hτ
        rw [← h3] at this; simp at this
    · push Not at h
      by_cases h' : (u : ℝ) ≤ 1 - τ
      · have e : g u = M (c ((u - τ) / (1 - 2 * τ))) := by simp only [g]; rw [ite_eq_right h.not_ge, ite_eq_left h']
        refine ⟨e ▸ tri _ (P (c ((u - τ) / (1 - 2 * τ)))) (hM _) (hP _ u ?_), fun _ => Or.inl ⟨_, e.symm⟩⟩
        rw [hcv _ (div_nonneg (by linarith) h2.le) ((div_le_one h2).2 (by linarith)),
          show ((u : ℝ) - τ) / (1 - 2 * τ) - u = τ * (2 * u - 1) / (1 - 2 * τ) by rw [div_sub' h2n]; congr 1; ring, abs_le, le_div_iff₀ h2, div_le_iff₀ h2]
        constructor <;> nlinarith
      · push Not at h'
        have e : g u = B (c ((1 - u) / τ)) := by simp only [g]; rw [ite_eq_right h.not_ge, ite_eq_right h'.not_ge]
        refine ⟨e ▸ tri _ (P 1) (hB _) (hP 1 u ?_), fun hu => Or.inr (Or.inr ⟨_, fun h0 => ?_, e⟩)⟩
        · rw [Icc.coe_one, abs_of_nonneg (by linarith)]; linarith
        · have h3 := hcv ((1 - u) / τ) (div_nonneg (by linarith) hτ.le) ((div_le_one hτ).2 (by linarith))
          rw [h0] at h3
          have h4 : (u : ℝ) < 1 := hu.2
          have : (0 : ℝ) < (1 - u) / τ := div_pos (by linarith) hτ
          rw [← h3] at this; simp at this
  refine ⟨⟨fun u : I => g u, hg.comp continuous_subtype_val⟩, ?_, ?_, fun t => (key t).1, fun t ht => (key t).2 ht⟩
  · show g ((0 : I) : ℝ) = P 0
    simp only [g, Icc.coe_zero]
    rw [ite_eq_left hτ.le, zero_div, hc0, hA0]
  · show g ((1 : I) : ℝ) = P 1
    simp only [g, Icc.coe_one]
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith), sub_self, zero_div, hc0, hB0]

end ThickPoints.Pb
