import PositiveQMetric.Prelim.E22ForwardGeometry

/-! Deterministic LFPP cost of the two-copy construction. -/

set_option autoImplicit false
noncomputable section
open Set
open HigherDimLFPP HigherDimLQGMetric.DGZ

namespace PositiveQMetric

theorem e22_short_step_cost
    {d : ℕ} (hd : 2 ≤ d) {p q : Rd d} {U : Set (Rd d)} {r δ : ℝ}
    (hr : 0 < r) (hpq : ‖q - p‖ ≤ 2 * r)
    (hclear : (1 + 2 * Real.sqrt (d : ℝ)) * r < δ)
    (hball : Metric.ball p δ ⊆ U) :
    ∃ (z : Rd d) (O₀ O₁ : Rd d ≃ₗᵢ[ℝ] Rd d),
      PcwJoined U p q ∧ ∀ (ξ : ℝ) (φ : Rd d → ℝ), Continuous φ →
        lfppDistOn ξ φ U p q ≤
          r * lfppDistance d ξ (fun w => φ (p + r • O₀ w)) +
          r * lfppDistance d ξ (fun w => φ (z + r • O₁ w)) := by
  obtain ⟨z, O₀, O₁, hpz, hzq, hsub₀, hsub₁⟩ :=
    e22_two_reference_copies hd hr hpq hclear
  let T₀ := fun w => p + r • O₀ w
  let T₁ := fun w => z + r • O₁ w
  have hT₀ : T₀ 0 = p := by simp [T₀]
  have hT₁ : T₁ 0 = z := by simp [T₁]
  have hJ₀ : PcwJoined (T₀ '' cube d) p z := by
    rw [← hT₀, ← hpz]
    exact PcwJoined.of_convex (convex_image_sim O₀ p r (convex_cube d))
      ⟨0, zero_mem_cube d, rfl⟩ ⟨e₁ d, e₁_mem_cube d, rfl⟩
  have hJ₁ : PcwJoined (T₁ '' cube d) z q := by
    rw [← hT₁, ← hzq]
    exact PcwJoined.of_convex (convex_image_sim O₁ z r (convex_cube d))
      ⟨0, zero_mem_cube d, rfl⟩ ⟨e₁ d, e₁_mem_cube d, rfl⟩
  have hU₀ : T₀ '' cube d ⊆ U := hsub₀.trans hball
  have hU₁ : T₁ '' cube d ⊆ U := hsub₁.trans hball
  refine ⟨z, O₀, O₁, (hJ₀.mono hU₀).trans (hJ₁.mono hU₁), ?_⟩
  intro ξ φ hφ
  have hcost₀ := lfppDistOn_sim_image O₀ p hr ξ φ (cube d) 0 (e₁ d)
  have hcost₁ := lfppDistOn_sim_image O₁ z hr ξ φ (cube d) 0 (e₁ d)
  simp only [map_zero, smul_zero, add_zero, hpz, hzq] at hcost₀ hcost₁
  calc
    _ ≤ lfppDistOn ξ φ U p z + lfppDistOn ξ φ U z q :=
      lfppDistOn_triangle hφ (hJ₀.mono hU₀) (hJ₁.mono hU₁)
    _ ≤ lfppDistOn ξ φ (T₀ '' cube d) p z + lfppDistOn ξ φ (T₁ '' cube d) z q :=
      add_le_add (lfppDistOn_mono hU₀ hJ₀) (lfppDistOn_mono hU₁ hJ₁)
    _ = _ := by rw [hcost₀, hcost₁, lfppDistance_eq_lfppDistOn, lfppDistance_eq_lfppDistOn]

end PositiveQMetric

#print axioms PositiveQMetric.e22_short_step_cost
