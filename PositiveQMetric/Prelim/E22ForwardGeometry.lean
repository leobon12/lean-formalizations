import HigherDimLQGMetric.DGZ.Lemma36Chain
import HigherDimLFPP.Lower.Polygon

/-! Two equal reference steps cover every sufficiently short route increment. -/

set_option autoImplicit false
noncomputable section
open Set
open HigherDimLFPP
open HigherDimLQGMetric.DGZ

namespace PositiveQMetric

/-- Two copies of the reference point geometry, at the same positive scale,
join any short increment. Their entire domains stay in its clearance ball. -/
theorem e22_two_reference_copies
    {d : ℕ} (hd : 2 ≤ d) {p q : Rd d} {r δ : ℝ}
    (hr : 0 < r) (hpq : ‖q - p‖ ≤ 2 * r)
    (hclear : (1 + 2 * Real.sqrt (d : ℝ)) * r < δ) :
    ∃ (z : Rd d) (O₀ O₁ : Rd d ≃ₗᵢ[ℝ] Rd d),
      p + r • O₀ (e₁ d) = z ∧ z + r • O₁ (e₁ d) = q ∧
      (fun w => p + r • O₀ w) '' cube d ⊆ Metric.ball p δ ∧
      (fun w => z + r • O₁ w) '' cube d ⊆ Metric.ball p δ := by
  let l := ‖q - p‖
  have hl : 0 ≤ l := norm_nonneg _
  let Q := reflTo (l • e₁ d) (q - p)
  have hQ : Q (l • e₁ d) = q - p := by
    apply reflTo_apply
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hl, norm_e₁ (by omega), mul_one]
  let u := zigzag d (l / 2) r
  have hu0 : u 0 = 0 := zigzag_zero _ _ _
  have hu2 : u 2 = l • e₁ d := by
    have h := zigzag_two_mul d (l / 2) r 1
    simpa only [Nat.mul_one, Nat.cast_one, mul_one, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using h
  have hunorm (i : ℕ) : ‖u (i + 1) - u i‖ = r :=
    norm_zigzag_succ_sub hd (by positivity) (by dsimp [l] at *; linarith) i
  let z := p + Q (u 1)
  have hzp : ‖z - p‖ = r := by
    dsimp [z]
    rw [add_sub_cancel_left, Q.norm_map, ← sub_zero (u 1), ← hu0]
    exact hunorm 0
  have hqz : ‖q - z‖ = r := by
    have hq : q = p + Q (u 2) := by rw [hu2, hQ, add_sub_cancel]
    rw [hq]
    change ‖(p + Q (u 2)) - (p + Q (u 1))‖ = r
    rw [add_sub_add_left_eq_sub, ← map_sub, Q.norm_map]
    exact hunorm 1
  let O₀ := reflTo (r • e₁ d) (z - p)
  let O₁ := reflTo (r • e₁ d) (q - z)
  have hO₀ : r • O₀ (e₁ d) = z - p := by
    rw [← map_smul]
    apply reflTo_apply
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_e₁ (by omega), mul_one, hzp]
  have hO₁ : r • O₁ (e₁ d) = q - z := by
    rw [← map_smul]
    apply reflTo_apply
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_e₁ (by omega), mul_one, hqz]
  refine ⟨z, O₀, O₁, by rw [hO₀, add_sub_cancel], by rw [hO₁, add_sub_cancel], ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos hr, O₀.norm_map]
    have hnorm := HigherDimLFPP.Lower.norm_le_of_mem_cube hw
    nlinarith [mul_le_mul_of_nonneg_left hnorm hr.le]
  · rintro _ ⟨w, hw, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm]
    calc
      ‖z + r • O₁ w - p‖ = ‖(z - p) + r • O₁ w‖ := by congr 1; module
      _ ≤ ‖z - p‖ + ‖r • O₁ w‖ := norm_add_le _ _
      _ = r + r * ‖w‖ := by
        rw [hzp, norm_smul, Real.norm_eq_abs, abs_of_pos hr, O₁.norm_map]
      _ ≤ r + r * (2 * Real.sqrt (d : ℝ)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (HigherDimLFPP.Lower.norm_le_of_mem_cube hw) hr.le)
      _ < δ := by nlinarith

end PositiveQMetric

#print axioms PositiveQMetric.e22_two_reference_copies
