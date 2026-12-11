import PositiveQMetric.Prelim.E22BufferedFamily
import PositiveQMetric.Prelim.E22PolygonCover

/-! The same finite reference cover works for every member of a buffered family. -/

set_option autoImplicit false
noncomputable section
open Set
open HigherDimLFPP
open scoped BigOperators

namespace PositiveQMetric

theorem e22_buffered_family_cover {d : ℕ} (hd : 2 ≤ d)
    {ι : Type*} (G : E22BufferedFamily d ι) :
    ∃ (r : ℝ) (L : ℕ), 0 < r ∧ r ≤ 1 ∧ 0 < L ∧
      ∀ i : ι, ∃ (c : Fin G.segments × (Fin L × Fin 2) → Rd d)
        (O : Fin G.segments × (Fin L × Fin 2) → Rd d ≃ₗᵢ[ℝ] Rd d),
        PcwJoined (G.domain i) (G.x i) (G.y i) ∧
        ∀ (ξ : ℝ) (φ : Rd d → ℝ), Continuous φ →
          lfppDistOn ξ φ (G.domain i) (G.x i) (G.y i) ≤
            r * ∑ j : Fin G.segments × (Fin L × Fin 2),
              lfppDistance d ξ (fun w => φ (c j + r • O j w)) := by
  have hNpos := G.segments_pos
  have hA : 0 < 1 + 2 * Real.sqrt (d : ℝ) := by positivity
  let r := min (1 / 2 : ℝ) (G.clearance / (2 * (1 + 2 * Real.sqrt (d : ℝ))))
  have hr : 0 < r := lt_min (by norm_num) (div_pos G.clearance_pos (by positivity))
  have hr1 : r ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hclear : (1 + 2 * Real.sqrt (d : ℝ)) * r < G.clearance := by
    have hmul : r * (2 * (1 + 2 * Real.sqrt (d : ℝ))) ≤ G.clearance :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith [G.clearance_pos]
  obtain ⟨L, hL⟩ := exists_nat_gt (G.R / r)
  have hLpos : 0 < L := by
    have hpos : (0 : ℝ) < G.R / r := div_pos G.R_pos hr
    exact_mod_cast hpos.trans hL
  have hRL : G.R < r * L := by
    have h := (div_lt_iff₀ hr).mp hL
    nlinarith
  have hvert (i : ι) (j : ℕ) (hj : j ≤ G.segments) : G.vertex i j ∈ G.domain i := by
    rcases lt_or_eq_of_le hj with hj | rfl
    · have h := G.buffer i j hj 0 ⟨le_rfl, zero_le_one⟩
      apply h
      simpa only [AffineMap.lineMap_apply_zero, Metric.mem_ball, dist_self] using G.clearance_pos
    · have hlast : G.segments - 1 < G.segments := by omega
      have h := G.buffer i (G.segments - 1) hlast 1 ⟨zero_le_one, le_rfl⟩
      have hidx : G.segments - 1 + 1 = G.segments := by omega
      have hm : G.vertex i G.segments ∈
          Metric.ball (AffineMap.lineMap (G.vertex i (G.segments - 1))
            (G.vertex i (G.segments - 1 + 1)) (1 : ℝ)) G.clearance := by
        simpa only [hidx, AffineMap.lineMap_apply_one, Metric.mem_ball, dist_self] using G.clearance_pos
      exact h hm
  refine ⟨r, L, hr, hr1, hLpos, ?_⟩
  intro i
  have hstep (j : ℕ) (hj : j < G.segments) :
      ‖G.vertex i (j + 1) - G.vertex i j‖ ≤ 2 * r * L := by
    have hnorm₁ := G.bounded i _ (hvert i (j + 1) (by omega))
    have hnorm₀ := G.bounded i _ (hvert i j hj.le)
    have hnorm := norm_sub_le (G.vertex i (j + 1)) (G.vertex i j)
    nlinarith
  obtain ⟨c, O, hj, hc⟩ := e22_polygonal_cover hd G.segments_pos hLpos (G.vertex i)
    hr hclear hstep (G.buffer i)
  refine ⟨c, O, ?_, ?_⟩
  · simpa only [G.start, G.finish] using hj
  · intro ξ φ hφ
    simpa only [G.start, G.finish] using hc ξ φ hφ

end PositiveQMetric

#print axioms PositiveQMetric.e22_buffered_family_cover
