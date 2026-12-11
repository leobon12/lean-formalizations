import PositiveQMetric.S09.R7TargetSelect
import PositiveQMetric.S09.BridgedOrthIncrement

/-!
# Round 7: the mark surgery at a target cell (deterministic)

For a cell whose centre `v` was moved onto the nearby faces of the closed target box
(`cface_reduction_near`), a closed-orthant net at `v` (`s08_cell_nets_orth_unif_win`) gives the mark's
clause in `conv_active_increment_s08_face_unif_win`:

* `mark_surgery_target`: `SurgeryOut` of the mark with new material in `A = v + r·(band ∩ orthant)`,
  `A ⊆ T.target i`, `A` disjoint from the active region `U ⊆ obox v (r(r₀ − η))`, and the refined window;
* `window_inter_interval_empty`: at a face perpendicular to the mark's coordinate `j` the window
  `(v_j − r r₁, v_j + r r₁)` misses `[left, right]` (the interval stays `3/4` of the half side away from
  those faces), so the refined window holds vacuously.
-/

noncomputable section

open Set MeasureTheory
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- The band `v + r·s08Band α β` misses `obox v (r α)`. -/
theorem band_image_disjoint_obox {v : Space d} {r α β : ℝ} (hr : 0 < r) {O : Set (Space d)} :
    Disjoint (blockHomothety v r '' ((fun x => v + x) '' (s08Band α β ∩ O))) (obox v (r * α)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨u, ⟨⟨-, ⟨i, hi⟩⟩, -⟩, rfl⟩, rfl⟩ hin
  have hx : blockHomothety v r (v + u) i - v i = r * u i := by
    rw [blockHomothety_apply]
    simp only [PiLp.add_apply, add_sub_cancel_left]
    ring
  have h1 := hin i
  rw [hx, abs_mul, abs_of_pos hr] at h1
  have := mul_lt_mul_of_pos_left hi hr
  linarith

/-- **The mark surgery at a target cell** from a closed-orthant net at the moved centre. -/
theorem mark_surgery_target {T : NetworkGeometry d} (G : MarkedPolygonalNetwork T) (i : Fin 2)
    {v : Space d} {r : ℝ} (hr : 0 < r) {r₀ r₁ η : ℝ} (hr01 : r₀ < r₁)
    {clipped : Finset (Fin d)} {sg : Fin d → ℤ} {w : Space d → ℝ≥0∞}
    {core : PolygonalTrace (Space d)} {coef Kmass : ℝ≥0∞}
    (hnet : NetAttachesIn (blockHomothety v r '' ((fun x => v + x) '' s08Orthant clipped sg)) w v
      (r * r₀) (r * r₁)
      (blockHomothety v r '' ((fun x => v + x) '' (s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg)))
      core coef Kmass)
    (hTO : T.target i ⊆ blockHomothety v r '' ((fun x => v + x) '' s08Orthant clipped sg))
    (hAT : blockHomothety v r '' ((fun x => v + x) '' (s08Band (r₀ - η) (r₁ + η) ∩
      s08Orthant clipped sg)) ⊆ T.target i)
    {U : Set (Space d)} (hU : U ⊆ obox v (r * (r₀ - η)))
    (hwin : Ioo (v (T.coordinate i) - r * r₁) (v (T.coordinate i) + r * r₁) ∩
      Icc (T.left i) (T.right i) ⊆ T.coord i '' core.trace) :
    SurgeryOut (G.mark i) v (r * r₀) (r * r₁)
        (blockHomothety v r '' ((fun x => v + x) '' (s08Band (r₀ - η) (r₁ + η) ∩
          s08Orthant clipped sg))) core.trace w
        (coef * ∫⁻ x in (G.mark i).trace ∩ (cbox v (r * r₁) \ obox v (r * r₀)), w x
          ∂(Measure.hausdorffMeasure 1) + Kmass) ∧
      blockHomothety v r '' ((fun x => v + x) '' (s08Band (r₀ - η) (r₁ + η) ∩
          s08Orthant clipped sg)) ⊆ T.target i ∧
      Disjoint (blockHomothety v r '' ((fun x => v + x) '' (s08Band (r₀ - η) (r₁ + η) ∩
          s08Orthant clipped sg))) U ∧
      Ioo (v (T.coordinate i) - r * r₁) (v (T.coordinate i) + r * r₁) ∩
          Icc (T.left i) (T.right i) ⊆ T.coord i '' core.trace ∧
      coef * ∫⁻ x in (G.mark i).trace ∩ (cbox v (r * r₁) \ obox v (r * r₀)), w x
          ∂(Measure.hausdorffMeasure 1) + Kmass ≤
        coef * ∫⁻ x in G.graph.trace ∩ (cbox v (r * r₁) \ obox v (r * r₀)), w x
          ∂(Measure.hausdorffMeasure 1) + Kmass := by
  obtain ⟨hS, hle⟩ := mark_surgery_of_netIn G i v (mul_lt_mul_of_pos_left hr01 hr) w hnet
    (fun _ hy => hTO hy.1)
  exact ⟨hS, hAT, (band_image_disjoint_obox hr).mono_right hU, hwin, hle⟩

/-- **At a face perpendicular to the mark's coordinate, the window misses `[left, right]`.** If the
centre's `j`-coordinate is a face coordinate `c_j ± h` of the target and `r r₁ ≤ 3h/4`, then
`(v_j − r r₁, v_j + r r₁) ∩ [left, right] = ∅`. -/
theorem window_inter_interval_empty (T : NetworkGeometry d) (i : Fin 2) {vj ρw : ℝ}
    (hface : vj = T.center i (T.coordinate i) - T.halfSide i ∨
      vj = T.center i (T.coordinate i) + T.halfSide i)
    (hρw : ρw ≤ 3 / 4 * T.halfSide i) :
    Ioo (vj - ρw) (vj + ρw) ∩ Icc (T.left i) (T.right i) = ∅ := by
  ext t
  simp only [mem_inter_iff, mem_Ioo, mem_Icc, mem_empty_iff_false, iff_false, not_and]
  intro ht1 htl htr
  obtain ⟨ht1, ht2⟩ := ht1
  have hl := abs_le.mp (T.left_buffer i)
  have hrb := abs_le.mp (T.right_buffer i)
  have hh := T.halfSide_pos i
  rcases hface with h | h <;> rw [h] at ht1 ht2 <;> linarith [hl.1, hl.2, hrb.1, hrb.2]

end PositiveQMetric

#print axioms PositiveQMetric.band_image_disjoint_obox
#print axioms PositiveQMetric.mark_surgery_target
#print axioms PositiveQMetric.window_inter_interval_empty
