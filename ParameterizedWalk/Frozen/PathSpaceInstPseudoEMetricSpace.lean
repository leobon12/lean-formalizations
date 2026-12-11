import ParameterizedWalk.Frozen.PathSpaceWindowDist

/-!
# Frozen definition: `PathSpace.instPseudoEMetricSpace`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, blueprint W1 Setup 1.4(h): `ρ(f,g) = ∑_{k≥1} 2^{-k} (1 ∧ sup_{[0,k]} ‖f - g‖)` (W1#06). The triangle
inequality is proved inline, so that this anchor has no non-anchor import.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped ENNReal NNReal Topology

open BouRabeeGwynne

namespace ParameterizedWalk

/-- The blueprint's metric `ρ(f,g) = ∑_{k ≥ 1} 2^{-k} min(1, sup_{[0,k]} ‖f - g‖)` (index shifted to `k+1`). -/
noncomputable instance PathSpace.instPseudoEMetricSpace {d : ℕ} : PseudoEMetricSpace (PathSpace d) where
  edist f g := ∑' k : ℕ, 2⁻¹ ^ (k + 1) * PathSpace.windowDist (k + 1) f g
  edist_self f := by simp [PathSpace.windowDist]
  edist_comm f g := by simp only [PathSpace.windowDist, edist_comm]
  edist_triangle f g h := by
    have hmin : ∀ a y z : ℝ≥0∞, min a (y + z) ≤ min a y + min a z := by
      intro a y z
      rcases le_total a y with hay | hya
      · exact (min_le_left _ _).trans ((min_eq_left hay).symm ▸ le_self_add)
      rcases le_total a z with haz | hza
      · exact (min_le_left _ _).trans ((min_eq_left haz).symm ▸ le_add_self)
      · rw [min_eq_right hya, min_eq_right hza]
        exact min_le_right _ _
    have hwin : ∀ k : ℕ, PathSpace.windowDist k f h ≤
        PathSpace.windowDist k f g + PathSpace.windowDist k g h := by
      intro k
      unfold PathSpace.windowDist
      refine (min_le_min le_rfl ?_).trans (hmin _ _ _)
      refine iSup₂_le fun t ht => ?_
      calc edist (f.path t) (h.path t) ≤ edist (f.path t) (g.path t) + edist (g.path t) (h.path t) :=
            edist_triangle _ _ _
        _ ≤ _ := add_le_add (le_iSup₂_of_le t ht le_rfl) (le_iSup₂_of_le t ht le_rfl)
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun k => ?_
    rw [← mul_add]
    gcongr
    exact hwin _

end ParameterizedWalk
