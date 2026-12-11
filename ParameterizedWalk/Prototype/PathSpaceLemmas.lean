import ParameterizedWalk.Frozen.PathSpaceInstPseudoEMetricSpace

/-!
# API lemmas of the path space (not anchors)

The three lemmas of the former prototype `Prototype/PathSpace.lean` that are not definitions. They keep their
names for the proof packets; no frozen declaration depends on them (the triangle inequality is proved inline in
the anchor `PathSpace.instPseudoEMetricSpace`).
-/

open scoped ENNReal NNReal

namespace ParameterizedWalk

namespace PathSpace

variable {d : ℕ}

lemma min_add_le (a y z : ℝ≥0∞) : min a (y + z) ≤ min a y + min a z := by
  rcases le_total a y with hay | hya
  · exact (min_le_left _ _).trans ((min_eq_left hay).symm ▸ le_self_add)
  rcases le_total a z with haz | hza
  · exact (min_le_left _ _).trans ((min_eq_left haz).symm ▸ le_add_self)
  · rw [min_eq_right hya, min_eq_right hza]
    exact min_le_right _ _

lemma windowDist_triangle (k : ℕ) (f g h : PathSpace d) :
    windowDist k f h ≤ windowDist k f g + windowDist k g h := by
  unfold windowDist
  refine (min_le_min le_rfl ?_).trans (min_add_le _ _ _)
  refine iSup₂_le fun t ht => ?_
  calc edist (f.path t) (h.path t) ≤ edist (f.path t) (g.path t) + edist (g.path t) (h.path t) :=
        edist_triangle _ _ _
    _ ≤ _ := add_le_add (le_iSup₂_of_le t ht le_rfl) (le_iSup₂_of_le t ht le_rfl)

lemma edist_def (f g : PathSpace d) :
    edist f g = ∑' k : ℕ, 2⁻¹ ^ (k + 1) * windowDist (k + 1) f g := rfl

end PathSpace

end ParameterizedWalk
