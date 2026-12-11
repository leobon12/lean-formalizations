import PositiveQMetric.S13.WeightedGeometry

/-!
# Shell crossings under a continuous Weyl weight

Blueprint SV-13.12, SV-13.13 and SV-13.15, paper Lemma 13.2, text lines
2826–2845. If `E` is the weighted length metric of `M` with a positive
continuous weight `w`, and the ambient-to-metric map of `M` is continuous, then
on every set `U` containing the closed shell the crossing of `E` is bounded
below by `inf_U w` times the crossing of `M`, and above by `sup_U w` times it.
The lower bound is the step "on the microscopic shell the full-field subpath
length is at least `exp(ξ inf_W G_m)` times its fine length"; the upper bound
is the scale-one comparison `X_1 ≤ exp(ξ sup_W G_0) Cross(D_{X_0})`.
Infinite distances keep their extended values throughout.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)

namespace PositiveQMetric.S13

variable {d : ℕ}

/-- The weighted extended metric of `M` is the given metric `E`. -/
theorem toExtMetric_eq_weighted (M E : LSCMetric (Space d))
    (hval : Continuous M.toExtMetric.val)
    (w : Space d → ℝ) (hw : Continuous w) (hpos : ∀ x, 0 < w x)
    (heq : ∀ x y, E (x, y) = M.toExtMetric.weightedDistOn w univ (x, y)) :
    E.toExtMetric = M.toExtMetric.weighted w (hw.comp hval) hpos :=
  ExtMetric.ext (fun p => heq p.1 p.2)

/-- The actual internal metric of the weighted metric on `U`. -/
theorem weighted_internal_eq (M E : LSCMetric (Space d))
    (hval : Continuous M.toExtMetric.val)
    (w : Space d → ℝ) (hw : Continuous w) (hpos : ∀ x, 0 < w x)
    (heq : ∀ x y, E (x, y) = M.toExtMetric.weightedDistOn w univ (x, y))
    (U : Set (Space d)) (x y : U) :
    E.toExtMetric.internal U (x, y) = M.toExtMetric.weightedDistOn w U (x, y) := by
  rw [toExtMetric_eq_weighted M E hval w hw hpos heq]
  exact M.toExtMetric.internal_weighted w (hw.comp hval) hpos U x y

/-- SV-13.13: lower Weyl comparison of shell crossings. -/
theorem weyl_cross_lower (M E : LSCMetric (Space d))
    (hval : Continuous M.toExtMetric.val)
    (w : Space d → ℝ) (hw : Continuous w) (hpos : ∀ x, 0 < w x)
    (heq : ∀ x y, E (x, y) = M.toExtMetric.weightedDistOn w univ (x, y))
    (z : Space d) {a b : ℝ} (hab : a < b) (U : Set (Space d))
    (hU : cbox z b \ obox z a ⊆ U) {m : ℝ} (hm : 0 < m) (hmU : ∀ x ∈ U, m ≤ w x) :
    ENNReal.ofReal m * cross M.toExtMetric z a b ≤ cross E.toExtMetric z a b := by
  have hLE : E.toExtMetric.IsLength := by
    rw [toExtMetric_eq_weighted M E hval w hw hpos heq]
    exact M.toExtMetric.weighted_isLength w (hw.comp hval) hpos
  rw [weighted_cross_eq_internalCross M E hval w hw hpos heq hLE z hab U hU]
  unfold internalCross ExtMetric.internalSetDist
  refine le_iInf fun x => le_iInf fun hx => le_iInf fun y => le_iInf fun hy => ?_
  rw [weighted_internal_eq M E hval w hw hpos heq U x y]
  have hconst : M.toExtMetric.weightedDistOn (fun _ => m) U (x, y) ≤
      M.toExtMetric.weightedDistOn w U (x, y) :=
    M.toExtMetric.weightedDistOn_mono_weight U hmU (x, y)
  rw [M.toExtMetric.weightedDistOn_const U hm x y] at hconst
  refine le_trans ?_ hconst
  gcongr
  refine le_trans ?_ (M.toExtMetric.le_internal U (x, y))
  exact iInf_le_of_le (x : Space d) (iInf_le_of_le hx
    (iInf_le_of_le (y : Space d) (iInf_le _ hy)))

/-- SV-13.15: upper Weyl comparison of shell crossings. The unweighted
metric must be a length metric so that its own crossing can be trimmed. -/
theorem weyl_cross_upper (M E : LSCMetric (Space d))
    (hval : Continuous M.toExtMetric.val) (hLM : M.toExtMetric.IsLength)
    (w : Space d → ℝ) (hw : Continuous w) (hpos : ∀ x, 0 < w x)
    (heq : ∀ x y, E (x, y) = M.toExtMetric.weightedDistOn w univ (x, y))
    (z : Space d) {a b : ℝ} (hab : a < b) (U : Set (Space d))
    (hU : cbox z b \ obox z a ⊆ U) {B : ℝ} (hB : 0 < B) (hBU : ∀ x ∈ U, w x ≤ B) :
    cross E.toExtMetric z a b ≤ ENNReal.ofReal B * cross M.toExtMetric z a b := by
  have hcontM : ∀ {P : ℝ → Space d}, M.toExtMetric.IsCurve P 0 1 →
      M.toExtMetric.len P 0 1 < ⊤ → ContinuousOn P (Icc 0 1) :=
    fun hP _ => hval.comp_continuousOn hP.2
  rw [cross_eq_internalCross M hLM hcontM z hab U hU]
  refine le_trans (cross_le_internalCross E.toExtMetric U z a b) ?_
  unfold internalCross ExtMetric.internalSetDist
  rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr hB).ne' ENNReal.ofReal_ne_top]
  refine le_iInf fun x => ?_
  rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr hB).ne' ENNReal.ofReal_ne_top]
  refine le_iInf fun hx => ?_
  rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr hB).ne' ENNReal.ofReal_ne_top]
  refine le_iInf fun y => ?_
  rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr hB).ne' ENNReal.ofReal_ne_top]
  refine le_iInf fun hy => ?_
  refine iInf_le_of_le x (iInf_le_of_le hx (iInf_le_of_le y (iInf_le_of_le hy ?_)))
  rw [weighted_internal_eq M E hval w hw hpos heq U x y,
    ← M.toExtMetric.weightedDistOn_const U hB x y]
  exact M.toExtMetric.weightedDistOn_mono_weight U hBU (x, y)

end PositiveQMetric.S13

#print axioms PositiveQMetric.S13.weyl_cross_lower
#print axioms PositiveQMetric.S13.weyl_cross_upper
