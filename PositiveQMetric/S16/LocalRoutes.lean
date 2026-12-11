import PositiveQMetric.S16.Compare
import HigherDimLQGMetric.Coord.RecoveryHelpers

/-!
# Actual local access–tree–access routes

SV-16.14–16, Proposition 13.19, paper p. 69, text lines 3662–3685.
The paths here are literal metric-continuous paths. Concatenation yields
both the original-length restoration charge and the discounted shortcut
charge. The construction of their anchors and access paths is separate.
-/

set_option autoImplicit false
noncomputable section

namespace PositiveQMetric

open Set LQGMetric.MetricGeometry HigherDimLQGMetric
open scoped ENNReal

private theorem s16_path_weight_upper {X : Type*} (E : ExtMetric X)
    (w : X → ℝ) {x y : X} (Q : Path (E.pt x) (E.pt y)) (M : ℝ)
    (hw : ∀ t, w (E.val (Q t)) ≤ M) :
    pathWeightedLength (w ∘ E.val) Q ≤ ENNReal.ofReal M * pathLength Q := by
  apply weightedLength_le_ofReal_mul_curveLength
  intro t ht
  simpa only [Function.comp_apply, Path.extend_apply Q ht] using hw ⟨t, ht⟩

/-- Two actual accesses and an actual route between their anchors give a
local paid replacement of original cost strictly below `2δ + L`.
This is the geometric connector used in SV-16.15 and SV-16.16. -/
theorem s16_actual_route_of_two_accesses {X : Type*} (E : ExtMetric X)
    (U : Set X) {x y p q : X} {δ L : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L)
    (A : Path (E.pt x) (E.pt p)) (B : Path (E.pt y) (E.pt q))
    (R : Path (E.pt p) (E.pt q))
    (hA : pathLength A < ENNReal.ofReal δ)
    (hB : pathLength B < ENNReal.ofReal δ)
    (hR : pathLength R ≤ ENNReal.ofReal L)
    (hAU : ∀ t, E.val (A t) ∈ U) (hBU : ∀ t, E.val (B t) ∈ U)
    (hRU : ∀ t, E.val (R t) ∈ U) :
    ∃ Q : Path (E.pt x) (E.pt y),
      (∀ t, E.val (Q t) ∈ U) ∧ pathLength Q < ENNReal.ofReal (2 * δ + L) := by
  let Q := (A.trans R).trans B.symm
  have hsum : pathLength A + pathLength B <
      ENNReal.ofReal δ + ENNReal.ofReal δ := ENNReal.add_lt_add hA hB
  have hcost : pathLength Q < ENNReal.ofReal (2 * δ + L) := by
    calc
      pathLength Q = (pathLength A + pathLength B) + pathLength R := by
        simp only [Q, pathLength_trans, pathLength_symm]
        ac_rfl
      _ < (ENNReal.ofReal δ + ENNReal.ofReal δ) + ENNReal.ofReal L :=
        ENNReal.add_lt_add_of_lt_of_le
          (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hR) hsum hR
      _ = ENNReal.ofReal (2 * δ + L) := by
        rw [← ENNReal.ofReal_add hδ.le hδ.le,
          ← ENNReal.ofReal_add (add_nonneg hδ.le hδ.le) hL]
        congr 1
        ring
  refine ⟨Q, ?_, hcost⟩
  intro t
  have ht : Q t ∈ range Q := mem_range_self t
  dsimp [Q] at ht
  rw [Path.trans_range, Path.trans_range, Path.symm_range] at ht
  rcases ht with (⟨u, hu⟩ | ⟨u, hu⟩) | ⟨u, hu⟩
  · rw [← hu]; exact hAU u
  · rw [← hu]; exact hRU u
  · rw [← hu]; exact hBU u

/-- The same actual concatenation has the sharp discounted charge used
in SV-16.14: accesses see the global upper bound, the tree sees `lam`. -/
theorem s16_actual_weighted_cut_route {X : Type*} (E : ExtMetric X)
    (w : X → ℝ) (U : Set X) {x y p q : X} {δ L B lam : ℝ}
    (hδ : 0 < δ) (hL : 0 ≤ L) (hB : 0 < B) (hlam : 0 ≤ lam)
    (A : Path (E.pt x) (E.pt p)) (Z : Path (E.pt y) (E.pt q))
    (R : Path (E.pt p) (E.pt q))
    (hA : pathLength A < ENNReal.ofReal δ)
    (hZ : pathLength Z < ENNReal.ofReal δ)
    (hR : pathLength R ≤ ENNReal.ofReal L)
    (hwA : ∀ t, w (E.val (A t)) ≤ B) (hwZ : ∀ t, w (E.val (Z t)) ≤ B)
    (hwR : ∀ t, w (E.val (R t)) = lam)
    (hAU : ∀ t, E.val (A t) ∈ U) (hZU : ∀ t, E.val (Z t) ∈ U)
    (hRU : ∀ t, E.val (R t) ∈ U) :
    ∃ Q : Path (E.pt x) (E.pt y), (∀ t, E.val (Q t) ∈ U) ∧
      pathLength Q ≠ ∞ ∧ pathWeightedLength (w ∘ E.val) Q <
        ENNReal.ofReal (2 * B * δ + lam * L) := by
  let Q := (A.trans R).trans Z.symm
  have hweightA : pathWeightedLength (w ∘ E.val) A < ENNReal.ofReal (B * δ) := by
    calc
      _ ≤ ENNReal.ofReal B * pathLength A := s16_path_weight_upper E w A B hwA
      _ < ENNReal.ofReal B * ENNReal.ofReal δ := by
        simpa only [mul_comm] using ENNReal.mul_lt_mul_left
          (ENNReal.ofReal_pos.mpr hB).ne' ENNReal.ofReal_ne_top hA
      _ = _ := (ENNReal.ofReal_mul hB.le).symm
  have hweightZ : pathWeightedLength (w ∘ E.val) Z.symm < ENNReal.ofReal (B * δ) := by
    calc
      _ ≤ ENNReal.ofReal B * pathLength Z.symm :=
        s16_path_weight_upper E w Z.symm B (fun t => hwZ (unitInterval.symm t))
      _ < ENNReal.ofReal B * ENNReal.ofReal δ := by
        rw [pathLength_symm]
        simpa only [mul_comm] using ENNReal.mul_lt_mul_left
          (ENNReal.ofReal_pos.mpr hB).ne' ENNReal.ofReal_ne_top hZ
      _ = _ := (ENNReal.ofReal_mul hB.le).symm
  have hweightR : pathWeightedLength (w ∘ E.val) R ≤ ENNReal.ofReal (lam * L) := by
    calc
      _ ≤ ENNReal.ofReal lam * pathLength R :=
        s16_path_weight_upper E w R lam (fun t => (hwR t).le)
      _ ≤ ENNReal.ofReal lam * ENNReal.ofReal L := mul_le_mul' le_rfl hR
      _ = _ := (ENNReal.ofReal_mul hlam).symm
  have hcost : pathWeightedLength (w ∘ E.val) Q <
      ENNReal.ofReal (2 * B * δ + lam * L) := by
    calc
      _ = (pathWeightedLength (w ∘ E.val) A +
          pathWeightedLength (w ∘ E.val) Z.symm) +
          pathWeightedLength (w ∘ E.val) R := by
        simp only [Q, pathWeightedLength_trans]
        ac_rfl
      _ < (ENNReal.ofReal (B * δ) + ENNReal.ofReal (B * δ)) +
          ENNReal.ofReal (lam * L) :=
        ENNReal.add_lt_add_of_lt_of_le
          (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hweightR)
          (ENNReal.add_lt_add hweightA hweightZ) hweightR
      _ = _ := by
        rw [← ENNReal.ofReal_add (mul_nonneg hB.le hδ.le) (mul_nonneg hB.le hδ.le),
          ← ENNReal.ofReal_add (by positivity) (mul_nonneg hlam hL)]
        congr 1
        ring
  have hfinite : pathLength Q ≠ ∞ := by
    simp only [Q, pathLength_trans, pathLength_symm, ENNReal.add_ne_top]
    exact ⟨⟨ne_top_of_lt hA, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hR⟩,
      ne_top_of_lt hZ⟩
  refine ⟨Q, ?_, hfinite, hcost⟩
  intro t
  have ht : Q t ∈ range Q := mem_range_self t
  dsimp [Q] at ht
  rw [Path.trans_range, Path.trans_range, Path.symm_range] at ht
  rcases ht with (⟨u, hu⟩ | ⟨u, hu⟩) | ⟨u, hu⟩
  · rw [← hu]; exact hAU u
  · rw [← hu]; exact hRU u
  · rw [← hu]; exact hZU u

end PositiveQMetric
