import PositiveQMetric.S17.Comparison
import PositiveQMetric.S16.Insertion
import PositiveQMetric.S16.HybridIntervals
import PositiveQMetric.S17.PathReversal

/-!
# SV-17.16: insertion with full weighted side-access charges

Proposition 13.19(1), (13.19), and Lemma 13.25, paper text lines 3654–3657,
3888–3894 and 3944–3948. The side access hypothesis is its entire weighted
cost, including the boundary arc. The tree and the two side paths are actual
paths. No one-sided boundary recovery or embedding of a recovered graph is
used. Whole previous insertion blocks use the original-time theorem proved
in SV-16.16.
-/

set_option autoImplicit false
noncomputable section
open Set LQGMetric.MetricGeometry HigherDimLQGMetric
open scoped ENNReal

namespace PositiveQMetric.S17

/-- The literal weighted insertion estimate. Side routes are charged by
weighted cost; their weights need not be at most one. -/
theorem insertion_of_weighted_access_tree_paths {X : Type*}
    (D E : ExtMetric X) {c C : ℝ} (hcomp : MetricComparable D E c C)
    (w : X → ℝ) (U : Set X) (x y p q : X)
    {η lam L a : ℝ} (hη : 0 ≤ η) (hlam : 0 < lam) (hL : 0 ≤ L) (ha : 0 < a)
    (hreserve : (2 * η + lam * L) / c < a / 2)
    (left : Path (E.pt x) (E.pt p)) (right : Path (E.pt y) (E.pt q))
    (tree : Path (E.pt p) (E.pt q))
    (hleftFinite : pathLength left ≠ ∞) (hrightFinite : pathLength right ≠ ∞)
    (htree : pathLength tree ≤ ENNReal.ofReal L)
    (hleftCost : pathWeightedLength (w ∘ E.val) left ≤ ENNReal.ofReal η)
    (hrightCost : pathWeightedLength (w ∘ E.val) right ≤ ENNReal.ofReal η)
    (htreeWeight : ∀ t, w (E.val (tree t)) ≤ lam)
    (hleftU : ∀ t, E.val (left t) ∈ U)
    (hrightU : ∀ t, E.val (right t) ∈ U)
    (htreeU : ∀ t, E.val (tree t) ∈ U) :
    ∃ (Q : ℝ → X), D.IsCurve Q 0 1 ∧ MapsTo Q (Icc 0 1) U ∧
      Q 0 = x ∧ Q 1 = y ∧ D.len Q 0 1 ≠ ∞ ∧
      D.weightedLen w Q 0 1 < ENNReal.ofReal (a / 2) := by
  let ζ := (left.trans tree).trans right.symm
  let Q : ℝ → X := E.val ∘ ζ.extend
  have hQcurveE : E.IsCurve Q 0 1 := ⟨zero_le_one, ζ.continuous_extend.continuousOn⟩
  have hQcurveD : D.IsCurve Q 0 1 := (hcomp.isCurve_iff Q 0 1).mpr hQcurveE
  have hQU : MapsTo Q (Icc 0 1) U := by
    intro t ht
    change E.val (ζ.extend t) ∈ U
    rw [Path.extend_apply ζ ht]
    have hz : ζ ⟨t, ht⟩ ∈ range ζ := mem_range_self _
    dsimp [ζ] at hz
    rw [Path.trans_range, Path.trans_range, Path.symm_range] at hz
    rcases hz with (⟨u, hu⟩ | ⟨u, hu⟩) | ⟨u, hu⟩
    · rw [← hu]; exact hleftU u
    · rw [← hu]; exact htreeU u
    · rw [← hu]; exact hrightU u
  have hQ0 : Q 0 = x := by simp [Q, ζ]
  have hQ1 : Q 1 = y := by simp [Q, ζ]
  have hfiniteE : E.len Q 0 1 ≠ ∞ := by
    change pathLength ζ ≠ ∞
    simp only [ζ, pathLength_trans, pathLength_symm]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨hleftFinite, ne_top_of_le_ne_top ENNReal.ofReal_ne_top htree⟩, hrightFinite⟩
  have hfiniteD : D.len Q 0 1 ≠ ∞ :=
    ne_top_of_lt ((hcomp.finiteLength_iff Q 0 1).mpr (lt_top_iff_ne_top.mpr hfiniteE))
  have htreeCost : pathWeightedLength (w ∘ E.val) tree ≤
      ENNReal.ofReal (lam * L) := by
    calc
      _ ≤ ENNReal.ofReal lam * pathLength tree := by
        apply weightedLength_le_ofReal_mul_curveLength
        intro t ht
        simpa only [Function.comp_apply, Path.extend_apply tree ht] using htreeWeight ⟨t, ht⟩
      _ ≤ ENNReal.ofReal lam * ENNReal.ofReal L := mul_le_mul' le_rfl htree
      _ = _ := (ENNReal.ofReal_mul hlam.le).symm
  have hcostE : E.weightedLen w Q 0 1 ≤ ENNReal.ofReal (2 * η + lam * L) := by
    change pathWeightedLength (w ∘ E.val) ζ ≤ _
    calc
      _ = pathWeightedLength (w ∘ E.val) left +
          pathWeightedLength (w ∘ E.val) tree + pathWeightedLength (w ∘ E.val) right := by
        simp only [ζ, pathWeightedLength_trans, pathWeightedLength_symm]
      _ ≤ ENNReal.ofReal η + ENNReal.ofReal (lam * L) + ENNReal.ofReal η :=
        add_le_add (add_le_add hleftCost htreeCost) hrightCost
      _ = _ := by
        rw [← ENNReal.ofReal_add hη (mul_nonneg hlam.le hL),
          ← ENNReal.ofReal_add (add_nonneg hη (mul_nonneg hlam.le hL)) hη]
        congr 1
        ring
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hcomp.lower_pos).ne'
  have hcostD : D.weightedLen w Q 0 1 ≤ ENNReal.ofReal ((2 * η + lam * L) / c) := by
    rw [ENNReal.ofReal_div_of_pos hcomp.lower_pos]
    apply (ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl ENNReal.ofReal_ne_top)).mpr
    simpa only [mul_comm] using (hcomp.weightedLength_compare w Q 0 1).1.trans hcostE
  exact ⟨Q, hQcurveD, hQU, hQ0, hQ1, hfiniteD,
    hcostD.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hreserve)⟩

/-- The actual insertion also bounds the actual weighted internal distance. -/
theorem weighted_internal_lt_of_insertion {X : Type*} (D : ExtMetric X)
    (w : X → ℝ) (U : Set X) {x y : X} {a : ℝ}
    (h : ∃ Q : ℝ → X, D.IsCurve Q 0 1 ∧ MapsTo Q (Icc 0 1) U ∧
      Q 0 = x ∧ Q 1 = y ∧ D.len Q 0 1 ≠ ∞ ∧
      D.weightedLen w Q 0 1 < ENNReal.ofReal (a / 2)) :
    D.weightedDistOn w U (x, y) < ENNReal.ofReal (a / 2) := by
  obtain ⟨Q, hQ, hQU, hQ0, hQ1, _, hcost⟩ := h
  have hi := D.weightedDistOn_le_weightedLen w U hQ hQU
  simpa only [hQ0, hQ1] using hi.trans_lt hcost

/-- Previously inserted blocks have literal original time labels. A new
pair of retained original endpoints keeps or consumes each block in full. -/
theorem prior_insertion_kept_or_swallowed {I : Type*} (oldStart oldStop : I → ℝ)
    {s t : ℝ} (hs : ∀ i, s ∉ Ioo (oldStart i) (oldStop i))
    (ht : ∀ i, t ∉ Ioo (oldStart i) (oldStop i)) :
    ∀ i, t ≤ oldStart i ∨ oldStop i ≤ s ∨
      (s ≤ oldStart i ∧ oldStop i ≤ t) :=
  fun i => s16_original_interval_kept_or_swallowed (hs i) (ht i)

end PositiveQMetric.S17

#print axioms PositiveQMetric.S17.insertion_of_weighted_access_tree_paths
#print axioms PositiveQMetric.S17.weighted_internal_lt_of_insertion
#print axioms PositiveQMetric.S17.prior_insertion_kept_or_swallowed
