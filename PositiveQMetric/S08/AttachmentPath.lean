import PositiveQMetric.Metric.Internal

/-!
# From the averaged set distance to an actual attaching path

SV-08.6, proof (blueprint: "In an infimum-only implementation use an additional factor two,
absorbed in `C`. The right side is positive for a nonconstant crossing."), Proposition 8.2, paper
text lines 1702–1710. Lemma 8.1 bounds the actual internal set-to-set distance; an internal
distance is an infimum of curve lengths, so a positive finite bound `B` yields a genuine curve inside
`V`, from a point of the arm to a point of the core, of `D`-length at most `2B`. No unattained
infimum is declared attained.
-/

noncomputable section
open Set
open scoped ENNReal

namespace PositiveQMetric

variable {α : Type*}

/-- A strict upper bound on the internal set distance is realized by a curve. -/
theorem exists_curve_of_internalSetDist_lt (D : ExtMetric α) (V : Set α) {P K : Set V}
    {X : ℝ≥0∞} (h : D.internalSetDist V P K < X) :
    ∃ x ∈ P, ∃ y ∈ K, ∃ (Q : ℝ → α) (a b : ℝ), D.IsCurve Q a b ∧ MapsTo Q (Icc a b) V ∧
      Q a = (x : α) ∧ Q b = (y : α) ∧ D.len Q a b < X := by
  unfold ExtMetric.internalSetDist at h
  obtain ⟨x, h⟩ := iInf_lt_iff.mp h
  obtain ⟨hx, h⟩ := iInf_lt_iff.mp h
  obtain ⟨y, h⟩ := iInf_lt_iff.mp h
  obtain ⟨hy, h⟩ := iInf_lt_iff.mp h
  rw [D.internal_eq_iInf_len V (x, y)] at h
  obtain ⟨Q, h⟩ := iInf_lt_iff.mp h
  obtain ⟨a, h⟩ := iInf_lt_iff.mp h
  obtain ⟨b, h⟩ := iInf_lt_iff.mp h
  obtain ⟨hQ, h⟩ := iInf_lt_iff.mp h
  obtain ⟨hV, h⟩ := iInf_lt_iff.mp h
  obtain ⟨ha, h⟩ := iInf_lt_iff.mp h
  obtain ⟨hb, h⟩ := iInf_lt_iff.mp h
  exact ⟨x, hx, y, hy, Q, a, b, hQ, hV, ha, hb, h⟩

/-- **SV-08.6, attaching path.** If the internal set distance from the arm to the core is at most a
positive finite `B`, there is a curve in `V` from a point of the arm to a point of the core with
`D`-length at most `2B`. -/
theorem exists_attachment_path (D : ExtMetric α) (V : Set α) {P K : Set V} {B : ℝ≥0∞}
    (hB0 : 0 < B) (hBt : B ≠ ⊤) (h : D.internalSetDist V P K ≤ B) :
    ∃ x ∈ P, ∃ y ∈ K, ∃ (Q : ℝ → α) (a b : ℝ), D.IsCurve Q a b ∧ MapsTo Q (Icc a b) V ∧
      Q a = (x : α) ∧ Q b = (y : α) ∧ D.len Q a b ≤ 2 * B := by
  have hlt : B < 2 * B := by
    rw [two_mul]
    exact ENNReal.lt_add_right hBt hB0.ne'
  obtain ⟨x, hx, y, hy, Q, a, b, hQ, hV, ha, hb, hlen⟩ :=
    exists_curve_of_internalSetDist_lt D V (h.trans_lt hlt)
  exact ⟨x, hx, y, hy, Q, a, b, hQ, hV, ha, hb, hlen.le⟩

/-- **SV-08.13, finitely many arms.** If every arm `A j` is within internal distance
`K · len_j` of the one core (with `0 < len_j < ∞`), there are attaching curves in `V`, one per arm, each
from a point of its arm to a point of the core, of total `D`-length at most `2K ∑_j len_j`. The core is
the same for all arms (it is fixed before them), so the replacement network `core ∪ ⋃ curves` pays the
core mass once. -/
theorem attach_finite_family (D : ExtMetric α) (V : Set α) (Kc : Set V) {k : ℕ}
    (A : Fin k → Set V) (len : Fin k → ℝ≥0∞) {K : ℝ} (hK : 0 < K)
    (hlen0 : ∀ j, 0 < len j) (hlenT : ∀ j, len j ≠ ⊤)
    (h : ∀ j, D.internalSetDist V (A j) Kc ≤ ENNReal.ofReal K * len j) :
    ∃ (Q : Fin k → ℝ → α) (a b : Fin k → ℝ),
      (∀ j, D.IsCurve (Q j) (a j) (b j) ∧ MapsTo (Q j) (Icc (a j) (b j)) V ∧
        (∃ x ∈ A j, Q j (a j) = (x : α)) ∧ (∃ y ∈ Kc, Q j (b j) = (y : α))) ∧
      ∑ j, D.len (Q j) (a j) (b j) ≤ 2 * ENNReal.ofReal K * ∑ j, len j := by
  have hex : ∀ j, ∃ (Q : ℝ → α) (a b : ℝ), (D.IsCurve Q a b ∧ MapsTo Q (Icc a b) V ∧
      (∃ x ∈ A j, Q a = (x : α)) ∧ (∃ y ∈ Kc, Q b = (y : α))) ∧
      D.len Q a b ≤ 2 * (ENNReal.ofReal K * len j) := by
    intro j
    have hB0 : 0 < ENNReal.ofReal K * len j :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hK).ne' (hlen0 j).ne'
    have hBT : ENNReal.ofReal K * len j ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hlenT j)
    obtain ⟨x, hx, y, hy, Q, a, b, hQ, hV, ha, hb, hlen⟩ := exists_attachment_path D V hB0 hBT (h j)
    exact ⟨Q, a, b, ⟨hQ, hV, ⟨x, hx, ha⟩, ⟨y, hy, hb⟩⟩, hlen⟩
  choose Q a b hQ hlen using hex
  refine ⟨Q, a, b, hQ, ?_⟩
  calc ∑ j, D.len (Q j) (a j) (b j) ≤ ∑ j, 2 * (ENNReal.ofReal K * len j) :=
        Finset.sum_le_sum fun j _ => hlen j
    _ = 2 * ENNReal.ofReal K * ∑ j, len j := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, mul_assoc]

end PositiveQMetric

#print axioms PositiveQMetric.exists_attachment_path
#print axioms PositiveQMetric.attach_finite_family
