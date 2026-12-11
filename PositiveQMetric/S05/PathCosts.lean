import PositiveQMetric.S05.Inputs
import PositiveQMetric.S04.Crossing
import HigherDimLQGMetric.Metric.Lemma21

/-!
# Restoring the coarse density on a detected shell

SV-05.4, the deterministic charge in Lemma 5.2, paper text lines 1241–1248
(PDF p. 23). All lengths below use the existing generic arclength API.
The named SV-04.1 input is consumed only to identify the shared finite-cutoff
LFPP distance with the weighted distance for continuous curves.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

theorem infAlong_mul_positive {X : Type*} (w : X → ℝ) (P : ℝ → X)
    {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    HigherDimLQGMetric.infAlong (fun x => c * w x) P a b =
      ENNReal.ofReal c * HigherDimLQGMetric.infAlong w P a b := by
  simp only [HigherDimLQGMetric.infAlong, ENNReal.ofReal_mul hc.le]
  rw [ENNReal.mul_iInf_of_ne (ne_of_gt (ENNReal.ofReal_pos.mpr hc)) ENNReal.ofReal_ne_top]
  congr 1
  funext t
  rw [ENNReal.mul_iInf_of_ne (ne_of_gt (ENNReal.ofReal_pos.mpr hc)) ENNReal.ofReal_ne_top]

theorem weightedLength_mul_positive {X : Type*} [PseudoEMetricSpace X]
    (w : X → ℝ) (P : ℝ → X) {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    HigherDimLQGMetric.weightedLength (fun x => c * w x) P a b =
      ENNReal.ofReal c * HigherDimLQGMetric.weightedLength w P a b := by
  simp only [HigherDimLQGMetric.weightedLength, infAlong_mul_positive w P hc, mul_assoc]
  exact HigherDimLQGMetric.partitionSup_const_mul _ _ _ _

/-- Density splitting restores a lower coarse factor on a chosen subpath.
The original curve may have infinite length and may self-intersect. -/
theorem coarse_factor_weightedLength {d : ℕ} (xi : ℝ) (hxi : 0 ≤ xi)
    (G F : Space d → ℝ) {P : ℝ → Space d} {a b u v m : ℝ}
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b)
    (hG : ∀ t ∈ Icc u v, m ≤ G (P t)) :
    ENNReal.ofReal (Real.exp (xi * m)) *
        HigherDimLQGMetric.weightedLength (fun x => Real.exp (xi * F x)) P u v ≤
      HigherDimLQGMetric.weightedLength (fun x => Real.exp (xi * (G x + F x))) P a b := by
  rw [← weightedLength_mul_positive _ _ (Real.exp_pos _) u v]
  refine (HigherDimLQGMetric.weightedLength_mono_weight (fun t ht => ?_)).trans
    (HigherDimLQGMetric.weightedLength_mono_interval hau huv hvb)
  rw [← Real.exp_add, Real.exp_le_exp]
  have h := mul_le_mul_of_nonneg_left (hG t ht) hxi
  nlinarith

/-- The metric length of an arbitrary continuous path has precisely the
density-integral meaning, conditional only on the outstanding SV-04.1 bridge. -/
theorem finiteCutoff_curveLength_eq {d : ℕ} (hbridge : FiniteCutoffDistanceInput d)
    (xi : ℝ) (φ : C(Space d, ℝ)) {P : ℝ → Space d} {a b : ℝ}
    (hP : ContinuousOn P (Icc a b)) :
    HigherDimLQGMetric.curveLengthWith (weightedDistanceIn xi φ univ) P a b =
      HigherDimLQGMetric.weightedLength (fun x => Real.exp (xi * φ x)) P a b := by
  have heq : weightedDistanceIn xi φ univ =
      HigherDimLQGMetric.weylDistOn (fun x => Real.exp (xi * φ x)) univ := by
    funext x y
    exact hbridge xi φ univ isOpen_univ convex_univ.isPreconnected x (mem_univ _) y (mem_univ _)
  rw [heq]
  exact HigherDimLQGMetric.curveLengthWith_weylDistOn isOpen_univ
    (Real.continuous_exp.comp (continuous_const.mul φ.continuous)).continuousOn
    hP (fun _ _ => mem_univ _)

/-- The fine crossing charge bounds the generic length of any completed
shell subpath. This uses the shared LFPP distance, with no differentiability
restriction on the selected old path. -/
theorem fine_crossing_le_weightedLength {d : ℕ}
    (hbridge : FiniteCutoffDistanceInput d) (xi : ℝ) (F : C(Space d, ℝ))
    {P : ℝ → Space d} {a b r R : ℝ} (hab : a ≤ b)
    (hP : ContinuousOn P (Icc a b)) (z : Space d)
    (hstart : P a ∈ HigherDimLQGMetric.DGZ.lsph z r)
    (hstop : P b ∈ HigherDimLQGMetric.DGZ.lsph z R) :
    ENNReal.ofReal (HigherDimLQGMetric.DGZ.acrossDist xi F z R r) ≤
      HigherDimLQGMetric.weightedLength (fun x => Real.exp (xi * F x)) P a b := by
  have hdist := ENNReal.ofReal_le_ofReal
    (HigherDimLQGMetric.DGZ.acrossDist_le_lfppMetric (ξ := xi) (φ := F) hstart hstop)
  have heq : ENNReal.ofReal (HigherDimLQGMetric.DGZ.lfppMetric xi F (P a) (P b)) =
      weightedDistanceIn xi F univ (P a) (P b) :=
    (weightedDistanceIn_eq_ofReal xi F.continuous (HigherDimLQGMetric.DGZ.pcwJoined_univ _ _)).symm
  rw [heq, hbridge xi F univ isOpen_univ convex_univ.isPreconnected
    (P a) (mem_univ _) (P b) (mem_univ _)] at hdist
  exact hdist.trans (HigherDimLQGMetric.weylDistOn_le_of_curve hab hP (fun _ _ => mem_univ _))

end PositiveQMetric

#print axioms PositiveQMetric.coarse_factor_weightedLength
#print axioms PositiveQMetric.finiteCutoff_curveLength_eq
#print axioms PositiveQMetric.fine_crossing_le_weightedLength
