import PositiveQMetric.S17.Comparison
import LQGMetric.Metric.Geodesic
import Mathlib.Tactic

/-!
# SV-18.4: cost saved by replacing a middle crossing

Lemma 13.29, paper text lines 4197–4224. The endpoint distances below are
actual constrained distances. A cheap middle connection gives the displayed
cost saving even when its distance infimum is not attained; the triangle
inequality and the shared internal-metric comparison already take infima.
-/

set_option autoImplicit false
noncomputable section
open Set LQGMetric.MetricGeometry
open scoped ENNReal
namespace PositiveQMetric

/-- The deterministic single-interval saving in SV-18.4, before the lower
crossing charge and the parent cap are substituted. -/
theorem constrained_middle_saving {X : Type*} (A B : ExtMetric X) (K : Set X)
    (P : ℝ → K) {L u v C c : ℝ}
    (hC : 0 < C) (hc : 0 ≤ c)
    (hcomp : ∀ x y, B (x, y) ≤ ENNReal.ofReal C * A (x, y))
    (hP : A.IsCurve (fun t => (P t : X)) 0 L)
    (hunit : HasUnitSpeedOn (A.pt ∘ fun t => (P t : X)) (Icc 0 L))
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ L)
    (hmiddle : B.internal K (P u, P v) ≤
      ENNReal.ofReal c * ENNReal.ofReal (v - u)) :
    B.internal K (P 0, P L) ≤ ENNReal.ofReal (C * L - (C - c) * (v - u)) := by
  have hCu : Real.toNNReal C ≠ 0 := (Real.toNNReal_pos.mpr hC).ne'
  have hsub (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L) :
      B.internal K (P a, P b) ≤ ENNReal.ofReal (C * (b - a)) := by
    have hcurve : A.IsCurve (fun t => (P t : X)) a b :=
      ⟨hab, hP.2.mono (Icc_subset_Icc ha hb)⟩
    have hint := ExtMetric.internal_le_mul_of_dist_le hCu hcomp K (P a, P b)
    have hlen : A.len (fun t => (P t : X)) a b = ENNReal.ofReal (b - a) :=
      curveLength_of_hasUnitSpeedOn hunit ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩
    calc
      B.internal K (P a, P b) ≤ ENNReal.ofReal C * A.internal K (P a, P b) := hint
      _ ≤ ENNReal.ofReal C * A.len (fun t => (P t : X)) a b := by
        gcongr
        exact A.internal_le_len K hcurve (fun t _ => (P t).property)
      _ = ENNReal.ofReal (C * (b - a)) := by
        rw [hlen, ENNReal.ofReal_mul hC.le]
  have hleft := hsub 0 u le_rfl hu (huv.trans hv)
  have hright := hsub v L (hu.trans huv) hv le_rfl
  have hmid : B.internal K (P u, P v) ≤ ENNReal.ofReal (c * (v - u)) := by
    rwa [ENNReal.ofReal_mul hc]
  calc
    B.internal K (P 0, P L) ≤
        B.internal K (P 0, P u) + B.internal K (P u, P v) +
          B.internal K (P v, P L) :=
      (B.internal_triangle K (P 0) (P v) (P L)).trans
        (add_le_add (B.internal_triangle K (P 0) (P u) (P v)) le_rfl)
    _ ≤ ENNReal.ofReal (C * (u - 0)) + ENNReal.ofReal (c * (v - u)) +
        ENNReal.ofReal (C * (L - v)) := add_le_add (add_le_add hleft hmid) hright
    _ = ENNReal.ofReal (C * L - (C - c) * (v - u)) := by
      rw [← ENNReal.ofReal_add (mul_nonneg hC.le (by linarith))
        (mul_nonneg hc (sub_nonneg.mpr huv)),
        ← ENNReal.ofReal_add (by positivity) (mul_nonneg hC.le (sub_nonneg.mpr hv))]
      congr 1
      ring

/-- The exact numerical conversion from a lower crossing charge and an upper
parent cap to the proportional saving `γ=(C-c)aH/AH` of SV-18.4. -/
theorem capped_charge_proportional_saving {C c aH AH s parent middle : ℝ}
    (hCc : c < C) (haH : 0 < aH) (hAH : 0 < AH) (_hs : 0 ≤ s)
    (hcap : parent ≤ AH * s) (hcross : aH * s ≤ middle) :
    0 < (C - c) * aH / AH ∧
      (C - c) * aH / AH * parent ≤ (C - c) * middle := by
  have hdiff : 0 < C - c := sub_pos.mpr hCc
  refine ⟨div_pos (mul_pos hdiff haH) hAH, ?_⟩
  calc
    (C - c) * aH / AH * parent ≤ (C - c) * aH / AH * (AH * s) :=
      mul_le_mul_of_nonneg_left hcap (by positivity)
    _ = (C - c) * (aH * s) := by field_simp
    _ ≤ (C - c) * middle := mul_le_mul_of_nonneg_left hcross hdiff.le

end PositiveQMetric

#print axioms PositiveQMetric.constrained_middle_saving
#print axioms PositiveQMetric.capped_charge_proportional_saving
