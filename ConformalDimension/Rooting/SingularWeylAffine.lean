import ConformalDimension.Rooting.SingularWeyl

/-!
# Affine coordinate change for the singular Weyl scaling (packet PC4b, item 4: deterministic part)

With `T y = r y + a` (`r ≠ 0`), `(e^{ξ φ∘T}·M(T·,T·))` with the singular point `T⁻¹ x` is `e^{ξ φ}·M` with the
singular point `x`, read in the coordinates `T` (`singWeylScale_affine`); in particular translation by `x` moves the
singular point to `0` (`singWeylScale_translate`). Port of HigherDimLQGMetric's `weylScaleOn_affine` (paths are
transported by `T` and `T⁻¹`; the weights agree pointwise, `singWeight_affine`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace ConformalDimension.Rooting

open HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP (Rd)

variable {d : ℕ} {ξ : ℝ} {φ : Rd d → ℝ} {x : Rd d}

theorem singWeight_affine {r : ℝ} (hr : r ≠ 0) (a y : Rd d) :
    singWeight ξ (fun y => φ (ContMetric.affineMap r a y)) (r⁻¹ • (x - a)) y =
      singWeight ξ φ x (ContMetric.affineMap r a y) := by
  have hiff : y = r⁻¹ • (x - a) ↔ ContMetric.affineMap r a y = x := by
    constructor
    · rintro rfl; exact ContMetric.affineMap_inv hr a x
    · intro h; rw [← h, ContMetric.affineMap_inv' hr]
  unfold singWeight
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hiff.1 h1) h2
  · exact absurd (hiff.2 h2) h1
  · rfl

/-- **Affine coordinate change** for the singular Weyl scaling. -/
theorem singWeylScale_affine {r : ℝ} (hr : r ≠ 0) (a : Rd d) (M : ContMetric d) (u v : Rd d) :
    singWeylScale ξ (fun y => φ (ContMetric.affineMap r a y)) (r⁻¹ • (x - a)) (M.affine r hr a) u v =
      singWeylScale ξ φ x M (ContMetric.affineMap r a u) (ContMetric.affineMap r a v) := by
  apply le_antisymm
  · refine le_singWeylScale fun L Q hL _ hu h0 h1 => ?_
    have huP : HasUnitSpeedOn ((M.affine r hr a).pt ∘ fun t => r⁻¹ • (Q t - a)) (Icc 0 L) :=
      hasUnitSpeedOn_congr_edist (fun s t => by
        rw [ContMetric.edist_affine, ← ContMetric.affineMap_apply, ← ContMetric.affineMap_apply,
          ContMetric.affineMap_inv hr, ContMetric.affineMap_inv hr]) hu
    refine (singWeylScale_le hL (continuousOn_of_hasUnitSpeedOn huP) huP
      (by rw [h0, ContMetric.affineMap_inv' hr]) (by rw [h1, ContMetric.affineMap_inv' hr])).trans_eq ?_
    refine setLIntegral_congr_fun measurableSet_Icc fun t _ => ?_
    rw [singWeight_affine hr, ContMetric.affineMap_inv hr]
  · refine le_singWeylScale fun L P hL _ hu h0 h1 => ?_
    have huQ : HasUnitSpeedOn (M.pt ∘ fun t => ContMetric.affineMap r a (P t)) (Icc 0 L) :=
      hasUnitSpeedOn_congr_edist (fun s t => (ContMetric.edist_affine hr a M _ _).symm) hu
    refine (singWeylScale_le hL (continuousOn_of_hasUnitSpeedOn huQ) huQ (by rw [h0])
      (by rw [h1])).trans_eq ?_
    exact setLIntegral_congr_fun measurableSet_Icc fun t _ => (singWeight_affine hr a (P t)).symm

/-- **Translation**: moving the singular point `x` to `0`. -/
theorem singWeylScale_translate (M : ContMetric d) (u v : Rd d) :
    singWeylScale ξ (fun y => φ (y + x)) 0 (M.affine 1 one_ne_zero x) u v =
      singWeylScale ξ φ x M (u + x) (v + x) := by
  have h := singWeylScale_affine (ξ := ξ) (φ := φ) (x := x) one_ne_zero x M u v
  simp only [ContMetric.affineMap_apply, one_smul, sub_self, smul_zero] at h
  exact h

end ConformalDimension.Rooting
