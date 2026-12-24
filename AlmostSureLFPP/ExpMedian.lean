import NonposCharge.Defs.ABPath
import PositiveQMetric.Assembly.Vocab

/-!
# The exponent of a median from tails

If `X_ε < ε^{χ+η}` and `X_ε > ε^{χ-η}` have probability less than `1/2` for small `ε`, every `η > 0`, then `log Med(X_ε) / log ε → χ`. No measurability is needed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric NonposCharge
open scoped ENNReal

namespace AlmostSureLFPP.Exp

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem le_lowerMed {X : Ω → ℝ≥0∞} {L : ℝ≥0∞} (h : P {ω | X ω < L} < 2⁻¹) : L ≤ lowerMed P X :=
  le_sInf fun m hm => by
    by_contra hlt
    exact absurd (hm.trans (measure_mono fun ω (hω : X ω ≤ m) => show X ω < L from hω.trans_lt (not_le.1 hlt))) (not_le.2 h)

theorem lowerMed_le [IsProbabilityMeasure P] {X : Ω → ℝ≥0∞} {H : ℝ≥0∞} (h : P {ω | H < X ω} < 2⁻¹) : lowerMed P X ≤ H := by
  refine sInf_le ?_
  by_contra hlt
  have h1 : (1 : ℝ≥0∞) ≤ P {ω | X ω ≤ H} + P {ω | H < X ω} := by
    rw [← measure_univ (μ := P)]
    exact (measure_mono fun ω _ => le_or_gt (X ω) H).trans (measure_union_le _ _)
  have h2 := ENNReal.add_lt_add (not_le.1 hlt) h
  rw [ENNReal.inv_two_add_inv_two] at h2
  exact absurd (h1.trans_lt h2) (lt_irrefl _)

theorem eventually_scale_lt {r : ℝ} (hr : 0 < r) : ∀ᶠ ε : Scale in Assembly.smallScales, ε.1 < r :=
  (show Tendsto (Subtype.val : Scale → ℝ) Assembly.smallScales (𝓝 0) from tendsto_comap).eventually (gt_mem_nhds hr)

theorem tendsto_of_tails [IsProbabilityMeasure P] {X : Scale → Ω → ℝ≥0∞} {χ : ℝ}
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ ε : Scale in Assembly.smallScales, P {ω | X ε ω < ENNReal.ofReal (ε.1 ^ (χ + η))} < 2⁻¹ ∧ P {ω | ENNReal.ofReal (ε.1 ^ (χ - η)) < X ε ω} < 2⁻¹) :
    Tendsto (fun ε : Scale => Real.log (lowerMed P (X ε)).toReal / Real.log ε.1) Assembly.smallScales (𝓝 χ) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  filter_upwards [h (η / 2) (half_pos hη), eventually_scale_lt one_pos] with ε hε h1
  have hl : Real.log ε.1 < 0 := Real.log_neg ε.2 h1
  have hp : ∀ x : ℝ, 0 < ε.1 ^ x := fun x => Real.rpow_pos_of_pos ε.2 x
  have hU := lowerMed_le hε.2
  have hL := (ENNReal.ofReal_le_iff_le_toReal (hU.trans_lt ENNReal.ofReal_lt_top).ne).1 (le_lowerMed hε.1)
  have hU' := ENNReal.toReal_le_of_le_ofReal (hp _).le hU
  have l1 := Real.log_le_log (hp _) hL
  have l2 := Real.log_le_log ((hp _).trans_le hL) hU'
  rw [Real.log_rpow ε.2] at l1 l2
  rw [Real.dist_eq, abs_lt]
  constructor
  · have : χ - η / 2 ≤ Real.log (lowerMed P (X ε)).toReal / Real.log ε.1 := by rw [le_div_iff_of_neg hl]; exact l2
    linarith
  · have : Real.log (lowerMed P (X ε)).toReal / Real.log ε.1 ≤ χ + η / 2 := by rw [div_le_iff_of_neg hl]; exact l1
    linarith

end AlmostSureLFPP.Exp
