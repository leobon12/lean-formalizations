import PositiveQMetric.Prelim.E21SupMean
import HigherDimLQGMetric.DGZ.ConcentrationQuantile

/-! Uniform bounded-ratio scale-band supremum estimate used in similarity couplings. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open HigherDimLFPP HigherDimLFPP.Conc
open scoped ENNReal

namespace PositiveQMetric

theorem e22_bounded_band_sup
    {d : ℕ} [NeZero d] {κ : Rd d → ℝ} (hκ : IsLFPPKernel κ)
    {R V : ℝ} (hR : 0 ≤ R) (hV : 0 < V)
    {δ : ℝ≥0∞} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ},
      IsWhiteNoise P W → ∀ {a b : ℝ}, 0 < a → a ≤ 1 → a ≤ b →
      Real.log (b / a) ≤ V → ∀ {H : Rd d → Ω → ℝ},
      IsBandVersion P W κ a b H →
      P {ω | ∃ z ∈ Osc.box (0 : Rd d) R,
        C * Real.sqrt (Real.log (1 / a) + 1) < |H z ω|} ≤ δ := by
  obtain ⟨L, hL, hsup⟩ := exists_bandSup_bounds (d := d) hκ
  obtain ⟨A, hA, hmean⟩ := supMean_le_sqrt_log d (L := L) (V := V) hR
  let u := Real.sqrt V * quantileConst δ.toReal
  have hu : 0 ≤ u := mul_nonneg (Real.sqrt_nonneg _) (quantileConst_nonneg _)
  have hd0 : 0 < δ.toReal := ENNReal.toReal_pos hδ0.ne' (ne_of_lt (hδ1.trans ENNReal.one_lt_top))
  have hd1 : δ.toReal < 1 := by
    have h := (ENNReal.toReal_lt_toReal
      (ne_of_lt (hδ1.trans ENNReal.one_lt_top)) ENNReal.one_ne_top).mpr hδ1
    simpa only [ENNReal.toReal_one] using h
  have hprob : ENNReal.ofReal (2 * Real.exp (-u ^ 2 / (2 * V))) ≤ δ := by
    have h := HigherDimLQGMetric.DGZ.ofReal_two_mul_exp_neg_quantileConst_lt
      (Real.sqrt_pos.mpr hV) hd0 hd1
    rw [Real.sq_sqrt hV.le, ENNReal.ofReal_toReal (ne_of_lt (hδ1.trans ENNReal.one_lt_top))] at h
    exact h.le
  refine ⟨A + u + 1, by positivity, ?_⟩
  intro Ω _ P W hW a b ha ha1 hab hbV H hH
  obtain ⟨_, _, _, htail⟩ := hsup hW ha hab hH hV hbV (0 : Rd d) hR
  have hs : 1 ≤ Real.sqrt (Real.log (1 / a) + 1) :=
    Real.one_le_sqrt.mpr (by have := Real.log_nonneg ((one_le_div ha).mpr ha1); linarith)
  have hthr : SupB.supMean d L V (d * Real.log (2 * R / a + 1)) + u ≤
      (A + u + 1) * Real.sqrt (Real.log (1 / a) + 1) := by
    have hm := hmean ha ha1
    nlinarith
  exact (measure_mono fun ω hω => by
    obtain ⟨z, hz, ht⟩ := hω
    exact ⟨z, hz, hthr.trans_lt ht⟩).trans ((htail hu).trans hprob)

end PositiveQMetric

#print axioms PositiveQMetric.e22_bounded_band_sup
