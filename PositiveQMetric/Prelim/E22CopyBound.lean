import PositiveQMetric.Prelim.E22Chain
import HigherDimLFPP.Exist.Quantile

/-! Uniform finite-chain logarithmic comparison from marginal copy estimates. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open HigherDimLFPP.Conc
open scoped ENNReal BigOperators

namespace PositiveQMetric

theorem e22_log_quantile_bound_of_copies
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [Nonempty I]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {D Y : Ω → ℝ} (hD : AEMeasurable D P) (hY : AEMeasurable Y P)
    (hDpos : ∀ᵐ ω ∂P, 0 < D ω) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω)
    (copy : I → Ω → ℝ) (hcopy : ∀ i, AEMeasurable (copy i) P)
    (hcopypos : ∀ i, ∀ᵐ ω ∂P, 0 < copy i ω)
    {r ρ C S : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hρr : ρ ≤ r) (hr1 : r ≤ 1)
    (_hC : 0 ≤ C) (hS : 1 ≤ S)
    (hchain : ∀ ω, D ω ≤ r * ∑ i, copy i ω)
    {p q high : ℝ≥0∞} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hh0 : 0 < high) (hh1 : high < 1)
    (hbudget : (Fintype.card I : ℝ≥0∞) * (1 - high) ≤ 1 - p)
    (hcomp : ∀ i,
      |Real.log (LQGMetric.lowerQuantile (P.map (copy i)) high) -
        Real.log (LQGMetric.lowerQuantile (P.map Y) q)| ≤ C * S) :
    Real.log (LQGMetric.lowerQuantile (P.map D) p) -
      Real.log (LQGMetric.lowerQuantile (P.map Y) q) ≤
      (|Real.log ρ| + Real.log (Fintype.card I : ℝ) + C) * S := by
  classical
  let b := LQGMetric.lowerQuantile (P.map Y) q
  have hb : 0 < b := lowerQuantile_map_pos hY hYpos hq0 hq1
  have hqD := lowerQuantile_map_pos hD hDpos hp0 hp1
  have hpiece (i : I) : P {ω | r * (Real.exp (C * S) * b) < r * copy i ω} ≤ 1 - high := by
    have hqi := lowerQuantile_map_pos (hcopy i) (hcopypos i) hh0 hh1
    have hc := (abs_le.mp (hcomp i)).2
    have hlevel : LQGMetric.lowerQuantile (P.map (copy i)) high ≤ Real.exp (C * S) * b := by
      have he := Real.exp_le_exp.mpr (show Real.log (LQGMetric.lowerQuantile (P.map (copy i)) high) ≤
        C * S + Real.log b by dsimp [b]; linarith)
      simpa only [Real.exp_add, Real.exp_log hqi, Real.exp_log hb] using he
    have ht : (P.map (copy i)) (Ioi (LQGMetric.lowerQuantile (P.map (copy i)) high)) ≤ 1 - high := by
      rw [LQGMetric.measure_Ioi_eq_one_sub]
      exact tsub_le_tsub_left
        ((LQGMetric.le_measure_Iic_iff_lowerQuantile_le hh0 hh1).mpr le_rfl) 1
    rw [Measure.map_apply_of_aemeasurable (hcopy i) measurableSet_Ioi] at ht
    refine (measure_mono (t := (copy i) ⁻¹' Ioi (LQGMetric.lowerQuantile (P.map (copy i)) high)) ?_).trans ht
    intro ω hω
    exact hlevel.trans_lt ((mul_lt_mul_iff_right₀ hr).mp hω)
  have hsum : (∑ i, P {ω | r * (Real.exp (C * S) * b) < r * copy i ω}) ≤ 1 - p := by
    calc
      _ ≤ ∑ _i : I, (1 - high) := Finset.sum_le_sum fun i _ => hpiece i
      _ = (Fintype.card I : ℝ≥0∞) * (1 - high) := by simp
      _ ≤ _ := hbudget
  have hbound := e22_quantile_le_of_chain hD (fun i ω => r * copy i ω)
    (fun _ => r * (Real.exp (C * S) * b)) ∅
    (fun ω _ => by simpa only [Finset.mul_sum] using hchain ω)
    hp0 hp1 (by simpa only [measure_empty, zero_add] using hsum)
  have hJ : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hlog := Real.log_le_log hqD hbound
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlog
  rw [Real.log_mul hJ.ne' (mul_pos hr (mul_pos (Real.exp_pos _) hb)).ne',
    Real.log_mul hr.ne' (mul_pos (Real.exp_pos _) hb).ne',
    Real.log_mul (Real.exp_pos _).ne' hb.ne', Real.log_exp] at hlog
  have hrlog : Real.log r ≤ 0 := Real.log_nonpos hr.le hr1
  have hrρ : Real.log ρ ≤ Real.log r := Real.log_le_log hρ hρr
  have hρlog : |Real.log ρ| = -Real.log ρ := abs_of_nonpos (hrρ.trans hrlog)
  have hJlog : 0 ≤ Real.log (Fintype.card I : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  have hfactor : 0 ≤ |Real.log ρ| + Real.log (Fintype.card I : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hS hfactor
  dsimp [b] at *
  nlinarith [abs_nonneg (Real.log ρ)]

end PositiveQMetric

#print axioms PositiveQMetric.e22_log_quantile_bound_of_copies
