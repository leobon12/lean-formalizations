import SupercriticalLQGUniqueness.B2.DG20Conc.LaneCTailMoment
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
# The inverse-moment consequence of the crossing tail

SV-05.6, Lemma 5.2, paper text lines 1224–1232 (PDF p. 23).
This scalar adapter consumes the precise tail (5.5), rather than a
literature moment hypothesis. Its constants are uniform in the cutoff.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace PositiveQMetric

/-- Scalar tail-to-moment adapter for (5.5). All crossings must be positive
before forming their logarithms. -/
theorem inverse_moment_of_crossing_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (C : ℕ → ℝ) (T : ℕ → Ω → ℝ) (hCpos : ∀ n, 0 < C n)
    (hTpos : ∀ n ω, 0 < T n ω) (hT : ∀ n, Measurable (T n))
    {CA cA tA : ℝ} (hCA : 0 < CA) (hcA : 0 < cA) (htA : 2 ≤ tA)
    (htail : ∀ n : ℕ, ∀ t : ℝ, tA ≤ t →
      P.real {ω | T n ω < Real.exp (-t) * C n} ≤
        CA * Real.exp (-cA * t ^ 2 / Real.log (t + 2)))
    {s : ℝ} (hs : 0 < s) :
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ,
      Integrable (fun ω => (C n / T n ω) ^ s) P ∧
        (∫ ω, (C n / T n ω) ^ s ∂P) ≤ M := by
  let Y := fun n ω => max 0 (Real.log (C n / T n ω))
  have hY0 : ∀ n ω, 0 ≤ Y n ω := fun n ω => le_max_left _ _
  have hYm : ∀ n, Measurable (Y n) := fun n =>
    measurable_const.max ((measurable_const.div (hT n)).log)
  let xMin := max 4 (2 * tA)
  have hMin : 0 ≤ xMin := (by norm_num : (0 : ℝ) ≤ 4).trans (le_max_left _ _)
  have hYtail (n : ℕ) (t : ℝ) (ht : xMin < t) :
      P {ω | t ≤ Y n ω} ≤
        ENNReal.ofReal (1 * CA * Real.exp (-(cA / 4) * t ^ 2 / Real.log t)) := by
    have ht4 : 4 < t := lt_of_le_of_lt (le_max_left _ _) ht
    have htA' : tA ≤ t / 2 := by
      have := lt_of_le_of_lt (le_max_right _ _) ht
      linarith
    have hsub : {ω | t ≤ Y n ω} ⊆ {ω | T n ω < Real.exp (-(t / 2)) * C n} := by
      intro ω hω
      have hlog : t ≤ Real.log (C n / T n ω) := by
        exact (le_max_iff.mp hω).resolve_left (by linarith)
      have hexp : Real.exp (t / 2) < C n / T n ω :=
        (Real.lt_log_iff_exp_lt (div_pos (hCpos n) (hTpos n ω))).mp (by linarith)
      have hd := (lt_div_iff₀ (hTpos n ω)).mp hexp
      rw [Real.exp_neg]
      apply (lt_inv_mul_iff₀ (Real.exp_pos (t / 2))).mpr
      nlinarith
    have hp := (measureReal_mono hsub).trans (htail n (t / 2) htA')
    have hlogpos : 0 < Real.log (t / 2 + 2) := Real.log_pos (by linarith)
    have hlogle : Real.log (t / 2 + 2) ≤ Real.log t :=
      Real.log_le_log (by linarith) (by linarith)
    have hlogt : 0 < Real.log t := Real.log_pos (by linarith)
    have hexple : -cA * (t / 2) ^ 2 / Real.log (t / 2 + 2) ≤
        -(cA / 4) * t ^ 2 / Real.log t := by
      have hh := div_le_div_of_nonneg_left
        (show 0 ≤ cA * (t / 2) ^ 2 by positivity) hlogpos hlogle
      calc
        _ = -(cA * (t / 2) ^ 2 / Real.log (t / 2 + 2)) := by ring
        _ ≤ -(cA * (t / 2) ^ 2 / Real.log t) := neg_le_neg hh
        _ = _ := by ring
    have hp' := hp.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexple) hCA.le)
    apply (ENNReal.toReal_le_toReal (measure_ne_top P _) ENNReal.ofReal_ne_top).mp
    rw [one_mul, ENNReal.toReal_ofReal (by positivity)]
    exact hp'
  let M := Real.exp (s * max xMin
    (LQGMetric.DDDF.T20B.tailX0 s 1 CA (cA / 4))) + 1
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨M, hM, fun n => ?_⟩
  have hb := SupercriticalLQGUniqueness.B2.DG20Conc.laneC_lintegral_exp_le_of_tail_logsq_above
    (P := P) (hY0 n) (hYm n).aemeasurable hs (by norm_num : (0 : ℝ) ≤ 1)
    hCA (by positivity : 0 < cA / 4) hMin (hYtail n)
  have hpoint (ω : Ω) : (C n / T n ω) ^ s ≤ Real.exp (s * Y n ω) := by
    rw [Real.rpow_def_of_pos (div_pos (hCpos n) (hTpos n ω))]
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left
      (le_max_right 0 (Real.log (C n / T n ω))) hs.le
    simpa only [Y, mul_comm] using this
  have hnonneg : ∀ ω, 0 ≤ (C n / T n ω) ^ s := fun ω => Real.rpow_nonneg
    (div_pos (hCpos n) (hTpos n ω)).le _
  have hmeas : Measurable (fun ω => (C n / T n ω) ^ s) :=
    (measurable_const.div (hT n)).pow_const s
  have hlin : (∫⁻ ω, ENNReal.ofReal ((C n / T n ω) ^ s) ∂P) ≤ ENNReal.ofReal M :=
    (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hpoint ω)).trans hb
  have hint : Integrable (fun ω => (C n / T n ω) ^ s) P := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hnonneg)).mpr
      (lt_of_le_of_lt hlin ENNReal.ofReal_lt_top)
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnonneg)
    hmeas.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin).trans_eq
    (ENNReal.toReal_ofReal hM.le)

end PositiveQMetric

#print axioms PositiveQMetric.inverse_moment_of_crossing_tail
