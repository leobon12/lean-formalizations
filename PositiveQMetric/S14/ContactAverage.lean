import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic

/-!
# SV-14.8: one contact for every mesh scale

This is the nonnegative Tonelli/averaging step in (13.5), Lemma 13.5,
`source/positive-q-metric-2026-11-16.txt`, lines 2940–2946 and 2969–2974
(PDF pp. 55–56). The explicit integral bound is the conclusion of SV-14.7.
The function `U k a` is the charge at the actual contact indexed by `a`;
no measurable selection across different arms is asserted.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace PositiveQMetric.S14

/-- SV-14.8 / (13.5): nonnegative Tonelli selects one common level for a
summable charge series. Summability of the selected real series is part of
its conclusion, so the real `tsum` cannot conceal a divergent series. -/
theorem exists_summable_charges_of_lintegral_bound
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (I : Set α)
    (hI₀ : μ I ≠ 0) (hI_top : μ I ≠ ∞)
    (U : ℕ → α → ℝ) (b : ℕ → ℝ) (C : ℝ)
    (hU : ∀ k a, a ∈ I → 0 ≤ U k a)
    (hUm : ∀ k, AEMeasurable (fun a => ENNReal.ofReal (U k a)) (μ.restrict I))
    (hb : ∀ k, 0 ≤ b k) (hbSum : Summable b) (hC : 0 ≤ C)
    (hbound : ∀ k, ∫⁻ a in I, ENNReal.ofReal (U k a) ∂μ ≤
      ENNReal.ofReal (C * b k)) :
    ∃ a ∈ I, Summable (fun k => U k a) ∧
      (∑' k, U k a) ≤ (2 * C / (μ I).toReal) * ∑' k, b k := by
  let F : α → ℝ≥0∞ := fun a => ∑' k, ENNReal.ofReal (U k a)
  have hFm : AEMeasurable F (μ.restrict I) := AEMeasurable.tsum hUm
  have hCbs : Summable (fun k => C * b k) := hbSum.mul_left C
  have hsum_nonneg : 0 ≤ ∑' k, b k := tsum_nonneg hb
  have htotal : ∫⁻ a in I, F a ∂μ ≤ ENNReal.ofReal (C * ∑' k, b k) := by
    calc
      ∫⁻ a in I, F a ∂μ = ∑' k, ∫⁻ a in I, ENNReal.ofReal (U k a) ∂μ :=
        lintegral_tsum hUm
      _ ≤ ∑' k, ENNReal.ofReal (C * b k) := ENNReal.tsum_le_tsum hbound
      _ = ENNReal.ofReal (C * ∑' k, b k) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg hC (hb k)) hCbs,
          tsum_mul_left]
  obtain ⟨a, ha, havg⟩ := exists_le_setLAverage hI₀ hI_top hFm
  have hFa : F a ≤ ENNReal.ofReal (C * ∑' k, b k) / μ I := by
    exact havg.trans (by simpa only [setLAverage_eq] using ENNReal.div_le_div_right htotal (μ I))
  have hR_top : ENNReal.ofReal (C * ∑' k, b k) / μ I ≠ ∞ := by
    finiteness
  have hFa_top : F a ≠ ∞ := ne_top_of_le_ne_top hR_top hFa
  have hUa : Summable (fun k => U k a) := by
    simpa only [ENNReal.toReal_ofReal (hU _ a ha)] using ENNReal.summable_toReal hFa_top
  refine ⟨a, ha, hUa, ?_⟩
  have hreal : (∑' k, U k a) ≤ (C * ∑' k, b k) / (μ I).toReal := by
    have := ENNReal.toReal_mono hR_top hFa
    simpa only [F, ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top),
      ENNReal.toReal_ofReal (hU _ a ha), ENNReal.toReal_div,
      ENNReal.toReal_ofReal (mul_nonneg hC hsum_nonneg)] using this
  have hIpos : 0 < (μ I).toReal := ENNReal.toReal_pos hI₀ hI_top
  calc
    (∑' k, U k a) ≤ (C * ∑' k, b k) / (μ I).toReal := hreal
    _ ≤ (2 * C / (μ I).toReal) * ∑' k, b k := by
      have : 0 ≤ (C * ∑' k, b k) / (μ I).toReal :=
        div_nonneg (mul_nonneg hC hsum_nonneg) hIpos.le
      calc
        _ ≤ 2 * ((C * ∑' k, b k) / (μ I).toReal) := by linarith
        _ = _ := by ring

/-- SV-14.8 / (13.5), with the literal middle interval and mesh radii
`ρ_ℓ = r / 2^ℓ`. Here `U ℓ a` is the charge of the cell containing the
same actual contact `x(a)` at scale `ℓ`. The integral hypothesis is precisely
the SV-14.7 estimate after composing the cell charge with that contact. -/
theorem exists_contact_summable_charges
    (r J T : ℝ) (L : ℕ) (B : ℕ → ℝ) (U : ℕ → ℝ → ℝ)
    (hr : 0 < r) (hJ : 0 ≤ J) (hT : 0 ≤ T)
    (hU : ∀ k a, a ∈ Icc (5 * r / 4) (7 * r / 4) → 0 ≤ U (L + k) a)
    (hUm : ∀ k, AEMeasurable (fun a => ENNReal.ofReal (U (L + k) a))
      (volume.restrict (Icc (5 * r / 4) (7 * r / 4))))
    (hB : ∀ k, 0 ≤ B (L + k))
    (hSum : Summable (fun k => (r / (2 : ℝ) ^ (L + k)) * B (L + k)))
    (hbound : ∀ k,
      ∫⁻ a in Icc (5 * r / 4) (7 * r / 4), ENNReal.ofReal (U (L + k) a) ≤
        ENNReal.ofReal (J * T * ((r / (2 : ℝ) ^ (L + k)) * B (L + k)))) :
    ∃ a ∈ Icc (5 * r / 4) (7 * r / 4),
      Summable (fun k => U (L + k) a) ∧
      (∑' k, U (L + k) a) ≤
        (2 * J * T / (volume (Icc (5 * r / 4) (7 * r / 4))).toReal) *
          ∑' k, (r / (2 : ℝ) ^ (L + k)) * B (L + k) := by
  have hI₀ : volume (Icc (5 * r / 4) (7 * r / 4)) ≠ 0 := by
    rw [Real.volume_Icc]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith))
  have hI_top : volume (Icc (5 * r / 4) (7 * r / 4)) ≠ ∞ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hb : ∀ k, 0 ≤ (r / (2 : ℝ) ^ (L + k)) * B (L + k) := by
    intro k
    exact mul_nonneg (div_nonneg hr.le (by positivity)) (hB k)
  simpa only [mul_assoc] using exists_summable_charges_of_lintegral_bound volume
    (Icc (5 * r / 4) (7 * r / 4)) hI₀ hI_top
    (fun k a => U (L + k) a) (fun k => (r / (2 : ℝ) ^ (L + k)) * B (L + k))
    (J * T) hU hUm hb hSum (mul_nonneg hJ hT) hbound

#print axioms exists_summable_charges_of_lintegral_bound
#print axioms exists_contact_summable_charges

end PositiveQMetric.S14
