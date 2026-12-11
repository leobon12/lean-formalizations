import LBMHigherDim.Brownian.BridgeDensity
import LBMHigherDim.Brownian.Green
import LBMHigherDim.PCAF.Inputs

/-!
# Discharge of the PCAF block's named input `PCAFBMFacts d` (block BM)

The PCAF block (packet LBM-PCAF, `LBMHigherDim/PCAF/Inputs.lean`) takes the Brownian facts it uses as the named input
`PCAFBMFacts d`. They are proved here from the block BM, for every `d ≥ 2`:

* `bmMarkovPlus`: the Markov property at a fixed time for `𝓕⁺_t`-measurable weights (`lintegral_bm_strongMarkov` at `τ ≡ t`);
* `bmOccupation`: Lemma L2.6(d) (`lintegral_occupation_greenBall`);
* `greenBallFacts`: Lemma L2.6(a)–(c);
* `bmScaling`: `bm_map_scalePath`; `bmReversal`: Lemma L2.11 (`lintegral_bm_revPath`);
* `pcafBMFacts`: the conjunction.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

theorem bmMarkovPlus (d : ℕ) : BMMarkovPlus d := by
  intro x t g hg Φ hΦ
  have hτ : IsStoppingTime (pathFiltPlus d) (fun _ : BrownianPath d => ((t : ℝ≥0) : ℝ≥0∞)) :=
    isStoppingTime_const (pathFiltPlus d) t
  have hhist : Measurable[hτ.measurableSpace] g := fun B hB => measurableSet_const_stoppingTime hτ (hg hB)
  have hG : Measurable fun p : ℝ≥0∞ × BrownianPath d => p.1 * Φ p.2 := measurable_fst.mul (hΦ.comp measurable_snd)
  have h := lintegral_bm_strongMarkov x hτ hhist hG
  have huniv : {ω : BrownianPath d | ((t : ℝ≥0) : ℝ≥0∞) < ⊤} = Set.univ := by
    ext ω; simp
  simp only [huniv, Measure.restrict_univ, ENNReal.toNNReal_coe] at h
  rw [h]
  refine lintegral_congr fun ω => ?_
  rw [lintegral_const_mul _ hΦ]

theorem bmOccupation (hd : 2 ≤ d) : BMOccupation d := by
  intro R hR x hx f hf
  rw [← lintegral_occupation_greenBall hd hR hx hf]
  refine lintegral_congr fun ω => ?_
  unfold occupationIntegral
  refine setLIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  by_cases h : ENNReal.ofReal s < exitBall R ω
  · have h' : s ∈ {t : ℝ | (t.toNNReal : ℝ≥0∞) < pathExitTime (Metric.ball (0 : Euc d) R) ω} := h
    simp only [h, ↓reduceIte]
    rw [indicator_of_mem h']
  · have h' : s ∉ {t : ℝ | (t.toNNReal : ℝ≥0∞) < pathExitTime (Metric.ball (0 : Euc d) R) ω} := h
    simp only [h, ↓reduceIte]
    rw [indicator_of_notMem h']

theorem greenBallFacts (hd : 2 ≤ d) : GreenBallFacts d := by
  intro R hR
  refine ⟨⟨fun x y hxy => ?_, continuousOn_greenBall hd hR⟩, ?_, ?_⟩
  · by_cases h : x ∈ Metric.ball (0 : Euc d) R ∧ y ∈ Metric.ball (0 : Euc d) R
    · rw [greenBall_of_mem h.1 h.2 hxy]
      exact ENNReal.ofReal_ne_top
    · rw [greenBall_of_not_mem h]
      exact ENNReal.zero_ne_top
  · obtain ⟨C, -, hC⟩ := exists_greenBall_le hd hR
    exact ⟨C, hC⟩
  · obtain ⟨L, -, hL⟩ := exists_abs_greenBall_sub_le hd hR
    refine ⟨L, fun δ hδ _ x y y' hseg => ?_⟩
    have h := hL δ hδ x y y' hseg
    rwa [Real.rpow_neg hδ.le, Real.rpow_natCast]

theorem bmScaling (d : ℕ) : BMScaling d := fun z x _ hc => bm_map_scalePath z x hc

theorem bmReversal (d : ℕ) : BMReversal d := by
  intro T Ψ hΨ
  have hrev : PCAF.revPath (d := d) T = revPath T := rfl
  have hstop : PCAF.stopPath (d := d) T = stopPath T := rfl
  rw [hrev, hstop]
  exact lintegral_bm_revPath T hΨ

/-- **The named input `PCAFBMFacts d` of the PCAF block holds for every `d ≥ 2`.** -/
theorem pcafBMFacts (hd : 2 ≤ d) : PCAFBMFacts d :=
  ⟨bmMarkovPlus d, bmOccupation hd, greenBallFacts hd, bmScaling d, bmReversal d⟩

end LBMHigherDim
