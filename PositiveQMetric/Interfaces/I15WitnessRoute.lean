import PositiveQMetric.Interfaces.I15Inputs
import PositiveQMetric.S21.UniformWitness
import PositiveQMetric.Interfaces.I15Dilation

/-!
# I15: the landed route to Lemma 13.44 (SV-21.5)

Reduction of `I15UniformWitnessInput` (Lemma 13.44, paper p. 95,
text lines 4993–5007, at the macro radius `1`) through PR-SV-21's landed
`s21_uniform_capped_density` (good-time version of SV-18.5) and the radius
comparison `i15_capped_prob_le_one` (`I15Dilation.lean`, exact covariance; proved).
The remaining hypotheses are: Lemma 2.9's label concentration
(`S18LocalLabelConcentrationInput`, other section: E-24 applied to the Lemma 13.29
labels), SV-21.3's good-time span envelope (`S21GoodTimeSpanEnvelope`), and SV-21.4's
buffered witness at center `0` (`hbuf`; landed at center `N e₁` as
`s21_optimal_constant_and_buffered_witnesses`; recentred in `I15Translation.lean`,
whose `i15UniformWitness_of_labels_envelope` is what `i15_holds` uses). This replaces the radius-invariance hypothesis of
`s21_uniform_capped_witness_probability`, which is not used.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.Interfaces

open Assembly

theorem i15UnitAt_nonneg (p : Parameters) (r : ℝ) (z : Space p.d) (h : Distribution p.d) :
    0 ≤ i15UnitAt p r z h := by
  unfold i15UnitAt
  split_ifs with hr
  · exact mul_nonneg (Real.rpow_nonneg hr.le _) (Real.exp_pos _).le
  · exact le_rfl

theorem i15UnitAt_zero (p : Parameters) {r : ℝ} (hr : 0 < r) (h : Distribution p.d) :
    i15UnitAt p r 0 h = i15Unit p r h := by
  simp only [i15UnitAt, i15Unit, hr, ite_true]

theorem i15_cappedSet_unitAt (p : Parameters) (Ecan Dcomp : Rule p) {r : ℝ} (hr : 0 < r)
    (c AH : ℝ) :
    {g | CappedWitness (i15Metric Dcomp g) (i15Metric Ecan g) 0 r c (i15UnitAt p r 0 g) AH} =
      {g | CappedWitness (i15Metric Dcomp g) (i15Metric Ecan g) 0 r c (i15Unit p r g) AH} := by
  ext g
  simp only [mem_ofPred_eq, i15UnitAt_zero p hr]

/-- **Lemma 13.44 (SV-21.5) from the landed PR-SV-21 route**, at the macro radius
`1`. At an optimal constant `C`, the good-time density argument of SV-21.5
(`s21_uniform_capped_density`) gives, for each `c ∈ [C/2, C)`, a level `64^j` whose
capped-witness probability is at least `p_*`; the radius comparison
`i15_capped_prob_le_one` (exact covariance, proved) moves it to radius `1`. The
remaining hypotheses are Lemma 2.9's label input, SV-21.3's good-time envelope and
a positive-probability buffered witness centred at `0` for each threshold
`C - γ(c)/128` (SV-21.4 recentred). -/
theorem i15UniformWitness_of_goodTime (p : Parameters) (Ecan Dcomp : Rule p)
    (hE : Strong p Ecan) (hD : Strong p Dcomp)
    {C aH AH pStar : ℝ} (hopt : I15OptimalConstant p Ecan Dcomp C)
    (haH : 0 < aH) (hAH2 : 2 * aH ≤ AH) (hp : 0 < pStar)
    (hlabel : S18LocalLabelConcentrationInput (i15Law p) (i15Metric Dcomp) (i15Metric Ecan)
      (i15UnitAt p) C aH AH pStar)
    (hspan : S21GoodTimeSpanEnvelope (i15Law p) (i15Metric Dcomp) (i15Metric Ecan)
      (i15UnitAt p) C AH)
    (hbuf : ∀ c : ℝ, C / 2 ≤ c → c < C → ∃ q aBuf ABuf ρBuf ρEnd R : ℝ,
      0 < q ∧ 0 < aBuf ∧ 0 < ABuf ∧ 0 < ρBuf ∧ 0 < ρEnd ∧ 0 < R ∧
      ENNReal.ofReal q ≤ S18BufferedProbability (i15Law p) (i15Metric Dcomp) (i15Metric Ecan)
        (fun R g => i15UnitAt p R 0 g) (C - (C - c) * aH / AH / 128) aBuf ABuf ρBuf ρEnd R) :
    I15UniformWitnessInput p Ecan Dcomp C := by
  obtain ⟨hC, hcomp, -⟩ := hopt
  have hdens := s21_uniform_capped_density (i15Law p) (i15Metric Dcomp) (i15Metric Ecan)
    (i15UnitAt p) hC haH hAH2 (i15UnitAt_nonneg p) hcomp hlabel hspan
  refine ⟨aH, AH, pStar, haH, hAH2, hp, fun c hc1 hc2 => ?_⟩
  obtain ⟨ρ, hρ, hρp⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ENNReal.ofReal pStar ≤ i15Law p
      {g | CappedWitness (i15Metric Dcomp g) (i15Metric Ecan g) 0 ρ c (i15Unit p ρ g) AH} := by
    obtain ⟨q, aBuf, ABuf, ρBuf, ρEnd, R, hq, haBuf, hABuf, hρBuf, hρEnd, hR, hbufR⟩ :=
      hbuf c hc1 hc2
    obtain ⟨ε₀, hε₀, hd⟩ := hdens c hc1 hc2 q aBuf ABuf ρBuf ρEnd hq haBuf hABuf hρBuf hρEnd
    set ε := min (ε₀ / 2) ((64 : ℝ) ^ (-(0 + 1 : ℝ)) / 2) with hεdef
    have hεpos : 0 < ε := lt_min (by linarith) (by positivity)
    have hεε₀ : ε < ε₀ := (min_le_left _ _).trans_lt (by linarith)
    have hε64 : ε < (64 : ℝ) ^ (-(0 + 1 : ℝ)) :=
      (min_le_right _ _).trans_lt (by
        have : (0 : ℝ) < (64 : ℝ) ^ (-(0 + 1 : ℝ)) := by positivity
        linarith)
    have hε1 : ε < 1 / 64 := by
      have : (64 : ℝ) ^ (-(0 + 1 : ℝ)) = 1 / 64 := by
        rw [show (-(0 + 1 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]; norm_num
      rw [this] at hε64; exact hε64
    have hDens := hd R hR hbufR ε ⟨hεpos, hεε₀⟩
    have hWlong := scaleWin_long (R := R) (N := 0) hεpos hε1 hR hε64
    have hpos : 0 < ({j ∈ HigherDimLQGMetric.scaleWin ε R |
        j ∈ S18CappedGoodLevels (i15Law p) (i15Metric Dcomp) (i15Metric Ecan)
          (fun R g => i15UnitAt p R 0 g) AH pStar c} : Set ℤ).ncard := by
      unfold S18ScaleDensity at hDens
      have h : (0 : ℝ) < (({j ∈ HigherDimLQGMetric.scaleWin ε R |
          j ∈ S18CappedGoodLevels (i15Law p) (i15Metric Dcomp) (i15Metric Ecan)
            (fun R g => i15UnitAt p R 0 g) AH pStar c} : Set ℤ).ncard : ℝ) := by
        linarith
      exact_mod_cast h
    obtain ⟨j, -, hjG⟩ := Set.nonempty_of_ncard_ne_zero hpos.ne'
    have hjr : (0 : ℝ) < (64 : ℝ) ^ j := zpow_pos (by norm_num) _
    refine ⟨(64 : ℝ) ^ j, hjr, ?_⟩
    rw [← i15_cappedSet_unitAt p Ecan Dcomp hjr]
    exact hjG
  exact hρp.trans (i15_capped_prob_le_one p Ecan Dcomp hE hD hρ c AH)

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i15UnitAt_nonneg
#print axioms PositiveQMetric.Interfaces.i15_cappedSet_unitAt
#print axioms PositiveQMetric.Interfaces.i15UniformWitness_of_goodTime
