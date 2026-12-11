import PositiveQMetric.S05.B_SharpAssembly2
import PositiveQMetric.S05.Contacts
import PositiveQMetric.S04.CutoffQuantiles
import PositiveQMetric.S04.PointExponent
import PositiveQMetric.S04.B_17Quantile

/-!
# Lemma 5.1 (one contact subsequence) for the actual sharp field (second prover)

SV-05.3, Lemma 5.1 and (5.4), paper text lines 1196–1222, for the actual sharp model
(`X_n = H_n`, the shared `pointQuantile` `b_n` at a level `q ∈ (0,1)`, the low wide-shell
quantile `c_n` of SV-05.1 at level `p₀`). The first prover's
`exists_joint_contact_subsequence` takes four numerical inputs; here:

* `AnnularQuantileRateInput` (Prop. 4.4) — `annularQuantileRate_sharp` (S04);
* `UpperPointRateInput` (Lemma 4.1, (4.3)) — S04's `sharp_point_quantile_tendsto` (the
  sharp point quantiles even have a full exponent limit), with `χ_p = 1 - ξ Q_p`,
  `Q_p = (1 + γ_p)/ξ`, `γ_p = upperPointExponent` (§3's literal limsup);
* `PointQuantileSlowChangeInput` (Lemma 4.2, (4.6)) — S04's
  `sharp_point_quantile_short_shift`;
* `PointMomentGrowthInput` (Lemma 4.5) — from S04's `s04_pointQuantile_le_momentMaximum`
  and the bound of SV-04.15 itself, `SV04PointMomentsInput` ((4.10)), which is the one
  input left (the open item of PR-SV-04).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω]

/-- **`PointQuantileSlowChangeInput` for the sharp field** (Lemma 4.2, S04). -/
theorem pointQuantileSlowChange_sharp (hd : 3 ≤ d) {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {xi : ℝ} (hxi : 0 < xi) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    PointQuantileSlowChangeInput (pointQuantile P (sharpX hH) xi q) := by
  have : NeZero d := ⟨by omega⟩
  have hcube : HigherDimLFPP.cube d ⊆ cbox (0 : Space d) 2 := by
    rw [HigherDimLFPP.DGZ.cube_eq_obox]
    exact HigherDimLFPP.DGZ.obox_subset_cbox 0 2
  obtain ⟨C, hC, h⟩ := sharp_point_quantile_short_shift K
    (HigherDimLQGMetric.DGZ.isCompact_cbox (0 : Space d) 2) hcube
    (Ne.symm (HigherDimLFPP.e₁_ne_zero (by omega))) (HigherDimLFPP.pcwJoined_cube d) hxi hq0 hq1
  exact ⟨C, hC, fun j n hjn => h hW (fun n x ω => sharpX hH n ω x) (sharpX_isSharpVersion hH)
    j n hjn⟩

/-- **`UpperPointRateInput` for the sharp field** (Lemma 4.1 and (4.3), S04), with
`χ_p = -γ_p`, `γ_p = upperPointExponent`. -/
theorem upperPointRate_sharp (hd : 3 ≤ d) {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {xi : ℝ} (hxi : 0 < xi) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    UpperPointRateInput (pointQuantile P (sharpX hH) xi q)
      (-upperPointExponent P (sharpX hH) xi q) := by
  obtain ⟨γ, hγ⟩ := sharp_point_quantile_tendsto hd K hxi
  obtain ⟨hb, -⟩ := hγ hq0 hq1 (isDyadicRealization_sharp hW K hH)
  have hf : Tendsto (fun n : ℕ => Real.log (pointQuantile P (sharpX hH) xi q n) /
      ((n : ℝ) * Real.log 2)) atTop (𝓝 γ) := by
    refine hb.congr fun n => ?_
    rw [div_div, mul_comm]
    rfl
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hf).exists_norm_le
    exact ⟨C, fun n => by simpa only [Real.norm_eq_abs] using hC _ ⟨n, rfl⟩⟩
  · rw [neg_neg, upperPointExponent]
    congr 1
    funext n
    rw [div_div, mul_comm]

/-- **`PointMomentGrowthInput` for the sharp field**, from SV-04.15's (4.10). -/
theorem pointMomentGrowth_sharp (hd : 3 ≤ d) {P : Measure Ω} [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} {K : NoiseKernel d}
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {xi Q : ℝ} (G : Finset (Space d × Space d × Set (Space d))) (hG : G.Nonempty)
    (href : (0, HigherDimLFPP.e₁ d, HigherDimLFPP.cube d) ∈ G)
    (hmom : SV04PointMomentsInput P xi Q (sharpX hH) G)
    {p : ℝ} (hp : 0 < p) (hpQ : p < 2 * Q / xi) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    PointMomentGrowthInput (pointQuantile P (sharpX hH) xi q)
      (s04PointMomentMaximum P xi (sharpX hH) p G hG) (1 - xi * Q) p q := by
  refine ⟨fun n => ?_, fun δ hδ => ?_⟩
  · have h := s04_pointQuantile_le_momentMaximum hd P xi Q (sharpX hH) (measurable_sharpX hH)
      G hG href hmom hp hpQ hq0 hq1 n
    have hpos : 0 < (1 - q) ^ (1 / p) := Real.rpow_pos_of_pos (by linarith) _
    calc (1 - q) ^ (1 / p) * pointQuantile P (sharpX hH) xi q n
        ≤ (1 - q) ^ (1 / p) * (((1 - q) ^ (1 / p))⁻¹ *
            s04PointMomentMaximum P xi (sharpX hH) p G hG n) :=
          mul_le_mul_of_nonneg_left h hpos.le
      _ = s04PointMomentMaximum P xi (sharpX hH) p G hG n := by
          rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  · obtain ⟨C, hC, hbound⟩ := hmom p hp hpQ δ hδ
    refine ⟨C, hC, fun n => ?_⟩
    unfold s04PointMomentMaximum
    refine Finset.sup'_le hG _ fun g hg => ?_
    refine (hbound n g hg).2.trans (le_of_eq ?_)
    congr 2
    ring

/-- **SV-05.3 (Lemma 5.1, (5.4)) for the actual sharp field.** One strictly increasing
contact sequence along which `C_N = c_N` and both point envelopes have exponent `-χ_p`.
Only input: S04's `SV04PointMomentsInput` ((4.10)) at `Q_p = (1 + γ_p)/ξ`. -/
theorem exists_joint_contact_subsequence_sharp (hd : 3 ≤ d) {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {xi : ℝ} (hxi : 0 < xi) {R : ℕ} (hR : 0 < R) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (G : Finset (Space d × Space d × Set (Space d))) (hG : G.Nonempty)
    (href : (0, HigherDimLFPP.e₁ d, HigherDimLFPP.cube d) ∈ G)
    (hmom : SV04PointMomentsInput P xi
      ((1 + upperPointExponent P (sharpX hH) xi q) / xi) (sharpX hH) G)
    {p : ℝ} (hp : 0 < p)
    (hpQ : p < 2 * ((1 + upperPointExponent P (sharpX hH) xi q) / xi) / xi)
    {eta etaP : ℝ} (heta : 0 < eta) (hetaP : 0 < etaP) :
    ∃ N : ℕ → ℕ, StrictMono N ∧
      (∀ a, crossingEnvelope (lowCrossingQuantile P (sharpX hH) xi p₀ R)
          ((1 - xi * annularQ K xi) - eta) (N a) =
        lowCrossingQuantile P (sharpX hH) xi p₀ R (N a)) ∧
      Tendsto (fun a => Real.log (pointQuantile P (sharpX hH) xi q (N a)) /
          ((N a : ℝ) * Real.log 2)) atTop
        (𝓝 (upperPointExponent P (sharpX hH) xi q)) ∧
      Tendsto (fun a => Real.log (pointMomentEnvelope
          (s04PointMomentMaximum P xi (sharpX hH) p G hG)
          (-upperPointExponent P (sharpX hH) xi q) etaP (N a)) /
          ((N a : ℝ) * Real.log 2)) atTop
        (𝓝 (upperPointExponent P (sharpX hH) xi q)) := by
  have hd0 : 0 < d := by omega
  set γ := upperPointExponent P (sharpX hH) xi q with hγ
  have hχ : 1 - xi * ((1 + γ) / xi) = -γ := by field_simp; ring
  have hc : ∀ n, 0 < lowCrossingQuantile P (sharpX hH) xi p₀ R n :=
    fun n => lowCrossingQuantile_pos hd0 P (sharpX hH) (measurable_sharpX hH) xi hp₀ hp₁ hR n
  have hb : ∀ n, 0 < pointQuantile P (sharpX hH) xi q n :=
    point_quantile_pos hd P (sharpX hH) (measurable_sharpX hH) xi q hq0 hq1
  have hmg := pointMomentGrowth_sharp hd hH G hG href hmom hp hpQ hq0 hq1
  rw [hχ] at hmg
  have hA : ∀ n, 0 < s04PointMomentMaximum P xi (sharpX hH) p G hG n := by
    intro n
    have h1 := hmg.1 n
    have hpos : 0 < (1 - q) ^ (1 / p) := Real.rpow_pos_of_pos (by linarith) _
    have := mul_pos hpos (hb n)
    linarith
  have h := exists_joint_contact_subsequence hc hb hA heta hetaP hp hq1
    (annularQuantileRate_sharp hd hW K hH hxi hR hp₀ hp₁)
    (upperPointRate_sharp hd hW K hH hxi hq0 hq1)
    (pointQuantileSlowChange_sharp hd hW K hH hxi hq0 hq1) hmg
  simpa only [neg_neg] using h

end PositiveQMetric

#print axioms PositiveQMetric.pointQuantileSlowChange_sharp
#print axioms PositiveQMetric.upperPointRate_sharp
#print axioms PositiveQMetric.pointMomentGrowth_sharp
#print axioms PositiveQMetric.exists_joint_contact_subsequence_sharp
