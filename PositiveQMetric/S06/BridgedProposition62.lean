import PositiveQMetric.S06.BridgedContacts
import PositiveQMetric.S06.BridgedAttachment
import PositiveQMetric.S04.PointExponent
import PositiveQMetric.S04.Similarity
import PositiveQMetric.S04.CutoffQuantiles
import PositiveQMetric.S04.PointEnvelope

/-!
# Proposition 6.2 with the landed producers (sharp model)

SV-06.16 (Proposition 6.2, paper p. 27, text lines 1438–1476) for the actual sharp field,
with the §6 inputs of `s06_crossingExponent_eq_upperPointExponent_sharp` produced by the
landed §§2–5 results:

| §6 input | produced by |
|---|---|
| Lemma 2.7, Lemma 2.5 inputs | E-22 / E-21 (`SharpLemma27`) |
| `S05TargetMenuInput`, `S05MenuSeparationInput`, `S05CheapArmsInput` | §5 Lemma 5.4 (`BridgedArms`) |
| `S05ContactCrossingInput` | §5 low crossing quantile at contacts (`BridgedContacts`) |
| `S05CrossingEnvelopeExponentInput`, `S05ContactSequenceInput` | §5 Lemma 5.1 (`BridgedContacts`) |
| `S05AttachmentInput` | §5 Lemma 5.5, point/band laws discharged (`BridgedAttachment`) |
| `AnnularQuantileRateInput` (Prop. 4.4) | §4 `annulusQuantile_annularQ_limit` (here) |
| `PointQuantileSlowChangeInput` (Lemma 4.2) | §4 `sharp_point_quantile_short_shift` (here) |
| `S04ExponentOrderInput` (`Qa ≤ Qp`) | §4 `annularQ_le_upperPointQ` (I03 form, here) |
| `FiniteCutoffDistanceInput` (SV-04.1) | §4 (`BridgedArms`) |

Remaining hypotheses of `s06_proposition62_bridged` (each a named result of another packet):
`S02CoordinateRealizationInput` (F-0), the point-moment growth (Lemma 4.5) and raw chain (4.12)
of §4 with the tube oscillation (2.14) of §2 (inputs of Lemma 5.5 / Lemma 5.1), the upper
point rate (Lemma 4.1/(4.3), discharged in the I03 form), and Lemma 5.4 in the source form
(`S05Lemma54SourceInput`: PR-SV-05-B's `lemma54_sharp`, or PR-SV-05's
`lemma54_cheap_arms_averaged_barrier` with its §2 inputs, `s06_lemma54Source_of_lemma54`).

`s06_annularPointExponentInput` proves I03's `S06AnnularPointExponentInput` from three
Parameters-level inputs (`S02SharpCoordinateRealizationInput`, `S04S05SharpAttachmentInput`,
`S05SharpLemma54Input`).
-/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory Filter Topology
open HigherDimLFPP HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

section SharpAdapters

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω]

/-- Sharp versions at integer cutoffs form a library dyadic realization. -/
theorem s06_isDyadicRealization {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) (H : ℕ → Ω → C(Space d, ℝ))
    (hsharp : ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (fun x ω => H k ω x)) :
    IsDyadicRealization K.1 P W (fun n x ω => H n ω x) where
  whiteNoise := hW
  band n := by
    have h := hsharp n
    simp only [IsSharpVersion, dyadicScale, NNReal.coe_natCast,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast] at h
    rw [inv_pow]
    exact h

/-- **Proposition 4.4 for the low wide-shell quantile of the sharp field** (landed S04). -/
theorem s06_annularRate_sharp (hd : 3 ≤ d) {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) (H : ℕ → Ω → C(Space d, ℝ))
    (hsharp : ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (fun x ω => H k ω x))
    {xi : ℝ} (hxi : 0 < xi) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) :
    AnnularQuantileRateInput (lowCrossingQuantile P H xi p₀ 1) (1 - xi * annularQ K xi) := by
  have h := annulusQuantile_annularQ_limit hd K hxi (r := ((1 : ℕ) : ℝ)) (by norm_num)
    (0 : Space d) hp₀ hp₁ (s06_isDyadicRealization hW K H hsharp)
  refine h.congr fun n => ?_
  rw [div_div, mul_comm]
  rfl

/-- **Lemma 4.2 for the sharp reference quantile** (landed S04). -/
theorem s06_slowChange_sharp (hd : 3 ≤ d) {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) (H : ℕ → Ω → C(Space d, ℝ))
    (hsharp : ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (fun x ω => H k ω x))
    {xi : ℝ} (hxi : 0 < xi) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    PointQuantileSlowChangeInput (s06_sharpReference P xi H q) := by
  have : NeZero d := ⟨by omega⟩
  have hcube : HigherDimLFPP.cube d ⊆ cbox (0 : Space d) 2 := by
    rw [HigherDimLFPP.DGZ.cube_eq_obox]
    exact HigherDimLFPP.DGZ.obox_subset_cbox 0 2
  obtain ⟨C, hC, h⟩ := sharp_point_quantile_short_shift K
    (HigherDimLQGMetric.DGZ.isCompact_cbox (0 : Space d) 2) hcube
    (Ne.symm (HigherDimLFPP.e₁_ne_zero (by omega))) (HigherDimLFPP.pcwJoined_cube d) hxi hq0 hq1
  refine ⟨C, hC, fun j n hjn => ?_⟩
  have := h hW (fun n x ω => H n ω x) hsharp j n hjn
  simpa only [s06_sharpReference, lfppDistance_eq_lfppDistOn] using this

theorem s06_sharpReference_pos (hd : 3 ≤ d) {P : Measure Ω} [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} {K : NoiseKernel d} (H : ℕ → Ω → C(Space d, ℝ))
    (hsharp : ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (fun x ω => H k ω x))
    (xi : ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    0 < s06_sharpReference P xi H q n := by
  apply HigherDimLFPP.Conc.lowerQuantile_map_pos
    ((hsharp n).measurable_lfppDistance xi).aemeasurable
    (Eventually.of_forall fun ω => lfppDistance_pos (by omega) (H n ω).continuous)
    (ENNReal.ofReal_pos.mpr hq0) (ENNReal.ofReal_lt_one.mpr hq1)

end SharpAdapters

/-- The near-diagonal neighbourhoods of the working cube stay in the ambient cube. -/
theorem s06_ball_subset_ambient {d : ℕ} :
    ∃ m₁ : ℕ, ∀ m, m₁ ≤ m → ∀ z ∈ cbox (0 : Space d) (5 / 2),
      Metric.closedBall z (12 * d * (2 : ℝ) ^ (-(m : ℝ))) ⊆ obox (0 : Space d) 3 := by
  have hlim : Tendsto (fun m : ℕ => 12 * (d : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ < 1)
    have h2 := h.const_mul (12 * (d : ℝ))
    rw [mul_zero] at h2
    refine h2.congr fun m => ?_
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
  obtain ⟨m₁, hm₁⟩ := (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists_forall_of_atTop
  refine ⟨m₁, fun m hm z hz x hx k => ?_⟩
  have h1 := hm₁ m hm
  have h2 := hz k
  have h3 := HigherDimLFPP.DGZ.abs_apply_le_norm (x - z) k
  rw [PiLp.sub_apply] at h3
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  simp only [PiLp.zero_apply, sub_zero] at h2 ⊢
  rw [abs_le] at h2
  rw [abs_lt]
  have h4 := abs_le.mp (h3.trans hx)
  constructor <;> linarith [h4.1, h4.2]

/-- The ambient cube is bounded by `3d` in norm. -/
theorem s06_obox_norm_le {d : ℕ} : ∀ z ∈ obox (0 : Space d) 3, ‖z‖ ≤ 3 * d := by
  intro z hz
  have hbox : z ∈ HigherDimLFPP.Osc.box (0 : Space d) 3 :=
    fun k => (HigherDimLFPP.DGZ.obox_subset_cbox 0 3 hz) k
  have := s06_norm_sub_le_of_box (by norm_num) hbox
  rw [sub_zero] at this
  linarith

set_option maxHeartbeats 1000000 in
/-- **Proposition 6.2 for the actual sharp field (bridged).** With `Qa = annularQ K ξ` (§4) and
the reference quantile `bₙ` of (4.2) at a level `q`, `Qp > 0`, `Qa ≤ Qp` and the upper point rate
(4.3) give `Qa = Qp`, conditional only on the remaining named inputs listed in the module
docstring. -/
theorem s06_proposition62_bridged {d : ℕ} (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (H : ℕ → Ω → C(Space d, ℝ))
    (hsharp : ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (fun x ω => H k ω x))
    (qk : ℕ → C(Space d, WhiteNoiseIndex d))
    (hreal : S02CoordinateRealizationInput P W K qk H H)
    {ξ Qp q : ℝ} (hξ : 0 < ξ) (hQp : 0 < Qp) (hq0 : 0 < q) (hq1 : q < 1)
    (hQaQp : S04ExponentOrderInput (annularQ K ξ) Qp)
    (hupper : UpperPointRateInput (s06_sharpReference P ξ H q) (1 - ξ * Qp))
    (hmom : ∃ A : ℕ → ℝ, (∀ n, 0 < A n) ∧
      (∃ pm qm : ℝ, 0 < pm ∧ qm < 1 ∧
        PointMomentGrowthInput (s06_sharpReference P ξ H q) A (1 - ξ * Qp) pm qm) ∧
      ∃ S : ℕ → Ω → Space d → Space d → ℝ,
        RawChainInput P (fun n ω x y => (weightedDistanceIn ξ (H n ω) (obox (0 : Space d) 3) x y).toReal)
          (fun e n => pointMomentEnvelope A (1 - ξ * Qp) e n) S (s06Near (12 * d)) ξ Qp ∧
        TubeOscillationInput P (fun k x ω => H k ω x) S (s06Near (12 * d)))
    (hsrc : ∃ p₀ : ℝ, 0 < p₀ ∧ p₀ < 1 ∧ ∀ alpha : ℝ, 0 ≤ alpha →
      0 < 1 + ξ * alpha - ξ * annularQ K ξ → ∀ eps : ℝ, 0 < eps →
      ∀ l : Fin d × Bool × Bool, S05Lemma54SourceInput P H (fun k x ω => H k ω x) ξ
        (annularQ K ξ) p₀ 1 2 l.1 (s06SlabLo l.2.1 l.2.2) (s06SlabHi l.2.1 l.2.2) alpha
        (3 / 2) eps) :
    annularQ K ξ = Qp := by
  have hPprob : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hd0 : 0 < d := by omega
  have hHm (k : ℕ) : Measurable (H k) :=
    ContinuousMap.measurable_iff_eval.mpr (fun x => (hsharp k).measurable x)
  set Qa := annularQ K ξ with hQa
  -- the barrier slope (5.8)
  set alpha : ℝ := (max 0 (Qa - 1 / ξ) + Qp) / 2 with halpha
  have hmax : max 0 (Qa - 1 / ξ) < Qp := by
    rcases max_choice 0 (Qa - 1 / ξ) with h | h <;> rw [h]
    · exact hQp
    · have : 0 < 1 / ξ := by positivity
      have := hQaQp; unfold S04ExponentOrderInput at this; linarith
  have hα0 : 0 < alpha := by
    rw [halpha]; have := le_max_left 0 (Qa - 1 / ξ); linarith
  have hαQ : alpha < Qp := by rw [halpha]; linarith
  have hβ : 0 < 1 + ξ * alpha - ξ * Qa := by
    have h1 : Qa - 1 / ξ < alpha := by
      rw [halpha]; have := le_max_right 0 (Qa - 1 / ξ); linarith
    have h2 := mul_lt_mul_of_pos_left h1 hξ
    rw [mul_sub, mul_one_div_cancel hξ.ne'] at h2
    linarith
  obtain ⟨p₀, hp₀, hp₁, hsrcα⟩ := hsrc
  obtain ⟨A, hA, ⟨pm, qm, hpm, hqm, hmoment⟩, S, hchain, htube⟩ := hmom
  have hR : (0 : ℝ) < 3 * d := by have : (0 : ℝ) < d := by exact_mod_cast hd0
                                  positivity
  refine s06_crossingExponent_eq_upperPointExponent_sharp (by omega) P hW K H hsharp qk hreal
    (obox (0 : Space d) 3) (cbox (0 : Space d) (5 / 2)) (HigherDimLFPP.DGZ.isOpen_obox 0 3)
    hR s06_obox_norm_le (α := alpha) hξ hQp hq0 hq1 hQaQp ?_
  intro ε ε₁ hε hε₁ hε₁2
  obtain ⟨σ, N, Amenu, eta0, heta0, hmenu, hsepm, hcheap⟩ :=
    s06_cheapArms_of_source hd0 P H (hsrcα alpha hα0.le hβ ε hε)
  obtain ⟨etaP0, hetaP0, hatt⟩ := s06_attachment_of_S05 hW K H hsharp
    (fun e n => (pointMomentEnvelope_pos A _ e hA n).le) hξ hα0 hαQ hε₁
    (obox (0 : Space d) 3) (cbox (0 : Space d) (5 / 2)) (HigherDimLFPP.DGZ.convex_obox 0 3)
    s06_ball_subset_ambient hchain htube
  have hc : ∀ n, 0 < lowCrossingQuantile P H ξ p₀ 1 n :=
    fun n => lowCrossingQuantile_pos hd0 P H hHm ξ hp₀ hp₁ one_pos n
  have hrate := s06_annularRate_sharp hd hW K H hsharp hξ hp₀ hp₁
  obtain ⟨Nc, hcont, hseq⟩ := s06_contactSequence_of_S05 hc
    (s06_sharpReference_pos hd H hsharp ξ hq0 hq1) hA heta0 hetaP0 hpm hqm hrate hupper
    (s06_slowChange_sharp hd hW K H hsharp hξ hq0 hq1) hmoment
  refine ⟨fun n => crossingEnvelope (lowCrossingQuantile P H ξ p₀ 1) (1 - ξ * Qa - eta0) n,
    fun n => pointMomentEnvelope A (1 - ξ * Qp) etaP0 n, Nc, s06Menu σ N, s06Crosses, Amenu,
    12 * d, 1 / (100 * d), 0, fun n => crossingEnvelope_pos hc _ n,
    fun n => pointMomentEnvelope_pos A _ _ hA n, by positivity, by positivity,
    s06_crossingEnvelopeExponent_of_rate hc heta0 hrate, hseq,
    s06_contactCrossing_of_quantile hd0 P H hHm ξ hp₀ hp₁ _ Nc hcont, hmenu, hsepm,
    hcheap eta0 heta0 le_rfl, hatt etaP0 hetaP0 le_rfl⟩

end PositiveQMetric

#print axioms PositiveQMetric.s06_proposition62_bridged
