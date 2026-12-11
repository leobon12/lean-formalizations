import PositiveQMetric.S14.BridgedR1
import PositiveQMetric.S14.BridgedInverse

/-!
# The strong competitor's inverse annulus crossings on the source model (PR-SV-14, round 7)

R1 (`i15_R1_of_src`) asks, for a strong competitor `D`, for the field `hinv` of
`PowerPairSrcMoments`: `DInverseCrossingInput` for the pin-free version `ruleVerPF D` on F-0's
source model `srcP`, with unit `r^{ξQ} e^{ξ (srcH)_r(z)}` (the pre-pinned field `srcH`).

* `srcStrong_lemma13_2` — §13's Lemma 13.2 (`S13.lemma13_2`) run on the explicit source field
  `srcField = srcH − (srcH)₁(0)` with its explicit fine versions / smooth corrections (all of
  §13.1's generic source lemmas), no input.
* `annulusCross_scaleR` — a constant factor comes out of the annulus crossing.
* `hinv_strong` — the field `hinv` for every strong rule: a.s. `ruleVerPF D = e^{ξπ}·toFin D(h)`
  (`ruleVer_ae_of_balls` with §13's bounded balls), `(srcH)_r(z) = h_r(z) + π`, the pin factor
  `e^{ξπ}` cancels, and SV13_15 (`a = 1`, `b = 2`, `p = 1`) bounds the rest.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric.S14

open S11 Bridges Interfaces Assembly Classical

variable {p : Parameters}

/-- **Lemma 13.2 on the explicit source field** (§13.1's source construction, no input). -/
theorem srcStrong_lemma13_2 [NeZero p.d] {D : Rule p} (hD : Strong p D) :
    S13.SV13_11Input srcP (fun ω => D (srcField p.d ω)) (srcField p.d) ∧
    (∀ a b : ℝ, 0 < a → a < b → S13.SV13_15Input srcP D (srcField p.d)
      (S13.srcFine (S11.srcH p.d) (srcY p.d) (fun b ω => srcY_continuous p.d b ω))
      p.ξ.1 (Q p) a b) ∧
    S13.SV13_16Input srcP (fun ω => D (srcField p.d ω)) := by
  have hd2 : 2 ≤ p.d := by have := p.dimension; omega
  exact S13.lemma13_2 p D hD.2.1 hD.1 hD.2.2 srcP (srcW p.d) (srcW_spec p.d) (srcKernel p.d)
    (srcField p.d)
    (S13.srcField_isNormalizedLGF hd2 (srcW_spec p.d) (srcKernel p.d)
      (S11.srcH_measurable p.d) (S11.srcH_pairing p.d))
    _ (fun s => S13.srcFine_isFineVersion (srcW_spec p.d) (srcKernel p.d)
      (S11.srcH_measurable p.d) (S11.srcH_pairing p.d) (fun b ω => srcY_continuous p.d b ω)
      (srcY_measurable p.d) (srcY_ae p.d) s)
    _ (S13.srcDecomposition (S11.srcH_measurable p.d) (fun b ω => srcY_continuous p.d b ω)
      (srcY_measurable p.d))
    (S13.srcCorr_gaussianInput hd2 (srcW_spec p.d) (srcKernel p.d) (S11.srcH_measurable p.d)
      (S11.srcH_pairing p.d) (fun b ω => srcY_continuous p.d b ω) (srcY_measurable p.d)
      (srcY_ae p.d))
    (S13.srcCorr_momentInput hd2 (srcW_spec p.d) (srcKernel p.d) (S11.srcH_measurable p.d)
      (S11.srcH_pairing p.d) (fun b ω => srcY_continuous p.d b ω) (srcY_measurable p.d)
      (srcY_ae p.d))

/-- A constant factor comes out of the annulus crossing. -/
theorem annulusCross_scaleR {d : ℕ} (M : LSCMetric (Fin d → ℝ)) {l : ℝ} (hl : 0 < l)
    (z : Fin d → ℝ) (r : ℝ) :
    annulusCross (M.scaleR hl).toExtMetric z r =
      ENNReal.ofReal l * annulusCross M.toExtMetric z r := by
  have h0 : ENNReal.ofReal l ≠ 0 := (ENNReal.ofReal_pos.2 hl).ne'
  simp only [annulusCross, ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
  rfl

/-- **R1's field `hinv` for every strong rule** (Lemma 13.2's inverse crossing moments, the pin
factor cancelled). -/
theorem hinv_strong [NeZero p.d] {D : Rule p} (hD : Strong p D) :
    DInverseCrossingInput srcP (ruleVerPF D)
      (fun z r ω => i15PowerProfile p r * Real.exp (p.ξ.1 *
        HigherDimLQGMetric.sphereAvg (S11.srcH p.d ω) r (coordEquiv p.d z))) := by
  have hd2 : 2 ≤ p.d := by have := p.dimension; omega
  obtain ⟨-, h15, -⟩ := srcStrong_lemma13_2 hD
  obtain ⟨C, hC, hmom⟩ := (h15 1 2 one_pos one_lt_two).1 1 one_pos
  have hs := isWholeSpaceLGF_of_smoothPinned_realization (srcW_spec p.d) (srcKernel p.d)
    (S11.srcH_measurable p.d) (S11.srcH_pairing p.d)
  have hver := ruleVer_ae_of_balls (ballsAE_of_strong hD)
  have hfm : Measurable (srcField p.d) := srcField_measurable p.d
  refine ⟨C, hC, fun z r hr => ?_⟩
  set z' := coordEquiv p.d z with hz'
  set g : SrcΩ → ℝ≥0∞ := fun ω =>
    ENNReal.ofReal (S13.crossingUnit p.ξ.1 (Q p) (srcField p.d ω) ⟨r, hr⟩ z') /
      S13.cross (D (srcField p.d ω)).toExtMetric z' r (2 * r) with hg
  have heq : (fun ω => ENNReal.ofReal (i15PowerProfile p r * Real.exp (p.ξ.1 *
        HigherDimLQGMetric.sphereAvg (S11.srcH p.d ω) r z')) /
        annulusCross (ruleVerPF D ω).toExtMetric z r) =ᵐ[srcP] g := by
    filter_upwards [hver, hs.ae_exists_tendsto_sphereAvgSeq hd2 hr z'] with ω hv ⟨a, ha⟩
    have hsa : HigherDimLQGMetric.sphereAvg (srcField p.d ω) r z' =
        HigherDimLQGMetric.sphereAvg (S11.srcH p.d ω) r z' + -S13.srcPin (S11.srcH p.d) ω :=
      HigherDimLQGMetric.sphereAvg_addConst_of_tendsto (by omega) ha _
    have hc0 : ENNReal.ofReal (pinFactor p (S11.srcH p.d) ω) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (pinFactor_pos p (S11.srcH p.d) ω)).ne'
    have hunit0 : 0 ≤ S13.crossingUnit p.ξ.1 (Q p) (srcField p.d ω) ⟨r, hr⟩ z' :=
      mul_nonneg (Real.rpow_nonneg hr.le _) (Real.exp_pos _).le
    have hsplit : i15PowerProfile p r * Real.exp (p.ξ.1 *
        HigherDimLQGMetric.sphereAvg (S11.srcH p.d ω) r z') =
        S13.crossingUnit p.ξ.1 (Q p) (srcField p.d ω) ⟨r, hr⟩ z' *
          pinFactor p (S11.srcH p.d) ω := by
      rw [S13.crossingUnit, hsa, pinFactor, mul_assoc, ← Real.exp_add]
      simp only [i15PowerProfile, S13.srcPin]
      ring_nf
    show ENNReal.ofReal _ / annulusCross ((ruleVer D ω).scaleR _).toExtMetric z r = g ω
    rw [annulusCross_scaleR, hv, annulusCross_toFin _ z hr, hsplit, ENNReal.ofReal_mul hunit0,
      mul_comm (ENNReal.ofReal (pinFactor p (S11.srcH p.d) ω)),
      ENNReal.mul_div_mul_right _ _ hc0 ENNReal.ofReal_ne_top]
  have hcross : Measurable (fun ω => S13.cross (D (srcField p.d ω)).toExtMetric z' r (2 * r)) :=
    (S13.measurable_cross_rule p D hD.2.1.borel _ r (2 * r)).comp hfm
  have hunit : Measurable (fun ω => ENNReal.ofReal (r ^ (p.ξ.1 * Q p) *
      Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg (srcField p.d ω) r z'))) :=
    ENNReal.measurable_ofReal.comp (MinkowskiContent.Moments.measurable_sNorm hfm p.ξ.1 (Q p) r _)
  refine ⟨(hunit.div hcross).aemeasurable.congr heq.symm, ?_⟩
  have h1 := hmom ⟨r, hr⟩ z'
  simp only [one_mul, ENNReal.rpow_one] at h1
  exact (lintegral_congr_ae heq).trans_le h1

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.srcStrong_lemma13_2
#print axioms PositiveQMetric.S14.annulusCross_scaleR
#print axioms PositiveQMetric.S14.hinv_strong
