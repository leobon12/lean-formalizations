import LBMHigherDim.ConeLBM.CovPalm.Good
import LBMHigherDim.Spectral.Density
import LBMHigherDim.PCAF.Revuz2.Local
import GMCTilings.Rerooting.PathMeasure

/-!
# The Stieltjes measure of a two-sided clock (blueprint L6, Proposition L6.14 (c); Lemma L3.4 (b))

For a good clock `F = F_{ν,w}` (`IsGoodClock ν w`):

* `map_volume_invR`: the image of Lebesgue measure under `F⁻¹` (the Stieltjes measure `dF`) is the clock measure of the
  branch `w⁺` plus the reflection of the clock measure of the branch `w⁻` (the branches' clocks are GMCTilings' `clock`,
  hence `pcafClock`, on `Λ`);
* `lintegral_invR_eq`: `∫ f(F⁻¹ U) dU = ∫ f dF^{w⁺} + ∫ f(−·) dF^{w⁻}`;
* `map_volume_invR_smul`: `d(cF) = c dF`;
* `ae_clockMeasure_logDensity` (**Lemma L3.4 (b)**, measure form): `dF^{φ_β 1_{≠0} µ}_t = φ_β(B_t) 1_{B_t ≠ 0} dF^µ_t`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings GMCTilings.Rerooting BouRabeeGwynne ParameterizedWalk
open HigherDimLFPP (Rd)

variable {d : ℕ}

theorem preimage_neg_Ioc (a b : ℝ) : Neg.neg ⁻¹' Ioc a b = Ico (-b) (-a) := by
  ext x
  simp only [mem_preimage, mem_Ioc, mem_Ico]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

section Branch

variable {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {w : PathR d}

theorem clockMeasure_Ioc_posR (hg : IsGoodClock ν w) (s t : ℝ) :
    clockMeasure (pcafClock ν (posR w)) (Ioc s t) = ENNReal.ofReal (clkR ν w (max t 0) - clkR ν w (max s 0)) := by
  have hp := hg.clockExists_pos
  rw [PCAF.clockMeasure_Ioc (PCAF.monotone_pcafClock _) (PCAF.ClockExists.continuous_pcafClock hp)
    (PCAF.ClockExists.pcafClock_ne_top hp)]
  have hP : ∀ t, PCAF.pathReal (pcafClock ν (posR w)) t = clkR ν w (max t 0) := by
    intro t
    rw [PCAF.pathReal, ← PCAF.coe_clock_eq_pcafClock hp, ENNReal.coe_toReal, hg.clock_pos, Real.coe_toNNReal']
  rw [hP, hP]

theorem clockMeasure_Ioc_negR (hg : IsGoodClock ν w) (s t : ℝ) :
    clockMeasure (pcafClock ν (negR w)) (Ioc s t) =
      ENNReal.ofReal (clkR ν w (-max s 0) - clkR ν w (-max t 0)) := by
  have hn := hg.clockExists_neg
  rw [PCAF.clockMeasure_Ioc (PCAF.monotone_pcafClock _) (PCAF.ClockExists.continuous_pcafClock hn)
    (PCAF.ClockExists.pcafClock_ne_top hn)]
  have hN : ∀ t, PCAF.pathReal (pcafClock ν (negR w)) t = -clkR ν w (-max t 0) := by
    intro t
    rw [PCAF.pathReal, ← PCAF.coe_clock_eq_pcafClock hn, ENNReal.coe_toReal, hg.clock_neg, Real.coe_toNNReal']
  rw [hN, hN]
  congr 1
  ring

/-- **The Stieltjes measure `dF` of a good two-sided clock, by branches.** -/
theorem map_volume_invR (hg : IsGoodClock ν w) :
    (volume : Measure ℝ).map (invR ν w) =
      clockMeasure (pcafClock ν (posR w)) + (clockMeasure (pcafClock ν (negR w))).map Neg.neg := by
  have hn := hg.clockExists_neg
  have hinv : Measurable (invR ν w) := hg.continuous_invR.measurable
  have F0 : clkR ν w 0 = 0 := hg.clkR_zero
  have hmono := hg.strictMono.monotone
  refine Measure.ext_of_Ioc' _ _ (fun a b _ => ?_) (fun a b hab => ?_)
  · rw [Measure.map_apply hinv measurableSet_Ioc]
    exact (volume_invR_preimage hg a b).trans_ne ENNReal.ofReal_ne_top
  · rw [Measure.map_apply hinv measurableSet_Ioc, Measure.add_apply, Measure.map_apply measurable_neg measurableSet_Ioc,
      preimage_neg_Ioc,
      measure_congr (Ico_ae_eq_Ioc' (PCAF.clockMeasure_singleton hn _) (PCAF.clockMeasure_singleton hn _)),
      clockMeasure_Ioc_posR hg, clockMeasure_Ioc_negR hg]
    show volume {U | invR ν w U ∈ Ioc a b} = _
    rw [volume_invR_preimage hg]
    rcases le_or_gt 0 a with ha | ha
    · have e1 : max b 0 = b := max_eq_left (by linarith)
      have e2 : max a 0 = a := max_eq_left ha
      have e3 : max (-a) 0 = 0 := max_eq_right (by linarith)
      have e4 : max (-b) 0 = 0 := max_eq_right (by linarith)
      rw [e1, e2, e3, e4, sub_self, ENNReal.ofReal_zero, add_zero]
    · rcases le_or_gt b 0 with hb | hb
      · have e1 : max b 0 = 0 := max_eq_right hb
        have e2 : max a 0 = 0 := max_eq_right ha.le
        have e3 : max (-a) 0 = -a := max_eq_left (by linarith)
        have e4 : max (-b) 0 = -b := max_eq_left (by linarith)
        rw [e1, e2, e3, e4, sub_self, ENNReal.ofReal_zero, zero_add, neg_neg, neg_neg]
      · have e1 : max b 0 = b := max_eq_left hb.le
        have e2 : max a 0 = 0 := max_eq_right ha.le
        have e3 : max (-a) 0 = -a := max_eq_left (by linarith)
        have e4 : max (-b) 0 = 0 := max_eq_right (by linarith)
        rw [e1, e2, e3, e4, neg_neg, neg_zero, F0, sub_zero,
          ← ENNReal.ofReal_add (by linarith [hmono hb.le, F0]) (by linarith [hmono ha.le, F0])]
        congr 1
        ring

/-- `∫ f(F⁻¹ U) dU = ∫ f dF^{w⁺} + ∫ f(−·) dF^{w⁻}`. -/
theorem lintegral_invR_eq (hg : IsGoodClock ν w) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ U, f (invR ν w U) = ∫⁻ s, f s ∂clockMeasure (pcafClock ν (posR w)) +
      ∫⁻ s, f (-s) ∂clockMeasure (pcafClock ν (negR w)) := by
  have hinv : Measurable (invR ν w) := hg.continuous_invR.measurable
  rw [← lintegral_map hf hinv, map_volume_invR hg, lintegral_add_measure, lintegral_map hf measurable_neg]

/-- `d(cF) = c dF`. -/
theorem map_volume_invR_smul (hg : IsGoodClock ν w) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤) :
    (volume : Measure ℝ).map (invR (c • ν) w) = c • (volume : Measure ℝ).map (invR ν w) := by
  have := isLocallyFiniteMeasure_smul_of_ne_top (ν := ν) hct
  obtain ⟨hg', hclk⟩ := isGoodClock_smul hg hc0 hct
  have hinv : Measurable (invR ν w) := hg.continuous_invR.measurable
  have hinv' : Measurable (invR (c • ν) w) := hg'.continuous_invR.measurable
  have hmono := hg.strictMono.monotone
  refine Measure.ext_of_Ioc' _ _ (fun a b _ => ?_) (fun a b hab => ?_)
  · rw [Measure.map_apply hinv' measurableSet_Ioc]
    exact (volume_invR_preimage hg' a b).trans_ne ENNReal.ofReal_ne_top
  · rw [Measure.map_apply hinv' measurableSet_Ioc, Measure.smul_apply, Measure.map_apply hinv measurableSet_Ioc,
      smul_eq_mul]
    show volume {U | invR (c • ν) w U ∈ Ioc a b} = c * volume {U | invR ν w U ∈ Ioc a b}
    rw [volume_invR_preimage hg', volume_invR_preimage hg, hclk, ← mul_sub,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hct]

end Branch

theorem Ioc_sdiff_Iic_zero (a c : ℝ) : Ioc a c \ Iic 0 = Ioc (max a 0) (max c 0) := by
  ext x
  simp only [Set.mem_sdiff, mem_Ioc, mem_Iic, not_le, max_lt_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, h3⟩, le_max_of_le_left h2⟩
  · rintro ⟨⟨h1, h3⟩, h2⟩
    refine ⟨⟨h1, ?_⟩, h3⟩
    rcases le_total c 0 with hc | hc
    · rw [max_eq_right hc] at h2; linarith
    · rwa [max_eq_left hc] at h2

/-- **Lemma L3.4 (b)** (blueprint L3), measure form: for `µ, φ_β 1_{≠0} µ ∈ 𝒦_pb`, `P_x`-a.s.
`dF^{φ_β 1_{≠0} µ} = φ_β(B_·) 1_{B_· ≠ 0} dF^µ` (from `ae_pcafClock_logDensity`). -/
theorem ae_clockMeasure_logDensity (hd : 2 ≤ d) {μ : Measure (Euc d)} (hμ : IsKatoPB μ) (α β : ℝ)
    (hν : IsKatoPB (μ.withDensity (logDensity α β))) (x : Euc d) :
    ∀ᵐ b ∂(bm x), clockMeasure (pcafClock (μ.withDensity (logDensity α β)) b) =
      (clockMeasure (pcafClock μ b)).withDensity fun s => logDensity α β (b s.toNNReal) := by
  have := hμ.1
  have := hν.1
  have hc1 := PCAF.ae_clockExists hd (bmMarkovPlus d) (bmOccupation hd) (greenBallFacts hd) hμ x
  have hc2 := PCAF.ae_clockExists hd (bmMarkovPlus d) (bmOccupation hd) (greenBallFacts hd) hν x
  filter_upwards [hc1, hc2, ae_pcafClock_logDensity hd hμ α β hν x] with b h1 h2 h3
  set ν := μ.withDensity (logDensity α β) with hνdef
  set ρ : ℝ → ℝ≥0∞ := fun s => logDensity α β (b s.toNNReal) with hρdef
  have hL : clockMeasure (pcafClock ν b) (Iic 0) = 0 := PCAF.clockMeasure_Iic_zero h2
  have hR : ((clockMeasure (pcafClock μ b)).withDensity ρ) (Iic 0) = 0 :=
    withDensity_absolutelyContinuous _ _ (PCAF.clockMeasure_Iic_zero h1)
  have key : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      clockMeasure (pcafClock ν b) (Ioc s t) = ((clockMeasure (pcafClock μ b)).withDensity ρ) (Ioc s t) := by
    intro s t hs hst
    rw [PCAF.clockMeasure_Ioc_eq_sub h2 hst, h3, h3, withDensity_apply _ measurableSet_Ioc,
      Real.coe_toNNReal _ (hs.trans hst), Real.coe_toNNReal _ hs]
    have hsplit : Ioc (0 : ℝ) t = Ioc 0 s ∪ Ioc s t := (Ioc_union_Ioc_eq_Ioc hs hst).symm
    rw [hsplit, lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
    refine ENNReal.add_sub_cancel_left ?_
    have h4 := h3 s.toNNReal
    rw [Real.coe_toNNReal _ hs] at h4
    rw [← h4]
    exact PCAF.ClockExists.pcafClock_ne_top h2 _
  refine Measure.ext_of_Ioc' _ _ (fun a c hac => ?_) (fun a c hac => ?_)
  · rw [PCAF.clockMeasure_Ioc_eq_sub h2 hac.le]
    exact ENNReal.sub_ne_top (PCAF.ClockExists.pcafClock_ne_top h2 _)
  · rw [← measure_sdiff_null hL, ← measure_sdiff_null hR, Ioc_sdiff_Iic_zero]
    exact key _ _ (le_max_right _ _) (max_le_max hac.le le_rfl)

end LBMHigherDim
