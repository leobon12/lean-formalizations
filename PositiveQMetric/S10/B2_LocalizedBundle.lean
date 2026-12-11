import PositiveQMetric.S10.B2_Vanishing0
import PositiveQMetric.S10.B2_Endpoint
import PositiveQMetric.S10.OrderedLemma101
import PositiveQMetric.S10.BridgedXferFinal

/-!
# The corrected localized bundle of SV-10.4, and I05, I06, `XferS11Inputs` from (9.8) alone

Packet PR-SV-10-B2 (round 2, redirected).

* `S10yConvBernsteinInputs p` (**named input**, producer §9 / PR-SV-09): Proposition 9.3 / (9.8)
  for the convolution objective, for every admissible realization and parameters, on every
  deterministic menu family with target radius `≤ C_W 2^{-m}` and interval length `≥ c_I 2^{-m}`
  (`S10b2ConvBernsteinFamilies`, the conclusion form of `s09_conv_networkBernsteinInput_split`).
* `S10yLocalizedInputs p`: the **corrected** form of `S10xLocalizedInputs p`. Two changes:
  1. the slack threshold `η₀` is chosen **after** the slope `α` and tolerance `ε` (Lemma 5.4's
     admissible slack is `s10b2Eta0 ξ α Q (ε/2)`, it depends on both);
  2. the level `p₀` carries §5's smallness at the shell radius `R` (`θ ≤ 1`, `3^d θ ≤ 1/2`,
     `p₀ ≤ θ^{N₅(R)}`), without which Lemma 5.4 is not available.
  `S10B2LocalizedInput` itself is unchanged: its centers already lie in the sup-norm cubes
  `cbox(0, δ/2)`, `cbox(e₁, δ/2)`, and `C_W ≤ 1` is achieved by the depth-shifted menus.
* `s10y_localizedInputs`: `S10yLocalizedInputs p` from `S10yConvBernsteinInputs p`
  (Lemma 10.2 / SV-10.4 and §5's Lemmas 5.3–5.4 at the slab geometry, `B2_LocalizedActual.lean`).
* `s10y_vanishingInputs`: B2's `S10B2VanishingInputs p` from `S10yLocalizedInputs p`
  (`R = 2^{k₁}` from PR-SV-10's `s10o_depth_exists`, SV-10.3 from
  `s10o_contactCrossingInput_actual`, SV-10.6 from `s10b2_vanishingInput_of_localized0`).
* `s10y_i05Section10Input`, `s10y_i05_holds`, `s10y_i06Section10Input`, `s10y_i06_holds`,
  `s10y_xferS11Inputs`: the restated consumers, with (9.8) the only §10-local input.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces S07 S11

/-- **Proposition 9.3 / (9.8) for the convolution objective on deterministic menu families**
(named input; producer §9, SV-09.23, PR-SV-09's `s09_conv_networkBernsteinInput_split`). -/
def S10yConvBernsteinInputs (p : Parameters) : Prop :=
  letI : NeZero p.d := ⟨by have := p.dimension; omega⟩
  0 < Q p → ∀ (K : NoiseKernel p.d) (R : ℕ), 0 < R →
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex p.d → Ω → ℝ},
    IsWhiteNoise P W → ∀ (Fd : Ω → Distribution p.d) (Hs : ℝ≥0 → Space p.d → Ω → ℝ),
      IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd → ∀ hH : (∀ k, IsSharpVersion P W K k (Hs k)),
      ∀ pm p₀ : ℝ, 0 < pm → pm < 1 / 8 → 8 * pm * p.ξ.1 < Q p → 0 < p₀ → p₀ ≤ 1 / 2 →
      ∀ η : ℝ, 0 < η → ∀ α : ℝ, max 0 (Q p - 1 / p.ξ.1) < α → α < Q p →
        S10b2ConvBernsteinFamilies P p.ξ.1 α (srcH Hs (fun k => (hH k).continuous))
          (srcX p.ρ Fd) (s10b2A P p.ρ Fd p.ξ.1 pm) (s10b2C P p.ρ Fd p.ξ.1 (Q p) η R p₀)

/-- **The localized inputs of SV-10.4 / SV-10.6, corrected** (`η₀` after `(α, ε)`; §5's
smallness at `R`). See the module docstring. -/
def S10yLocalizedInputs (p : Parameters) : Prop :=
  letI : NeZero p.d := ⟨by have := p.dimension; omega⟩
  0 < Q p → ∀ (K : NoiseKernel p.d) (R : ℕ), 0 < R →
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex p.d → Ω → ℝ},
    IsWhiteNoise P W → ∀ (Fd : Ω → Distribution p.d) (Hs : ℝ≥0 → Space p.d → Ω → ℝ),
      IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd → ∀ hH : (∀ k, IsSharpVersion P W K k (Hs k)),
      ∀ pm p₀ : ℝ, 0 < pm → pm < 1 / 8 → 8 * pm * p.ξ.1 < Q p → 0 < p₀ → p₀ ≤ 1 / 2 →
      ∀ (RK Rρ : ℝ) (θ : ℝ≥0∞), (∀ v, RK ≤ ‖v‖ → K.1 v = 0) → 0 ≤ RK → 0 ≤ Rρ →
        tsupport p.ρ.1 ⊆ Metric.closedBall 0 Rρ → θ ≤ 1 → (3 : ℝ≥0∞) ^ p.d * θ ≤ 2⁻¹ →
        ENNReal.ofReal p₀ ≤ θ ^ s10b2N5 p.d R RK Rρ →
      ∀ α ε : ℝ, max 0 (Q p - 1 / p.ξ.1) < α → α < Q p → 0 < ε →
        ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ → ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
          S10B2LocalizedInput P p.ξ.1 α ε δ (srcH Hs (fun k => (hH k).continuous))
            (srcX p.ρ Fd) (s10b2C P p.ρ Fd p.ξ.1 (Q p) η R p₀)
            (recordRatio (s10b2A P p.ρ Fd p.ξ.1 pm) (s10b2C P p.ρ Fd p.ξ.1 (Q p) η R p₀))

/-- **SV-10.4 / Lemma 10.2 with §5's Lemmas 5.3–5.4 at the slab geometry, for the actual
fields: the corrected localized inputs from (9.8) alone.** -/
theorem s10y_localizedInputs (p : Parameters) (hb : S10yConvBernsteinInputs p) :
    S10yLocalizedInputs p := by
  have hNZ : NeZero p.d := ⟨by have := p.dimension; omega⟩
  intro hQ K R hR Ω _ P W hW Fd Hs hF hH pm p₀ hpm hpm8 hpmQ hp₀ hp₀2 RK Rρ θ hK hRK hRρ hρ
    hθ1 hθ hsmall α ε hα hαQ hε
  have hP := hW.isProbabilityMeasure
  have hξ : 0 < p.ξ.1 := p.ξ.2
  have hQa : annularQ K p.ξ.1 = Q p := s10b2_annularQIdentification p K hQ
  have hβ₀ : 0 < 1 + p.ξ.1 * α - p.ξ.1 * Q p := by
    have h1 : Q p - 1 / p.ξ.1 < α := (le_max_right _ _).trans_lt hα
    have h2 : p.ξ.1 * (Q p - 1 / p.ξ.1) < p.ξ.1 * α := mul_lt_mul_of_pos_left h1 hξ
    have h3 : p.ξ.1 * (Q p - 1 / p.ξ.1) = p.ξ.1 * Q p - 1 := by field_simp
    linarith
  refine ⟨s10b2Eta0 p.ξ.1 α (Q p) (ε / 2), s10b2Eta0_pos hξ hβ₀ (by positivity),
    fun η hη hle δ hδ hδ1 => ?_⟩
  have h := s10b2_localized_actual p.dimension hW K hH hF p.ρ hK hRK hRρ hρ hξ hR hp₀
    (by linarith) hθ1 hθ hsmall (α := α) (ε := ε) (by rw [hQa]; exact hα) hε
    (s10b2A P p.ρ Fd p.ξ.1 pm) hη (by rw [hQa]; exact hle) hδ hδ1
    (by rw [hQa]; exact hb hQ K R hR hW Fd Hs hF hH pm p₀ hpm hpm8 hpmQ hp₀ hp₀2 η hη α hα hαQ)
  rwa [hQa] at h

/-- **B2's SV-10.6 output `S10B2VanishingInputs p` from the corrected localized inputs**
(shell radius `R = 2^{k₁}` fixed by the supports, then `p₀` small: F1 repaired in the paper's
order, PR-SV-10's `s10o_*`). -/
theorem s10y_vanishingInputs (p : Parameters) (hloc : S10yLocalizedInputs p) :
    S10B2VanishingInputs p := by
  have hNZ : NeZero p.d := ⟨by have := p.dimension; omega⟩
  intro hQ _hexp K
  obtain ⟨RK, hRK, hK⟩ := s10b2_kernel_radius K
  obtain ⟨Rρ, hRρ, hρ⟩ := s10b2_mollifier_radius p.ρ
  obtain ⟨k₁, hk₁⟩ := s10o_depth_exists p.d RK (Rρ + 1)
  obtain ⟨hgeo, hmN, hm1⟩ := hk₁ k₁ le_rfl
  refine ⟨2 ^ k₁, by positivity, fun {Ω} _ {P} {W} hW Fd hF => ?_⟩
  have hP := hW.isProbabilityMeasure
  choose Hs hHs using fun k : ℝ≥0 => exists_sharpVersion hW K k
  have hξ : 0 < p.ξ.1 := p.ξ.2
  have hQa : annularQ K p.ξ.1 = Q p := s10b2_annularQIdentification p K hQ
  -- the moment order
  set pm : ℝ := min (1 / 16) (Q p / (16 * p.ξ.1)) with hpm
  have hpm0 : 0 < pm := lt_min (by norm_num) (by positivity)
  have hpm8 : pm < 1 / 8 := (min_le_left _ _).trans_lt (by norm_num)
  have hpmQ : 8 * pm * p.ξ.1 < Q p := by
    have h1 : pm ≤ Q p / (16 * p.ξ.1) := min_le_right _ _
    have h2 : 8 * pm * p.ξ.1 ≤ 8 * (Q p / (16 * p.ξ.1)) * p.ξ.1 := by gcongr
    have h3 : 8 * (Q p / (16 * p.ξ.1)) * p.ξ.1 = Q p / 2 := by field_simp; ring
    linarith
  -- the label parameter `θ = (2·3^d)⁻¹` and the level `p₀`
  set θr : ℝ := 1 / (2 * (3 : ℝ) ^ p.d) with hθr
  have hθr0 : 0 < θr := by positivity
  have hθr1 : θr ≤ 1 := by
    rw [hθr, div_le_one (by positivity)]
    have : (1 : ℝ) ≤ (3 : ℝ) ^ p.d := one_le_pow₀ (by norm_num)
    linarith
  set θ : ℝ≥0∞ := ENNReal.ofReal θr with hθ
  set N7 := s10b2N7 p.d (2 ^ k₁) RK Rρ
  set N5 := s10b2N5 p.d (2 ^ k₁) RK Rρ
  set p₀ : ℝ := min (min (s10oPbar p.d (s10oN0 p.d RK (Rρ + 1)) k₁) (1 / 2))
    (min (θr ^ N7 / (7 : ℝ) ^ p.d) (θr ^ N5)) with hp₀
  have hp₀0 : 0 < p₀ := lt_min (lt_min (s10oPbar_pos _ _ _) (by norm_num))
    (lt_min (by positivity) (by positivity))
  have hp₀b : p₀ ≤ s10oPbar p.d (s10oN0 p.d RK (Rρ + 1)) k₁ :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hp₀2 : p₀ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hp₀7 : p₀ ≤ θr ^ N7 / (7 : ℝ) ^ p.d := (min_le_right _ _).trans (min_le_left _ _)
  have hp₀5 : p₀ ≤ θr ^ N5 := (min_le_right _ _).trans (min_le_right _ _)
  have hθ1 : θ ≤ 1 := ENNReal.ofReal_le_one.mpr hθr1
  have hθ3 : (3 : ℝ≥0∞) ^ p.d * θ ≤ 2⁻¹ := by
    rw [hθ, ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    rw [show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
        one_div]]
    apply ENNReal.ofReal_le_ofReal
    rw [hθr]; field_simp; norm_num
  have hs7 : (7 : ℝ≥0∞) ^ p.d * ENNReal.ofReal p₀ ≤ θ ^ N7 := by
    rw [hθ, ← ENNReal.ofReal_pow hθr0.le, ← ENNReal.ofReal_ofNat 7,
      ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h7 : (0 : ℝ) < (7 : ℝ) ^ p.d := by positivity
    have := mul_le_mul_of_nonneg_left hp₀7 h7.le
    rwa [mul_div_cancel₀ _ h7.ne'] at this
  have hs5 : ENNReal.ofReal p₀ ≤ θ ^ N5 := by
    rw [hθ, ← ENNReal.ofReal_pow hθr0.le]
    exact ENNReal.ofReal_le_ofReal hp₀5
  -- SV-10.3 at `R` (F1 repaired)
  have hcross : S10B2ContactCrossingInput P p.ρ Fd p.ξ.1 (2 ^ k₁) p₀ :=
    s10o_contactCrossingInput_actual hW K hF p.ρ hK hRK hRρ hρ hξ k₁ hgeo hmN hm1 p₀ hp₀0
      hp₀b (2 ^ k₁) le_rfl
  -- the localized inputs at the fixed slope and tolerance of SV-10.6's proof
  have hQ' : 0 < annularQ K p.ξ.1 := by rw [hQa]; exact hQ
  obtain ⟨hα0, hαQ⟩ := s10b2Alpha0_mem hQ hξ
  obtain ⟨η₀, hη₀, hloc'⟩ := hloc hQ K (2 ^ k₁) (by positivity) hW Fd Hs hF hHs pm p₀ hpm0 hpm8
    hpmQ hp₀0 hp₀2 RK Rρ θ hK hRK hRρ hρ hθ1 hθ3 hs5 (s10b2Alpha0 (Q p) p.ξ.1)
    (s10b2Eps0 (Q p)) hα0 hαQ (s10b2Eps0_pos hQ)
  refine ⟨pm, hpm0, hpm8, hpmQ, RK, Rρ, p₀, θ, hK, hRK, hRρ, hρ, hp₀0, hp₀2, hθ1, hθ3, hs7, hs5,
    η₀, hη₀, fun η hη hle => ?_⟩
  have hv := s10b2_vanishingInput_of_localized0 p.dimension hW K hF p.ρ hHs hK hRK hRρ hρ hξ hQ'
    hη hpm0 hpm8 (by rw [hQa]; exact hpmQ) (by positivity) hp₀0 (by linarith) hθ1 hs7 hθ3 hcross
    (fun δ hδ hδ1 => by
      rw [hQa]
      exact hloc' η hη hle δ hδ hδ1)
  rwa [hQa] at hv

/-! ### The consumers, with (9.8) the only §10-local input -/

/-- **IF-05's `I05Section10Input` from (9.8) alone.** -/
theorem s10y_i05Section10Input (p : Parameters) (hb : S10yConvBernsteinInputs p) :
    I05Section10Input p :=
  s10b2_i05Section10Input_final p (s10y_vanishingInputs p (s10y_localizedInputs p hb))

/-- **I05 (bounded comparison, pinned) from (9.8) alone.** -/
theorem s10y_i05_holds (p : Parameters) (hQ : 0 < Q p) (exponent : ExponentStatement p)
    (hb : S10yConvBernsteinInputs p) : BoundedComparisonStatement p :=
  s10b2_i05_holds_final p hQ exponent (s10y_vanishingInputs p (s10y_localizedInputs p hb))

/-- **IF-06's `I06Section10Input` from (9.8) alone** (SV-10.12 included, through
`s10b2_i06Section10Input_noEnd`). -/
theorem s10y_i06Section10Input (p : Parameters) (hb : S10yConvBernsteinInputs p) :
    I06Section10Input p :=
  s10b2_i06Section10Input_noEnd p
    (s10b2_inputs_of_vanishing p (s10y_vanishingInputs p (s10y_localizedInputs p hb)))

/-- **I06 (Theorem 11.1 items 1–3, pinned) from (9.8) alone.** -/
theorem s10y_i06_holds (p : Parameters) (hQ : 0 < Q p) (hb : S10yConvBernsteinInputs p) :
    QuantitativeOutputStatement p :=
  s10b2_i06_holds_noEnd p hQ
    (s10b2_inputs_of_vanishing p (s10y_vanishingInputs p (s10y_localizedInputs p hb)))

/-- **XFER-1's `XferS11Inputs p` from (9.8) and S11's `I2`, `I8`** (PR-SV-10's
`s10x_xferS11Inputs_of_vanishing`, with the vanishing output proved here). -/
theorem s10y_xferS11Inputs (p : Parameters) (hQ : 0 < Q p) (hb : S10yConvBernsteinInputs p)
    (hI2 : ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales → Nonempty (S11Prop112 p ε))
    (hI8 : ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales → Nonempty (S11Prop82 p ε)) :
    XferS11Inputs p :=
  s10x_xferS11Inputs_of_vanishing p hQ (s10y_vanishingInputs p (s10y_localizedInputs p hb))
    hI2 hI8

end PositiveQMetric

#print axioms PositiveQMetric.s10y_localizedInputs
#print axioms PositiveQMetric.s10y_vanishingInputs
#print axioms PositiveQMetric.s10y_i05Section10Input
#print axioms PositiveQMetric.s10y_i05_holds
#print axioms PositiveQMetric.s10y_i06Section10Input
#print axioms PositiveQMetric.s10y_i06_holds
#print axioms PositiveQMetric.s10y_xferS11Inputs
