import PositiveQMetric.S09.R7AsmCube
import PositiveQMetric.S10.B2_LocalizedActual
import PositiveQMetric.Interfaces.I06Close
import PositiveQMetric.Interfaces.I05Close
import PositiveQMetric.Interfaces.I04CloseConv
import PositiveQMetric.Interfaces.I03Close
import PositiveQMetric.Interfaces.I02Reference
import PositiveQMetric.Interfaces.I01Normalizer

/-!
# Round 7: what §10 consumes from field 1, from the corrected field 1

Every consumer of `S10yConvBernsteinInputs p` (I05, I06, `XferS11Inputs(A)`, hence fields
`cappedOccupation`, `cappedSpan` and `UniformEstimates`) uses it only through
`s10y_vanishingInputs p (s10y_localizedInputs p hb) : S10B2VanishingInputs p`, and that proof
applies (9.8) only on §10's menu families (cube ambient, targets in `[-3/2,3/2]^d`, `1/4`-separated:
`s09_menu_geometry`), at a level `p₀` with §§5, 7's smallness and at slacks `η ≤ η₀` (`η₀` chosen
after `α`). So the corrected field 1 suffices:

* `r7_localized_actual_cube`: copy of `s10b2_localized_actual` with (9.8) on cube-geometry families;
* `S10yLocalizedInputsCube p`: `S10yLocalizedInputs p` with §7's smallness `7^d p₀ ≤ θ^{N₇}` added;
* `r7_localizedInputs_cube`: it from `S09ConvBernsteinInputsCube p` (`η₀` also `≤ (1+ξα−ξQ)/6`);
* `r7_vanishingInputs_cube`: copy of `s10y_vanishingInputs` (whose `p₀` already has both smallnesses);
* `s09_vanishingInputs_holds`: **`S10B2VanishingInputs p` unconditionally**, and the consumers
  `s09_i05Section10Input_holds`, `s09_i06Section10Input_holds`, `s09_uniformEstimates_holds`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (cbox obox latPt)
open scoped ENNReal NNReal

namespace PositiveQMetric

section Actual

variable {d : ℕ}

/-- Copy of `s10b2_localized_actual` with (9.8) only on families with the cube geometry. -/
theorem r7_localized_actual_cube [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    {ξ : ℝ} (hξ : 0 < ξ) {R : ℕ} (hR : 0 < R) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {θ : ℝ≥0∞} (hθ1 : θ ≤ 1) (hθ : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹)
    (hsmall5 : ENNReal.ofReal p₀ ≤ θ ^ s10b2N5 d R RK Rρ)
    {α ε : ℝ} (hα : max 0 (annularQ K ξ - 1 / ξ) < α) (hε : 0 < ε)
    (A : ℕ → ℝ) {η δ : ℝ} (hη : 0 < η) (hηle : η ≤ s10b2Eta0 ξ α (annularQ K ξ) (ε / 2))
    (hδ : 0 < δ) (hδ1 : δ < 1 / 2)
    (hbern : ∀ (CW cI : ℝ) (InFamily : ℕ → NetworkGeometry d → Prop), 0 ≤ CW → 0 < cI →
      (∀ m T, InFamily m T → T.ambient = HigherDimLFPP.cube d ∧
        (∀ i, T.target i ⊆ cbox (0 : Space d) (3 / 2)) ∧
        (∀ x ∈ T.target 0, ∀ y ∈ T.target 1, ∃ j, 1 / 4 ≤ |x j - y j|) ∧
        (∀ i, ∀ x ∈ T.target i, ‖x - T.center i‖ ≤ CW * (2 : ℝ) ^ (-(m : ℝ))) ∧
        (∀ i, cI * (2 : ℝ) ^ (-(m : ℝ)) ≤ T.right i - T.left i)) →
      S10B2NetworkBernsteinInput P ξ α (srcH Hs (fun k => (hH k).continuous)) (srcX ρ Fd)
        (s10b2Scale (s10b2C P ρ Fd ξ (annularQ K ξ) η R p₀))
        (recordRatio A (s10b2C P ρ Fd ξ (annularQ K ξ) η R p₀)) InFamily) :
    S10B2LocalizedInput P ξ α ε δ (srcH Hs (fun k => (hH k).continuous)) (srcX ρ Fd)
      (s10b2C P ρ Fd ξ (annularQ K ξ) η R p₀)
      (recordRatio A (s10b2C P ρ Fd ξ (annularQ K ξ) η R p₀)) := by
  have hd0 : 0 < d := by omega
  have hα0 : 0 ≤ α := (le_max_left _ _).trans hα.le
  have hXm : ∀ n, Measurable (srcX ρ Fd n) := fun n => measurable_convField hF ρ n
  have hcq : ∀ n, 0 < lowCrossingQuantile P (srcX ρ Fd) ξ p₀ R n := fun n =>
    lowCrossingQuantile_pos hd0 P (srcX ρ Fd) hXm ξ hp₀ hp₁ hR n
  have hCpos : ∀ eta n, 0 ≤ crossingEnvelope (lowCrossingQuantile P (srcX ρ Fd) ξ p₀ R)
      (1 - ξ * annularQ K ξ - eta) n := fun eta n => (crossingEnvelope_pos hcq _ n).le
  obtain ⟨σ, N, Cmesh, hC, hCmpos, hcheap⟩ := s10b2_cheapArms_of_src hd0 P (srcX ρ Fd)
    (srcH Hs (fun k => (hH k).continuous)) (xi := ξ) (Qa := annularQ K ξ) (p₀ := p₀) (R := R)
    hα0 hε hδ hδ1
    (fun l => s10b2_lemma54Src_actual hd P hW K hH hF ρ hK hRK hRρ hρ hξ hR hp₀ hp₁ hθ1 hθ
      hsmall5 hα hε hδ hδ1 l)
    (s10b2_cellOsc_actual hW K hH) hCpos
  have hmenu := s10b2Menu_targetMenuInput hd0 (δ := δ) (σ := σ) hC hCmpos
  have hCeq : s10b2C P ρ Fd ξ (annularQ K ξ) η R p₀ = fun n =>
      crossingEnvelope (lowCrossingQuantile P (srcX ρ Fd) ξ p₀ R)
        (1 - ξ * annularQ K ξ - η) n := by
    funext n
    simp only [s10b2C, s10b2c, s10b2_crossingQuantile_eq]
    rfl
  have hdR : (0 : ℝ) < 100 * d := by
    have : (0 : ℝ) < d := by exact_mod_cast hd0
    positivity
  refine ⟨s10b2Menu δ σ N, cbox (0 : Space d) (δ / 2) ∪ cbox (HigherDimLFPP.e₁ d) (δ / 2), _, 1,
    _, s10b2K0 d, hmenu, le_rfl, fun z hz => hz, fun m T hT =>
      ⟨(s10b2Menu_spec hT).2.2.1, (s10b2Menu_spec hT).2.2.2.1⟩, fun L hL => ?_,
    hbern 1 _ _ zero_le_one (by positivity) (fun m T hT =>
      ⟨(s09_menu_geometry hd0 hT hδ hδ1).1, (s09_menu_geometry hd0 hT hδ hδ1).2.1,
        (s09_menu_geometry hd0 hT hδ hδ1).2.2,
        ((hmenu.2 m).2 T hT).2.2.1, ((hmenu.2 m).2 T hT).2.2.2⟩)⟩
  rw [hCeq]
  exact hcheap η hη hηle L hL

end Actual

open Assembly Interfaces S07 S11

/-- `S10yLocalizedInputs p` with §7's smallness `7^d p₀ ≤ θ^{N₇(R)}` added. -/
def S10yLocalizedInputsCube (p : Parameters) : Prop :=
  letI : NeZero p.d := ⟨by have := p.dimension; omega⟩
  0 < Q p → ∀ (K : NoiseKernel p.d) (R : ℕ), 0 < R →
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex p.d → Ω → ℝ},
    IsWhiteNoise P W → ∀ (Fd : Ω → Distribution p.d) (Hs : ℝ≥0 → Space p.d → Ω → ℝ),
      IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd → ∀ hH : (∀ k, IsSharpVersion P W K k (Hs k)),
      ∀ pm p₀ : ℝ, 0 < pm → pm < 1 / 8 → 8 * pm * p.ξ.1 < Q p → 0 < p₀ → p₀ ≤ 1 / 2 →
      ∀ (RK Rρ : ℝ) (θ : ℝ≥0∞), (∀ v, RK ≤ ‖v‖ → K.1 v = 0) → 0 ≤ RK → 0 ≤ Rρ →
        tsupport p.ρ.1 ⊆ Metric.closedBall 0 Rρ → θ ≤ 1 → (3 : ℝ≥0∞) ^ p.d * θ ≤ 2⁻¹ →
        ENNReal.ofReal p₀ ≤ θ ^ s10b2N5 p.d R RK Rρ →
        (7 : ℝ≥0∞) ^ p.d * ENNReal.ofReal p₀ ≤ θ ^ s10b2N7 p.d R RK Rρ →
      ∀ α ε : ℝ, max 0 (Q p - 1 / p.ξ.1) < α → α < Q p → 0 < ε →
        ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ → ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
          S10B2LocalizedInput P p.ξ.1 α ε δ (srcH Hs (fun k => (hH k).continuous))
            (srcX p.ρ Fd) (s10b2C P p.ρ Fd p.ξ.1 (Q p) η R p₀)
            (recordRatio (s10b2A P p.ρ Fd p.ξ.1 pm) (s10b2C P p.ρ Fd p.ξ.1 (Q p) η R p₀))

/-- **The corrected localized inputs from the corrected field 1.** -/
theorem r7_localizedInputs_cube (p : Parameters) (hb : S09ConvBernsteinInputsCube p) :
    S10yLocalizedInputsCube p := by
  have hNZ : NeZero p.d := ⟨by have := p.dimension; omega⟩
  intro hQ K R hR Ω _ P W hW Fd Hs hF hH pm p₀ hpm hpm8 hpmQ hp₀ hp₀2 RK Rρ θ hK hRK hRρ hρ
    hθ1 hθ hsmall hs7 α ε hα hαQ hε
  have hP := hW.isProbabilityMeasure
  have hξ : 0 < p.ξ.1 := p.ξ.2
  have hQa : annularQ K p.ξ.1 = Q p := s10b2_annularQIdentification p K hQ
  have hβ₀ : 0 < 1 + p.ξ.1 * α - p.ξ.1 * Q p := by
    have h1 : Q p - 1 / p.ξ.1 < α := (le_max_right _ _).trans_lt hα
    have h2 : p.ξ.1 * (Q p - 1 / p.ξ.1) < p.ξ.1 * α := mul_lt_mul_of_pos_left h1 hξ
    have h3 : p.ξ.1 * (Q p - 1 / p.ξ.1) = p.ξ.1 * Q p - 1 := by field_simp
    linarith
  refine ⟨min (s10b2Eta0 p.ξ.1 α (Q p) (ε / 2)) ((1 + p.ξ.1 * α - p.ξ.1 * Q p) / 6),
    lt_min (s10b2Eta0_pos hξ hβ₀ (by positivity)) (by positivity), fun η hη hle δ hδ hδ1 => ?_⟩
  have hle1 : η ≤ s10b2Eta0 p.ξ.1 α (Q p) (ε / 2) := le_trans hle (min_le_left _ _)
  have hle6 : 6 * η ≤ 1 + p.ξ.1 * α - p.ξ.1 * Q p := by
    have := le_trans hle (min_le_right _ _); linarith
  have h := r7_localized_actual_cube p.dimension hW K hH hF p.ρ hK hRK hRρ hρ hξ hR hp₀
    (by linarith) hθ1 hθ hsmall (α := α) (ε := ε) (by rw [hQa]; exact hα) hε
    (s10b2A P p.ρ Fd p.ξ.1 pm) hη (by rw [hQa]; exact hle1) hδ hδ1
    (by
      rw [hQa]
      exact fun CW cI InFamily hCW hcI hfam => hb hQ K R hR hW Fd Hs hF hH pm p₀ hpm hpm8 hpmQ hp₀
        hp₀2 RK Rρ θ hK hRK hRρ hρ hθ1 hθ hsmall hs7 η hη α hα hαQ hle6 CW cI InFamily hCW hcI hfam)
  rwa [hQa] at h

/-- Copy of `s10y_vanishingInputs` from the corrected localized inputs (its level `p₀` already
has §7's smallness, `hs7`). -/
theorem r7_vanishingInputs_cube (p : Parameters) (hloc : S10yLocalizedInputsCube p) :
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
    hpmQ hp₀0 hp₀2 RK Rρ θ hK hRK hRρ hρ hθ1 hθ3 hs5 hs7 (s10b2Alpha0 (Q p) p.ξ.1)
    (s10b2Eps0 (Q p)) hα0 hαQ (s10b2Eps0_pos hQ)
  refine ⟨pm, hpm0, hpm8, hpmQ, RK, Rρ, p₀, θ, hK, hRK, hRρ, hρ, hp₀0, hp₀2, hθ1, hθ3, hs7, hs5,
    η₀, hη₀, fun η hη hle => ?_⟩
  have hv := s10b2_vanishingInput_of_localized0 p.dimension hW K hF p.ρ hHs hK hRK hRρ hρ hξ hQ'
    hη hpm0 hpm8 (by rw [hQa]; exact hpmQ) (by positivity) hp₀0 (by linarith) hθ1 hs7 hθ3 hcross
    (fun δ hδ hδ1 => by
      rw [hQa]
      exact hloc' η hη hle δ hδ hδ1)
  rwa [hQa] at hv

/-- **The corrected field 1 is a specialization of the literal one** (cube-geometry families, small
`p₀`, small `η`): `S10yConvBernsteinInputs p → S09ConvBernsteinInputsCube p`. -/
theorem s09_convBernsteinCube_of_literal (p : Parameters) (hb : S10yConvBernsteinInputs p) :
    S09ConvBernsteinInputsCube p := by
  have hNZ : NeZero p.d := ⟨by have := p.dimension; omega⟩
  intro hQ K R hR Ω _ P W hW Fd Hs hF hH pm p₀ hpm hpm8 hpmQ hp₀ hp₀2 RK Rρ θ hK hRK hRρ hρ
    hθ1 hθ hsmall hpSmall η hη α hα hαQ hηβ CW cI InFamily hCW hcI hfam
  exact hb hQ K R hR hW Fd Hs hF hH pm p₀ hpm hpm8 hpmQ hp₀ hp₀2 η hη α hα hαQ CW cI InFamily hCW hcI
    (fun m T hT => ⟨(hfam m T hT).2.2.2.1, (hfam m T hT).2.2.2.2⟩)

/-- **B2's `S10B2VanishingInputs p`, unconditionally** (from the corrected field 1). -/
theorem s09_vanishingInputs_holds (p : Parameters) : S10B2VanishingInputs p :=
  r7_vanishingInputs_cube p (r7_localizedInputs_cube p (s09_convBernsteinCube_holds p))

/-- **IF-05's `I05Section10Input`, unconditionally.** -/
theorem s09_i05Section10Input_holds (p : Parameters) : I05Section10Input p :=
  s10b2_i05Section10Input_final p (s09_vanishingInputs_holds p)

/-- **IF-06's `I06Section10Input`, unconditionally.** -/
theorem s09_i06Section10Input_holds (p : Parameters) : I06Section10Input p :=
  s10b2_i06Section10Input_noEnd p (s10b2_inputs_of_vanishing p (s09_vanishingInputs_holds p))

/-- **`UniformEstimates p` without field 1** (the term of `asm5_uniformEstimates`, with the two
§10 inputs proved). -/
theorem s09_uniformEstimates_holds (p : Parameters) (hQ : 0 < Q p) : UniformEstimates p :=
  Interfaces.i06_holds_closed p hQ (s09_i06Section10Input_holds p) (Interfaces.i01_holds p)
    (Interfaces.i02_exponent p) (Interfaces.i03_holds_proved p hQ) (Interfaces.i04_holds_all p)
    (Interfaces.i05_holds_closed p hQ (Interfaces.i02_exponent p) (s09_i05Section10Input_holds p))

end PositiveQMetric

#print axioms PositiveQMetric.r7_localized_actual_cube
#print axioms PositiveQMetric.s09_convBernsteinCube_of_literal
#print axioms PositiveQMetric.s09_vanishingInputs_holds
#print axioms PositiveQMetric.s09_i05Section10Input_holds
#print axioms PositiveQMetric.s09_i06Section10Input_holds
#print axioms PositiveQMetric.s09_uniformEstimates_holds
