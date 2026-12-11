import PositiveQMetric.Prelim.E22BandSup
import HigherDimLFPP.Field.Symmetry

/-! Similarity coupling obtained from two bounded-ratio bands of the same white noise. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open HigherDimLFPP
open scoped ENNReal

namespace PositiveQMetric

private theorem sub_band {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WN d → Ω → ℝ} {κ : Rd d → ℝ}
    (hκ : IsLFPPKernel κ) (hW : IsWhiteNoise P W)
    {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    {F G : Rd d → Ω → ℝ} (hF : IsBandVersion P W κ a c F)
    (hG : IsBandVersion P W κ b c G) :
    IsBandVersion P W κ a b (fun z ω => F z ω - G z ω) where
  continuous ω := (hF.continuous ω).sub (hG.continuous ω)
  measurable z := (hF.measurable z).sub (hG.measurable z)
  ae_eq z := by
    filter_upwards [hF.ae_eq z, hG.ae_eq z, hW.bandVec_add_ae hκ ha hab hbc z] with ω hF hG hsum
    rw [hF, hG, hsum]
    ring

theorem e22_similarity_coupling
    {d : ℕ} [NeZero d] {κ : Rd d → ℝ} (hκ : IsLFPPKernel κ)
    {R ρ : ℝ} (hR : 0 ≤ R) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    {δ : ℝ≥0∞} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ},
      IsWhiteNoise P W → ∀ {a : ℝ}, 0 < a → a ≤ 1 →
      ∀ {H : Rd d → Ω → ℝ}, IsBandVersion P W κ a 1 H →
      ∀ (O : Rd d ≃ₗᵢ[ℝ] Rd d) (z : Rd d) {r : ℝ} (hr : 0 < r),
      ρ ≤ r → r ≤ 1 →
      ∃ F : Rd d → Ω → ℝ,
        IsBandVersion P (fun f => W (simL2 O z hr f)) κ a 1 F ∧
        P {ω | ∃ w ∈ Osc.box (0 : Rd d) R,
          C * Real.sqrt (Real.log (1 / a) + 1) <
            |H (z + r • O w) ω - F w ω|} ≤ δ + δ := by
  let V := Real.log (1 / ρ) + 1
  have hV : 0 < V := by
    have := Real.log_nonneg ((one_le_div hρ).mpr hρ1)
    dsimp [V]
    linarith
  obtain ⟨C, hC, hsup⟩ := e22_bounded_band_sup hκ hR hV hδ0 hδ1
  refine ⟨2 * C, by positivity, ?_⟩
  intro Ω _ P W hW a ha ha1 H hH O z r hr hρr hr1
  let W' := fun f => W (simL2 O z hr f)
  have hW' : IsWhiteNoise P W' := hW.comp_simL2 O z hr
  obtain ⟨F, hF⟩ := exists_isBandVersion hκ hW' ha 1
  obtain ⟨G, hG⟩ := exists_isBandVersion hκ hW' ha (1 / r)
  have hrinv : 1 ≤ 1 / r := (one_le_div hr).mpr hr1
  have ha'ar : a ≤ a / r := (le_div_iff₀ hr).mpr (by nlinarith)
  have har : a / r ≤ 1 / r := div_le_div_of_nonneg_right ha1 hr.le
  have hPull := hH.comp_sim hκ O z hr ha
  have hHigh : IsBandVersion P W' κ 1 (1 / r) (fun w ω => G w ω - F w ω) := by
    refine ⟨fun ω => (hG.continuous ω).sub (hF.continuous ω),
      fun w => (hG.measurable w).sub (hF.measurable w), fun w => ?_⟩
    filter_upwards [hG.ae_eq w, hF.ae_eq w,
      hW'.bandVec_add_ae hκ ha ha1 hrinv w] with ω hG hF hsum
    rw [hG, hF, hsum]
    ring
  have hLow : IsBandVersion P W' κ a (a / r)
      (fun w ω => G w ω - H (z + r • O w) ω) :=
    sub_band hκ hW' ha ha'ar har hG hPull
  have hratio : Real.log (1 / r) ≤ V := by
    have hle : 1 / r ≤ 1 / ρ := one_div_le_one_div_of_le hρ hρr
    have hlog := Real.log_le_log (by positivity : 0 < 1 / r) hle
    dsimp [V]
    linarith
  have hHighBad := hsup hW' zero_lt_one le_rfl hrinv (by simpa only [div_one] using hratio) hHigh
  have hLowRatio : Real.log ((a / r) / a) ≤ V := by
    have heq : (a / r) / a = 1 / r := by field_simp
    rw [heq]
    exact hratio
  have hLowBad := hsup hW' ha ha1 ha'ar hLowRatio hLow
  have hs : 1 ≤ Real.sqrt (Real.log (1 / a) + 1) :=
    Real.one_le_sqrt.mpr (by have := Real.log_nonneg ((one_le_div ha).mpr ha1); linarith)
  refine ⟨F, hF, (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add hHighBad hLowBad))⟩
  intro ω hω
  obtain ⟨w, hw, herr⟩ := hω
  by_cases hhi : C * Real.sqrt (Real.log (1 / 1) + 1) < |G w ω - F w ω|
  · exact Or.inl ⟨w, hw, hhi⟩
  · right
    refine ⟨w, hw, ?_⟩
    have hhi' : |G w ω - F w ω| ≤ C := by simpa using not_lt.mp hhi
    have htri : |H (z + r • O w) ω - F w ω| ≤
        |G w ω - F w ω| + |G w ω - H (z + r • O w) ω| := by
      calc
        _ ≤ |H (z + r • O w) ω - G w ω| + |G w ω - F w ω| := abs_sub_le _ _ _
        _ = _ := by rw [abs_sub_comm (H (z + r • O w) ω) (G w ω)]; ring
    nlinarith

end PositiveQMetric

#print axioms PositiveQMetric.e22_similarity_coupling
