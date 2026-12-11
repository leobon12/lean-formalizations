import PositiveQMetric.S10.B_16
import PositiveQMetric.S12.FineLocality

/-!
# SV-10.16: fine-noise locality of the local events

Blueprint SV-10.16, paragraph "Proof of noise locality"; paper Proposition 11.2: "After
deleting an additional fixed coarse depth, their fine-noise determining regions lie in a
slightly enlarged annular buffer" (text lines 2131–2133) and the last paragraph of its proof
(2144–2147).

For a fine field version `F` at coarse depth `s` (white noise of scales in `(0,s)`), mollified
at a cutoff `ε` with `ε R_ρ < δ`, the field values at points of `V` are measurable with respect
to the completed white-noise σ-algebra of `(0,s) × thickening (R s + δ) V`
(`IsFineVersion.measurable_mollify_on_buffer`, S12). Hence the density σ-algebra on `V` of the
mollified fine field, and with it every event of `s10b_local_metric_event` for this field, is
measurable in the fine noise of an enlarged buffer: `s10b_densitySigma_le_fineNoise`. For any
prescribed clearance `κ>0`, a fixed small coarse scale `s ≤ s₀(κ)` and any cutoff `ε ≤ s` give
the buffer `thickening κ V` (`s10b_densitySigma_le_fineNoise_buffer`), i.e. a fixed coarse
deletion depth `k` with `(R_K + R_ρ) 2^{-k} < κ`. The coarse part is not claimed local; it is
handled separately by its oscillation estimates, exactly as the blueprint requires.
-/

set_option autoImplicit false
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

/-- The completed fine-noise σ-algebra is monotone in the spatial region. -/
theorem s10b_wnsSigma_mono {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : HigherDimLFPP.WN d → Ω → ℝ} {S S' : Set (Space d)} (hSS' : S ⊆ S') (b : ℝ) :
    HigherDimLQGMetric.wnsSigma P W S b ≤ HigherDimLQGMetric.wnsSigma P W S' b := by
  have hsub : ∀ f : HigherDimLQGMetric.wnsNoiseSpace S b,
      (f : HigherDimLFPP.WN d) ∈ HigherDimLQGMetric.wnsNoiseSpace S' b := by
    intro f
    have := f.2
    simp only [HigherDimLQGMetric.wnsNoiseSpace, Set.mem_ofPred_eq] at this ⊢
    filter_upwards [this] with p hp hpn
    exact hp fun h => hpn ⟨h.1, hSS' h.2⟩
  have hmeas : Measurable[HigherDimLQGMetric.wnsSigma0 W S' b]
      (fun ω (f : HigherDimLQGMetric.wnsNoiseSpace S b) => W f ω) := by
    letI : MeasurableSpace Ω := HigherDimLQGMetric.wnsSigma0 W S' b
    exact Measurable.of_eval fun f => HigherDimLQGMetric.measurable_wnsSigma0 W (hsub f)
  have h0 : HigherDimLQGMetric.wnsSigma0 W S b ≤ HigherDimLQGMetric.wnsSigma0 W S' b :=
    hmeas.comap_le
  intro A hA
  obtain ⟨hA1, B, hB, hAB⟩ := hA
  exact ⟨hA1, B, h0 B hB, hAB⟩

/-- **Fine-noise locality.** The density σ-algebra on `V` of the mollified fine field is
contained in the fine-noise σ-algebra of `(0,s) × thickening (R s + δ) V`. -/
theorem s10b_densitySigma_le_fineNoise {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {K : NoiseKernel d} {s : Scale}
    {F : Ω → Distribution d} (hF : IsFineVersion P W K s F) (ε : Scale) (ρ : Mollifier d)
    {R Rρ δ : ℝ} (hR : ∀ v, R ≤ ‖v‖ → K.1 v = 0)
    (hRρ : ∀ z ∈ tsupport (ρ.1 : Space d → ℝ), ‖z‖ ≤ Rρ) (hcut : ε.1 * Rρ < δ)
    (V : Set (Space d)) :
    s10bDensitySigma (fun ω => mollify ρ ε (F ω)) V ≤
      HigherDimLQGMetric.wnsSigma P W (thickening (R * s.1 + δ) V) s.1 :=
  iSup_le fun z => (hF.measurable_mollify_on_buffer ε ρ hR hRρ hcut z.2).comap_le

/-- **Fine-noise locality in a prescribed enlarged buffer.** For every clearance `κ>0` there
is a coarse scale `s₀>0` such that for every coarse depth scale `s ≤ s₀` and every cutoff
`ε ≤ s`, the density σ-algebra on `V` of the mollified fine field is contained in the
fine-noise σ-algebra of `(0,s) × thickening κ V`. -/
theorem s10b_densitySigma_le_fineNoise_buffer {d : ℕ} [NeZero d] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {K : NoiseKernel d}
    (ρ : Mollifier d) (V : Set (Space d)) {R Rρ : ℝ} (hR0 : 0 ≤ R) (hRρ0 : 0 ≤ Rρ)
    (hR : ∀ v, R ≤ ‖v‖ → K.1 v = 0)
    (hRρ : ∀ z ∈ tsupport (ρ.1 : Space d → ℝ), ‖z‖ ≤ Rρ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ (s ε : Scale) (F : Ω → Distribution d), IsFineVersion P W K s F →
      s.1 ≤ s₀ → ε.1 ≤ s.1 →
      s10bDensitySigma (fun ω => mollify ρ ε (F ω)) V ≤
        HigherDimLQGMetric.wnsSigma P W (thickening κ V) s.1 := by
  refine ⟨κ / (2 * (R + Rρ + 1)), by positivity, fun s ε F hF hs hεs => ?_⟩
  have hs0 : 0 < s.1 := s.2
  have hε0 : 0 < ε.1 := ε.2
  have hsum : R * s.1 + ε.1 * Rρ < κ := by
    have h1 : R * s.1 + ε.1 * Rρ ≤ (R + Rρ) * s.1 := by nlinarith
    have h2 : (R + Rρ) * s.1 ≤ (R + Rρ + 1) * (κ / (2 * (R + Rρ + 1))) := by
      have := mul_le_mul_of_nonneg_left hs (by linarith : (0 : ℝ) ≤ R + Rρ)
      nlinarith
    have h3 : (R + Rρ + 1) * (κ / (2 * (R + Rρ + 1))) = κ / 2 := by field_simp
    linarith
  refine (s10b_densitySigma_le_fineNoise hF ε ρ (δ := κ - R * s.1) hR hRρ (by linarith)
    V).trans (s10b_wnsSigma_mono ?_ s.1)
  rw [show R * s.1 + (κ - R * s.1) = κ by ring]

end PositiveQMetric

#print axioms PositiveQMetric.s10b_wnsSigma_mono
#print axioms PositiveQMetric.s10b_densitySigma_le_fineNoise_buffer
