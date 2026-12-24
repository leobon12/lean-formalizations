import Mathlib

/-!
# D3 for the heat kernel, first file: a lower bound and the right law give convergence in probability

`exists_seq_ae`: let `Y ≤ liminf Y_n` almost surely. If there are copies `Z_n` of `Y_n` and `Z` of `Y` (on another space) with `Z_n → Z` almost surely, then `Y_n → Y` almost surely along a subsequence.
(For a bounded increasing `g`: `∫ g(Y_n) → ∫ g(Y)` and `min(g(Y_n), g(Y)) → g(Y)`, so `g(Y_n) → g(Y)` in `L¹`.)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace AlmostSureLFPP.Pdh

/-- an increasing homeomorphism of `[0,∞]` onto `[0,1]` -/
def gg (x : ℝ≥0∞) : ℝ := (ENNReal.orderIsoUnitIntervalBirational x : ℝ)

theorem continuous_gg : Continuous gg := continuous_subtype_val.comp ENNReal.orderIsoUnitIntervalBirational.continuous

theorem gg_mono : Monotone gg := fun _ _ h => ENNReal.orderIsoUnitIntervalBirational.monotone h

theorem gg_nonneg (x : ℝ≥0∞) : 0 ≤ gg x := (ENNReal.orderIsoUnitIntervalBirational x).2.1

theorem gg_le_one (x : ℝ≥0∞) : gg x ≤ 1 := (ENNReal.orderIsoUnitIntervalBirational x).2.2

theorem gg_injective : Function.Injective gg := fun _ _ h => ENNReal.orderIsoUnitIntervalBirational.injective (Subtype.ext h)

theorem tendsto_of_gg {ι : Type*} {l : Filter ι} {Y : ι → ℝ≥0∞} {y : ℝ≥0∞} (h : Tendsto (fun i => gg (Y i)) l (𝓝 (gg y))) : Tendsto Y l (𝓝 y) := by
  have h1 : Tendsto (fun i => ENNReal.orderIsoUnitIntervalBirational (Y i)) l (𝓝 (ENNReal.orderIsoUnitIntervalBirational y)) := tendsto_subtype_rng.2 h
  have h2 := (ENNReal.orderIsoUnitIntervalBirational.symm.continuous.tendsto _).comp h1
  simpa [Function.comp_def] using h2

theorem integrable_gg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → ℝ≥0∞} (hY : AEMeasurable Y P) : Integrable (fun ω => gg (Y ω)) P :=
  Integrable.of_bound (continuous_gg.measurable.comp_aemeasurable hY).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (gg_nonneg _)]; exact gg_le_one _)

/-- two ordered random variables with the same mean of `g` agree -/
theorem ae_eq_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {A B : Ω → ℝ≥0∞} (hA : AEMeasurable A P) (hB : AEMeasurable B P) (h : ∀ᵐ ω ∂P, A ω ≤ B ω)
    (hi : ∫ ω, gg (B ω) ∂P ≤ ∫ ω, gg (A ω) ∂P) : ∀ᵐ ω ∂P, A ω = B ω := by
  have h1 : (fun ω => gg (A ω)) ≤ᵐ[P] fun ω => gg (B ω) := h.mono fun ω hω => gg_mono hω
  have h2 := (integral_eq_iff_of_ae_le (integrable_gg hA) (integrable_gg hB) h1).1 (le_antisymm (integral_mono_ae (integrable_gg hA) (integrable_gg hB) h1) hi)
  exact h2.mono fun ω hω => gg_injective hω

theorem exists_seq_ae {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {Y : ℕ → Ω → ℝ≥0∞} {Y₀ : Ω → ℝ≥0∞} {Z : ℕ → Ω' → ℝ≥0∞} {Z₀ : Ω' → ℝ≥0∞}
    (hY : ∀ n, AEMeasurable (Y n) P) (hY₀ : AEMeasurable Y₀ P) (hZ : ∀ n, AEMeasurable (Z n) P') (hZ₀ : AEMeasurable Z₀ P') (hl : ∀ n, P.map (Y n) = P'.map (Z n)) (hl₀ : P.map Y₀ = P'.map Z₀)
    (hlow : ∀ᵐ ω ∂P, Y₀ ω ≤ liminf (fun n => Y n ω) atTop) (hc : ∀ᵐ ω ∂P', Tendsto (fun n => Z n ω) atTop (𝓝 (Z₀ ω))) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ ω ∂P, Tendsto (fun n => Y (s n) ω) atTop (𝓝 (Y₀ ω)) := by
  have hint : ∀ {A : Ω → ℝ≥0∞} {B : Ω' → ℝ≥0∞}, AEMeasurable A P → AEMeasurable B P' → P.map A = P'.map B → ∫ ω, gg (A ω) ∂P = ∫ ω, gg (B ω) ∂P' := fun {A B} hA hB h => by
    rw [← integral_map hA continuous_gg.aestronglyMeasurable, h, integral_map hB continuous_gg.aestronglyMeasurable]
  have h1 : Tendsto (fun n => ∫ ω, gg (Y n ω) ∂P) atTop (𝓝 (∫ ω, gg (Y₀ ω) ∂P)) := by
    simp only [fun n => hint (hY n) (hZ n) (hl n), hint hY₀ hZ₀ hl₀]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => (integrable_gg (hZ n)).aestronglyMeasurable) (integrable_const _) (fun n => ae_of_all _ fun ω => ?_) (hc.mono fun ω hω => (continuous_gg.tendsto _).comp hω)
    rw [Real.norm_eq_abs, abs_of_nonneg (gg_nonneg _)]; exact gg_le_one _
  have hmin : ∀ n, Integrable (fun ω => min (gg (Y n ω)) (gg (Y₀ ω))) P := fun n => (integrable_gg (hY n)).inf (integrable_gg hY₀)
  have h2 : Tendsto (fun n => ∫ ω, min (gg (Y n ω)) (gg (Y₀ ω)) ∂P) atTop (𝓝 (∫ ω, gg (Y₀ ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => (hmin n).aestronglyMeasurable) (integrable_const _) (fun n => ae_of_all _ fun ω => ?_) (hlow.mono fun ω hω => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (le_min (gg_nonneg _) (gg_nonneg _))]; exact (min_le_left _ _).trans (gg_le_one _)
    · refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun n => (min_le_right _ _).trans_lt ha⟩
      by_cases h0 : Y₀ ω = 0
      · refine Eventually.of_forall fun n => lt_min (ha.trans_le (gg_mono ?_)) ha
        rw [h0]; exact zero_le
      · have h3 : ∀ᶠ y in 𝓝[<] (Y₀ ω), a < gg y := (continuous_gg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds ha)
        have : (𝓝[<] (Y₀ ω)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 h0⟩
        obtain ⟨y, hy, hy'⟩ := (h3.and self_mem_nhdsWithin).exists
        exact (eventually_lt_of_lt_liminf (lt_of_lt_of_le hy' hω)).mono fun n hn => lt_min (hy.trans_le (gg_mono hn.le)) ha
  have h3 : Tendsto (fun n => ∫ ω, |gg (Y n ω) - gg (Y₀ ω)| ∂P) atTop (𝓝 0) := by
    have e : ∀ n, ∫ ω, |gg (Y n ω) - gg (Y₀ ω)| ∂P = ∫ ω, gg (Y n ω) ∂P + ∫ ω, gg (Y₀ ω) ∂P - 2 * ∫ ω, min (gg (Y n ω)) (gg (Y₀ ω)) ∂P := fun n => by
      rw [← integral_const_mul, ← integral_add (integrable_gg (hY n)) (integrable_gg hY₀), ← integral_sub (show Integrable (fun ω => gg (Y n ω) + gg (Y₀ ω)) P from (integrable_gg (hY n)).add (integrable_gg hY₀)) ((hmin n).const_mul 2)]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      rcases le_total (gg (Y n ω)) (gg (Y₀ ω)) with h | h
      · simp only [abs_of_nonpos (sub_nonpos.2 h), min_eq_left h]; ring
      · simp only [abs_of_nonneg (sub_nonneg.2 h), min_eq_right h]; ring
    simp only [e]
    have h4 := (h1.add_const (∫ ω, gg (Y₀ ω) ∂P)).sub (h2.const_mul 2)
    convert h4 using 2; ring
  have h5 : TendstoInMeasure P (fun n ω => gg (Y n ω)) atTop fun ω => gg (Y₀ ω) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (fun n => (integrable_gg (hY n)).aestronglyMeasurable) (integrable_gg hY₀).aestronglyMeasurable ?_
    have h6 := ENNReal.tendsto_ofReal h3
    rw [ENNReal.ofReal_zero] at h6
    refine h6.congr fun n => ?_
    rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm ((integrable_gg (hY n)).sub (integrable_gg hY₀))]
    rfl
  obtain ⟨s, hs, h6⟩ := h5.exists_seq_tendsto_ae
  exact ⟨s, hs, h6.mono fun ω hω => tendsto_of_gg hω⟩

end AlmostSureLFPP.Pdh
