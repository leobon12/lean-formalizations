import ThickPoints.SkelRT6
import ThickPoints.SkelRT1
import ThickPoints.StatementCheckMeas
import ThickPoints.StatementCheckKernel

/-!
# L6, tools

* `ae_bands_univ`: an almost sure property of the sequence of bands which holds in all models with `Ω : Type` holds in all models of every universe (the noise is moved to the space `WhiteNoiseIndex d → ℝ`). No measurability is needed.
* `inc ρ g`: the sequence `(g ∗ ρ_{r_n})(x) - (g ∗ ρ_1)(0)` of random continuous functions; it does not see additive constants and is measurable.
* `ae_inc_iff`: a measurable property of `inc ρ h` holds almost surely for one log field if and only if it holds for `normLGFLaw d`-almost every distribution.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric
open HigherDimLQGMetric (normLGFLaw addConst sphereAvg)

namespace ThickPoints.Oe

variable {d : ℕ}

/-! ### All universes -/

/-- A white noise, moved to the space of its values. -/
theorem isWhiteNoise_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) :
    IsWhiteNoise (P.map fun ω v => W v ω) (fun (v : WhiteNoiseIndex d) (w : WhiteNoiseIndex d → ℝ) => w v) := by
  have hΦ : Measurable fun ω (v : WhiteNoiseIndex d) => W v ω := measurable_pi_iff.2 hW.measurable
  refine ⟨fun f => measurable_pi_apply f, fun {J} _ f c => ?_⟩
  have hm : Measurable fun w : WhiteNoiseIndex d → ℝ => ∑ i, c i * w (f i) := Finset.measurable_sum _ fun i _ => Measurable.const_mul (f := fun w : WhiteNoiseIndex d → ℝ => w (f i)) (measurable_pi_apply (f i)) (c i)
  refine ⟨hm.aemeasurable, ?_⟩
  rw [Measure.map_map hm hΦ]
  exact (hW.hasLaw f c).map_eq

/-- **From `Type` to every universe**, for every property `Q` of the sequence of bands. -/
theorem ae_bands_univ {K : Space d → ℝ} (hK : IsBandKernel K) {Q : (ℕ → Space d → ℝ) → Prop}
    (h0 : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ) (H : ℕ → Space d → Ω → ℝ), IsWhiteNoise P W → IsBandSequence P W K H →
      ∀ᵐ ω ∂P, Q fun n z => H n z ω)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {H : ℕ → Space d → Ω → ℝ} (hW : IsWhiteNoise P W) (hH : IsBandSequence P W K H) :
    ∀ᵐ ω ∂P, Q fun n z => H n z ω := by
  have hΦ : Measurable fun ω (v : WhiteNoiseIndex d) => W v ω := measurable_pi_iff.2 hW.measurable
  have hW₀ := isWhiteNoise_map hW
  obtain ⟨H₀, hH₀⟩ := ST.exists_isBandSequence hK hW₀
  have h1 := ae_of_ae_map hΦ.aemeasurable (h0 _ _ H₀ hW₀ hH₀)
  have h2 : ∀ n : ℕ, IsBand P W K 0 n fun z ω => H₀ n z fun v => W v ω := fun n =>
    ⟨fun ω => (hH₀ n).continuous _, fun z => ((hH₀ n).measurable z).comp hΦ, fun z => ae_of_ae_map hΦ.aemeasurable ((hH₀ n).ae_eq z)⟩
  have h3 : ∀ᵐ ω ∂P, ∀ n z, H n z ω = H₀ n z fun v => W v ω := ae_all_iff.2 fun n => ST.isBand_ae_eq (hH n) (h2 n)
  filter_upwards [h1, h3] with ω h4 h5
  have e : (fun n z => H n z ω) = fun n z => H₀ n z fun v => W v ω := funext fun n => funext fun z => h5 n z
  rw [e]; exact h4

/-! ### The smoothed field without its constant -/

/-- `n ↦ (g ∗ ρ_{r_n})(x) - (g ∗ ρ_1)(0)`. -/
def inc (ρ : SmoothDensity d) (g : Distribution d) (n : ℕ) : C(Space d, ℝ) :=
  ⟨fun x => smoothed ρ (RT6.rad n) g x - smoothed ρ (RT6.rad 0) g 0, ((ST.continuous_smoothed ρ g).comp (continuous_const.prodMk continuous_id)).sub continuous_const⟩

theorem inc_apply (ρ : SmoothDensity d) (g : Distribution d) (n : ℕ) (x : Space d) : inc ρ g n x = smoothed ρ (RT6.rad n) g x - smoothed ρ (RT6.rad 0) g 0 := rfl

theorem inc_addConst (ρ : SmoothDensity d) (g : Distribution d) (c : ℝ) : inc ρ (addConst g c) = inc ρ g := by
  funext n; ext x
  rw [inc_apply, inc_apply, ST.smoothed_addConst, ST.smoothed_addConst, add_sub_add_right_eq_sub]

theorem measurable_inc (ρ : SmoothDensity d) : Measurable (inc ρ) :=
  measurable_pi_iff.2 fun n => ContinuousMap.measurable_iff_eval.2 fun x => (ST.measurable_smoothed ρ (RT6.rad n) x).sub (ST.measurable_smoothed ρ _ 0)

/-- **A measurable property of the smoothed field, modulo its constant, has the same probability for every log field.** -/
theorem ae_inc_iff (hd : 2 ≤ d) (ρ : SmoothDensity d) {𝒢 : Set (ℕ → C(Space d, ℝ))} (h𝒢 : MeasurableSet 𝒢) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → Distribution d} (hh : IsLogField h P) : (∀ᵐ ω ∂P, inc ρ (h ω) ∈ 𝒢) ↔ ∀ᵐ g ∂normLGFLaw d, inc ρ g ∈ 𝒢 := by
  have hn := (HigherDimLQGMetric.IsWholeSpaceLGF.wns_normalize hd hh).1
  rw [← AlmostSureLFPP.ST.map_eq_normLGFLaw hd hn, ae_map_iff hn.1.measurable.aemeasurable (measurable_inc ρ h𝒢)]
  simp only [inc_addConst]

end ThickPoints.Oe
