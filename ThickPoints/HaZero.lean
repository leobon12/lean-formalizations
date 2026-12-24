import ThickPoints.HaDefs
import InteractingSLE.Foundations.Measure.AnalyticUniversal
import Mathlib

/-!
# Step H0: from one realization to the law, without measurability

* `main_H0`: the step. `ae_map_of_ae`: the stronger form, for `s`-finite measures, countably separated `Y` and types in every universe. `ae_map_iff_of_standardBorel`: with the trivial converse.
The use for the field and `normLGFLaw d` is in `HaField.lean`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set

namespace ThickPoints.Ha

universe u v

/-- The general form of H0: an almost sure property `Φ` of `f` holds almost surely for the law of `f`, measurable or not. -/
theorem ae_map_of_ae {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [SFinite μ]
    {Y : Type v} [MeasurableSpace Y] [MeasurableSpace.CountablySeparated Y] {f : X → Y} (hf : Measurable f)
    {Φ : Y → Prop} (h : ∀ᵐ x ∂μ, Φ (f x)) : ∀ᵐ y ∂(μ.map f), Φ y := by
  have : PolishSpace Bool := inferInstance
  obtain ⟨j, hj, hjinj⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated Y
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hg : Measurable (j ∘ f) := hj.comp hf
  have hA : AnalyticSet ((j ∘ f) '' Nᶜ) := hNm.compl.analyticSet_image hg
  have hAn := InteractingSLE.analyticSet_nullMeasurableSet_of_sFinite hA (μ.map (j ∘ f))
  have h1 : (μ.map (j ∘ f)) ((j ∘ f) '' Nᶜ)ᶜ = 0 := by
    rw [Measure.map_apply₀ hg.aemeasurable hAn.compl]
    refine measure_mono_null (fun x hx => ?_) hN0
    by_contra hxN
    exact hx ⟨x, hxN, rfl⟩
  rw [← Measure.map_map hj hf] at h1
  have h2 := ae_of_ae_map hj.aemeasurable (p := fun z => z ∈ (j ∘ f) '' Nᶜ) (ae_iff.2 h1)
  filter_upwards [h2] with y hy
  obtain ⟨x, hx, hxy⟩ := hy
  rw [← hjinj hxy]
  by_contra hn
  exact hx (hNsub hn)

/-- **Step H0.** -/
theorem main_H0 : StH0 := fun _ _ _ _ _ _ _ _ _ hf _ h => ae_map_of_ae hf h

theorem ae_map_iff_of_standardBorel {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [SFinite μ]
    {Y : Type v} [MeasurableSpace Y] [MeasurableSpace.CountablySeparated Y] {f : X → Y} (hf : Measurable f)
    {Φ : Y → Prop} : (∀ᵐ y ∂(μ.map f), Φ y) ↔ ∀ᵐ x ∂μ, Φ (f x) := ⟨ae_of_ae_map hf.aemeasurable, ae_map_of_ae hf⟩

end ThickPoints.Ha
