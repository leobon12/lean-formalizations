import MinkowskiContent.Profile.Defs

/-!
# Laws of random continuous profiles (packet MC-5, tools)

* `measurableSpace_continuousMap_eq_comap`: the Borel σ-algebra of `C(X, ℝ)` (`X` second countable, locally compact) is
  the pullback of the product σ-algebra under the coercion `C(X, ℝ) → (X → ℝ)`; the same for `ℝ × C(X, ℝ)` and
  `ℝ × C(X, ℝ) × C(X, ℝ)` under `id × coe (× coe)` (`prod_measurableSpace_eq_comap`, `prod3_measurableSpace_eq_comap`).
* `measure_ext_of_comap`: two measures agree if their images under such a "coordinate map" agree.
* `lintegral_mul_eq_of_indicator`: a tilt identity `E[1_B(ι V) f] = P(ι V' ∈ B)` for all measurable `B` (`ι` a
  coordinate map) gives `E[Ψ(V) f] = E[Ψ(V')]` for every measurable `Ψ ≥ 0`. This is how Cameron–Martin formulas stated
  for path functionals (product σ-algebras) are transferred to functionals of `C(U, ℝ)`-valued profiles.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace MinkowskiContent.Profile

/-- The Borel σ-algebra of `C(X, ℝ)` is the pullback of the product σ-algebra of `X → ℝ`. -/
theorem measurableSpace_continuousMap_eq_comap {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [LocallyCompactSpace X] :
    (ContinuousMap.measurableSpace : MeasurableSpace C(X, ℝ)) =
      MeasurableSpace.comap (fun f : C(X, ℝ) => (f : X → ℝ)) MeasurableSpace.pi := by
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  simp_rw [MeasurableSpace.comap_comp]
  rfl

theorem measurable_coe_continuousMap {X : Type*} [TopologicalSpace X] :
    Measurable fun f : C(X, ℝ) => (f : X → ℝ) :=
  measurable_pi_iff.2 fun x => ContinuousMap.measurable_eval x

/-- The σ-algebra of `ℝ × C(X, ℝ)` is the pullback under `id × coe`. -/
theorem prod_measurableSpace_eq_comap {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [LocallyCompactSpace X] :
    (inferInstance : MeasurableSpace (ℝ × C(X, ℝ))) =
      MeasurableSpace.comap (Prod.map id fun f : C(X, ℝ) => (f : X → ℝ))
        (inferInstance : MeasurableSpace (ℝ × (X → ℝ))) := by
  change _ = MeasurableSpace.comap (Prod.map id fun f : C(X, ℝ) => (f : X → ℝ))
    ((inferInstance : MeasurableSpace ℝ).prod MeasurableSpace.pi)
  rw [MeasurableSpace.comap_prodMap, MeasurableSpace.comap_id, ← measurableSpace_continuousMap_eq_comap]
  rfl

/-- The σ-algebra of `ℝ × C(X, ℝ) × C(X, ℝ)` is the pullback under `id × coe × coe`. -/
theorem prod3_measurableSpace_eq_comap {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [LocallyCompactSpace X] :
    (inferInstance : MeasurableSpace (ℝ × C(X, ℝ) × C(X, ℝ))) =
      MeasurableSpace.comap (Prod.map id (Prod.map (fun f : C(X, ℝ) => (f : X → ℝ)) fun f : C(X, ℝ) => (f : X → ℝ)))
        (inferInstance : MeasurableSpace (ℝ × (X → ℝ) × (X → ℝ))) := by
  change _ = MeasurableSpace.comap _
    ((inferInstance : MeasurableSpace ℝ).prod (MeasurableSpace.pi.prod MeasurableSpace.pi))
  rw [MeasurableSpace.comap_prodMap, MeasurableSpace.comap_id, MeasurableSpace.comap_prodMap,
    ← measurableSpace_continuousMap_eq_comap]
  rfl

/-- Two measures on `S` agree if their images under `ι` agree, when the σ-algebra of `S` is the pullback under `ι`. -/
theorem measure_ext_of_comap {S T : Type*} [mS : MeasurableSpace S] [mT : MeasurableSpace T] {ι : S → T}
    (hι : mS = mT.comap ι) {μ ν : Measure S} (h : μ.map ι = ν.map ι) : μ = ν := by
  have hιm : Measurable ι := by rw [measurable_iff_comap_le, hι]
  ext A hA
  rw [hι] at hA
  obtain ⟨B, hB, rfl⟩ := hA
  rw [← Measure.map_apply hιm hB, ← Measure.map_apply hιm hB, h]

/-- **Transfer of tilt identities**: if `E[1_B(ι(V)) f] = P(ι(V') ∈ B)` for every measurable `B` and the σ-algebra of `S`
is the pullback under `ι`, then `E[Ψ(V) f] = E[Ψ(V')]` for every measurable `Ψ ≥ 0`. -/
theorem lintegral_mul_eq_of_indicator {Ω S T : Type*} [MeasurableSpace Ω] {P : Measure Ω} [mS : MeasurableSpace S]
    [mT : MeasurableSpace T] {ι : S → T} (hι : mS = mT.comap ι) {V V' : Ω → S} (hV : Measurable V)
    (hV' : Measurable V') {f : Ω → ℝ≥0∞} (hf : Measurable f)
    (h : ∀ B : Set T, MeasurableSet B → ∫⁻ ω, B.indicator 1 (ι (V ω)) * f ω ∂P = P (V' ⁻¹' (ι ⁻¹' B)))
    {Ψ : S → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ ω, Ψ (V ω) * f ω ∂P = ∫⁻ ω, Ψ (V' ω) ∂P := by
  have hιm : Measurable ι := by rw [measurable_iff_comap_le, hι]
  have hmeas : (P.withDensity f).map V = P.map V' := by
    refine measure_ext_of_comap hι ?_
    ext B hB
    rw [Measure.map_apply hιm hB, Measure.map_apply hιm hB, Measure.map_apply hV (hιm hB),
      Measure.map_apply hV' (hιm hB), withDensity_apply _ (hV (hιm hB)), ← h B hB,
      ← lintegral_indicator (hV (hιm hB))]
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ V ⁻¹' (ι ⁻¹' B)
    · rw [indicator_of_mem hω, indicator_of_mem (show ι (V ω) ∈ B from hω), Pi.one_apply, one_mul]
    · rw [indicator_of_notMem hω, indicator_of_notMem (show ι (V ω) ∉ B from hω), zero_mul]
  calc ∫⁻ ω, Ψ (V ω) * f ω ∂P = ∫⁻ ω, (f * (Ψ ∘ V)) ω ∂P := lintegral_congr fun ω => mul_comm _ _
    _ = ∫⁻ ω, (Ψ ∘ V) ω ∂(P.withDensity f) :=
        (lintegral_withDensity_eq_lintegral_mul P hf (hΨ.comp hV)).symm
    _ = ∫⁻ s, Ψ s ∂((P.withDensity f).map V) := (lintegral_map hΨ hV).symm
    _ = ∫⁻ s, Ψ s ∂(P.map V') := by rw [hmeas]
    _ = ∫⁻ ω, Ψ (V' ω) ∂P := lintegral_map hΨ hV'

end MinkowskiContent.Profile
