import AlmostSureLFPP.StatementCheckField
import AlmostSureLFPP.StatementCheckMetric
import SupercriticalLFPPAS.Implementation.Exists_jointHeatVersion

/-!
# The heat kernel convolution in the plane: existence, measurability, medians

* `exists_isHeatConvolution`: the theorem of the same name in `Proofs.lean`.
* `heat_aemeasurable`: each `X ε` of an `IsHeatConvolution` is a random continuous function up to a null set, although the definition does not say so.
* `heat_median_pos`, `ofReal_heat_median`: its median normalizer is in `(0,∞)`.
-/

set_option autoImplicit false
open MeasureTheory Filter Topology Set TopologicalSpace
open PositiveQMetric NonposCharge
open HigherDimLQGMetric (normLGFLaw IsNormalizedLGF)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Nzr

/-- **`exists_isHeatConvolution`**: every pinned field in the plane has a jointly continuous family of heat kernel convolutions, on its own probability space. -/
theorem exists_isHeatConvolution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution 2) (hh : IsNormalizedLGF h P) : ∃ X : Scale → Ω → C(Space 2, ℝ), IsHeatConvolution P h X := by
  obtain ⟨X, hX, hc⟩ := SupercriticalLFPPAS.Implementation.exists_jointHeatVersion_pathwise P (fun ω => toPlane (h ω)) (ST.isWholePlaneGFF_toPlane hh.1)
  refine ⟨fun ε ω => (X ⟨ε.1, ε.2⟩ ω).comp ⟨planeIso.symm, planeIso.symm.continuous⟩, fun ε z => ?_, ?_⟩
  · filter_upwards [hX] with ω hω
    have h1 := hω ⟨ε.1, ε.2⟩ z
    simpa using h1
  · filter_upwards [hc] with ω hω
    exact hω.comp (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk (planeIso.symm.continuous.comp continuous_snd))

/-- A random continuous function is a.e. measurable if its values are. -/
theorem aemeasurable_continuousMap {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → C(Space d, ℝ)} (h1 : ∀ x : Space d, AEMeasurable (fun ω => X ω x) P) : AEMeasurable X P := by
  let E : C(Space d, ℝ) → ℕ → ℝ := fun f n => f (denseSeq (Space d) n)
  have hE : Measurable E := measurable_pi_iff.2 fun n => ContinuousMap.measurable_iff_eval.1 measurable_id _
  have hi : Function.Injective E := fun f g hfg => ContinuousMap.ext fun x =>
    congrFun (Continuous.ext_on (denseRange_denseSeq (Space d)) f.continuous g.continuous (by rintro _ ⟨n, rfl⟩; exact congrFun hfg n)) x
  have he : MeasurableEmbedding E := hE.measurableEmbedding hi
  obtain ⟨g, hg, hgX⟩ : AEMeasurable (fun ω => E (X ω)) P := aemeasurable_pi_iff.2 fun n => h1 _
  refine ⟨fun ω => he.invFun (g ω), he.measurable_invFun.comp hg, hgX.mono fun ω hω => ?_⟩
  change _ = he.invFun (g ω)
  rw [← hω]; exact (he.leftInverse_invFun _).symm

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Distribution 2} {X : Scale → Ω → C(Space 2, ℝ)}

/-- Heat versions are random variables up to null sets. -/
theorem heat_aemeasurable (hh : IsNormalizedLGF h P) (hX : IsHeatConvolution P h X) (ε : Scale) : AEMeasurable (X ε) P := by
  refine aemeasurable_continuousMap fun x => ?_
  have hv := hX.version ε (planeIso.symm x)
  refine aemeasurable_of_tendsto_metrizable_ae (u := (atTop : Filter ℕ)) (f := fun n ω => toPlane (h ω) (SupercriticalLQGUniqueness.positiveHeatTrunc ⟨ε.1 ^ 2 / 2, Set.mem_Ioi.mpr (div_pos (pow_pos ε.2 2) two_pos)⟩ (planeIso.symm x) n)) (fun n => ?_) (hv.mono fun ω hω => ?_)
  · exact ((HigherDimLQGMetric.measurable_distOn_apply (pushTest _)).comp hh.1.measurable).aemeasurable
  · simpa using hω

/-- The heat normalizer is a positive number, for every allowed functional. -/
theorem heat_median_pos [IsProbabilityMeasure P] (hh : IsNormalizedLGF h P) (hX : IsHeatConvolution P h X) {q : ℝ} {N : InternalDist 2 → ℝ≥0∞} (hN : IsNormalizer q N) (ψ : ℝ) (ε : Scale) :
    0 < medianNormalizer P ψ N fun ω => X ε ω := ST.medianNormalizer_pos (by norm_num) hN ψ (heat_aemeasurable hh hX ε)

/-- `toReal` loses nothing. -/
theorem ofReal_heat_median [IsProbabilityMeasure P] {q : ℝ} {N : InternalDist 2 → ℝ≥0∞} (hN : IsNormalizer q N) (ψ : ℝ) (ε : Scale) :
    ENNReal.ofReal (medianNormalizer P ψ N fun ω => X ε ω) = lowerMed P fun ω => N (weightedDistanceIn ψ (X ε ω)) := ST.ofReal_medianNormalizer (by norm_num) hN ψ (X ε)

end AlmostSureLFPP.Nzr
