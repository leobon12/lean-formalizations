import GMCTilings.Cone.Interface
import GMCTilings.Field.ConeInput

/-!
# `RadialLawInput`, with no hypotheses

Block A (GST-W1, `Field/RadialInput.lean`, `Field/ConeInput.lean`) proves the field half and block C's named input `FieldLawInput`; block C proves the cone half.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory

namespace GMCTilings
namespace Cone

/-- Block A discharges `FieldLawInput`. -/
theorem fieldLawInput : FieldLawInput := fun _ hd => radialInput_lgfRadialLaw hd

/-- **`RadialLawInput`**: the interface of blocks A and C (ARCHITECTURE §4). -/
theorem radialLawInput : RadialLawInput :=
  radialLawInput_of_field fieldLawInput radial_movingAverage

/-! ### The prototype anchors of ARCHITECTURE §3.3, items 2–7, with no hypotheses beyond the prototype's -/

variable {d : ℕ}

/-- Item 2. -/
theorem coneRadialLaw_isProbability_final (hd : 3 ≤ d) {κ : ℝ} (hκ : 0 < κ) : IsProbabilityMeasure (coneRadialLaw d κ) :=
  (cone_prob fieldLawInput d hd κ hκ).1

/-- Item 3. -/
theorem sphericalLaw_isProbability_final (hd : 3 ≤ d) : IsProbabilityMeasure (sphericalLaw d) :=
  sphericalLaw_isProbability' (by omega)

/-- Item 4. -/
theorem exists_isAlphaQuantumCone_final (hd : 3 ≤ d) {α κ : ℝ} (hκ : 0 < κ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (h : Ω → HigherDimLQGMetric.DistRd d),
      IsAlphaQuantumCone d α κ h P :=
  exists_cone fieldLawInput hd α hκ

/-- Item 5. -/
theorem IsAlphaQuantumCone_map_eq_final (hd : 3 ≤ d) {α κ : ℝ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {h : Ω → HigherDimLQGMetric.DistRd d} {h' : Ω' → HigherDimLQGMetric.DistRd d} (H : IsAlphaQuantumCone d α κ h P)
    (H' : IsAlphaQuantumCone d α κ h' P') : P.map h = P'.map h' :=
  map_eq_of_isAlphaQuantumCone (by omega) H H'

/-- Item 6. -/
theorem tendsto_levelAverage_final (hd : 3 ≤ d) {κ : ℝ} (hκ : 0 < κ) (T : ℝ) :
    Filter.Tendsto (fun b : ℝ => tvOn T
      ((ENNReal.ofReal b)⁻¹ • (volume.restrict (Set.Ioc 0 b)).bind (firstPassageLaw d κ)) (coneRadialLaw d κ))
      Filter.atTop (nhds 0) :=
  tendsto_levelAverage' (radialInput_lgfRadialLaw hd) hκ T

/-- Item 7: the faithfulness lemma of ruling G10. -/
theorem eq_coneRadialLaw_of_isFirstPassageLimit_final (hd : 3 ≤ d) {κ : ℝ} (hκ : 0 < κ) {Q : Measure C(ℝ, ℝ)}
    [IsProbabilityMeasure Q] (hQ : IsFirstPassageLimit d κ Q) : Q = coneRadialLaw d κ :=
  eq_coneRadialLaw_of_isFirstPassageLimit' (radialInput_lgfRadialLaw hd) hκ hQ

end Cone
end GMCTilings
