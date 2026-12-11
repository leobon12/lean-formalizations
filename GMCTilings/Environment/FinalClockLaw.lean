import GMCTilings.Environment.TransCanon
import GMCTilings.Environment.LBMStationary
import GMCTilings.Environment.FromRerooting
import GMCTilings.Environment.LBMFinal
import GMCTilings.Rerooting.Polar
import GMCTilings.Voronoi.Inputs
import GMCTilings.Normalizer.Discharge

/-!
# `ClockLawInput` from `LBMInput` (block I, final step)

T6 Lemma 7.1 as `ClockLawInput`, through `clockLawInput_of_rerooting` and T5 Theorem 6.5:
* `clockLawInput_of_lbm_of_inputs`: from `LBMInput` and the two LBM properties of Theorem 6.5;
* `clockLawInput_of_lbm`: from `LBMInput` and `ExteriorAveragesInput` (Steps 4–5, GST-W6c); the stationarity input is proved
  (`lbmStationarityInput`, `LBMStationary.lean`);
* `clockLawInput_of_exteriorAverages`: the same with the proved `lbmInput` (GST-W11).
Every other input is proved: `Rerooting.rerootingInput`, `gmcInput`, `massBoundsInput`, `ConeMass.coneMassInput_of_gmcInput`,
`Voronoi.poissonInput`, `Normalizer.normalizerInput`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace GMCTilings.Environment

open GMCTilings

/-- **T6 Lemma 7.1 as `ClockLawInput`**, from `LBMInput` and the two LBM properties of Theorem 6.5. -/
theorem clockLawInput_of_lbm_of_inputs (hL : LBMInput) (hS : LBMStationarityInput) (hE : ExteriorAveragesInput) :
    ClockLawInput :=
  clockLawInput_of_rerooting Rerooting.rerootingInput hL gmcInput massBoundsInput
    (ConeMass.coneMassInput_of_gmcInput gmcInput massBoundsInput) Voronoi.poissonInput Normalizer.normalizerInput
    (translationTrivialityInput_of_lbm hS hE)

/-- **T6 Lemma 7.1 as `ClockLawInput`**, from `LBMInput` and the exterior averages (T5 Theorem 6.5, Steps 4–5). -/
theorem clockLawInput_of_lbm (hL : LBMInput) (hE : ExteriorAveragesInput) : ClockLawInput :=
  clockLawInput_of_lbm_of_inputs hL lbmStationarityInput hE

/-- **T6 Lemma 7.1 as `ClockLawInput`**, modulo the exterior averages alone. -/
theorem clockLawInput_of_exteriorAverages (hE : ExteriorAveragesInput) : ClockLawInput :=
  clockLawInput_of_lbm lbmInput hE

end GMCTilings.Environment
