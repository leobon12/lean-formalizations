import GMCTilings.Frozen.Normalizer
import GMCTilings.Frozen.StepTime
import GMCTilings.Frozen.PoissonIntensity
import GMCTilings.Frozen.TendstoZeroInProb
import GMCTilings.Frozen.Theorem11Statement
import GMCTilings.Frozen.FirstPassage
import GMCTilings.Frozen.TvOn
import GMCTilings.Frozen.FirstPassageLaw
import GMCTilings.Frozen.IsFirstPassageLimit
import GMCTilings.Prototype.Params
import GMCTilings.Prototype.Skorokhod
import GMCTilings.Prototype.LBM
import GMCTilings.Prototype.Field
import GMCTilings.Prototype.GMC
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Thin module: `Prototype/Statement`

The statement-level declarations of this former prototype (GST-ARCH; approved by ruling G20) are now frozen anchors, one per
file in `GMCTilings/Frozen/`, under the same names (packet GST-FROZEN, ruling G19; manifest
`GMCTilings/Frozen/frozen-anchors.json`). This module re-exports them, with the prototype modules it used to import, so that
imports of it keep compiling, and keeps the prototype's proof-side declarations (residue) verbatim below.

Frozen definitions and support lemmas re-exported here: `normalizer`, `stepTime`, `poissonIntensity`, `TendstoZeroInProb`, `Theorem11Statement`, `firstPassage`, `tvOn`, `firstPassageLaw`, `IsFirstPassageLimit`.

Theorem anchors of this file, NOT re-exported (quarantine; the root `GMCTilings.lean` imports them): `theorem11`, `coneRadialLaw_isProbability`, `aemeasurable_radialPath_normLGFLaw`, `aemeasurable_sphericalPart`, `aemeasurable_coneKernel`, `exists_isAlphaQuantumCone`, `IsAlphaQuantumCone.map_eq`, `tendsto_levelAverage`, `eq_coneRadialLaw_of_isFirstPassageLimit`, `aemeasurable_firstPassageShift`, `pppLaw_spec`, `measurable_pppLaw_apply`, `exists_isCoxGiven`, `IsCoxGiven.map_eq`, `ae_isGMCLimit_cone`, `measurable_gmc_spec`, `gmc_coneMove`, `lbmClock_spec`, `ae_lintegral_clock`, `exists_isWalkLaw`, `IsWalkLaw.unique_of_countable`, `ae_good_nuclei`, `cond_law_annealedWalkLaw`. Use the
library proofs (`…_proof`) or the providers (`GMCTilings/Implementation/`, `…_impl`) instead.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
variable {d : ℕ}

/-- `sphericalLaw d` is a probability measure. No longer an anchor (GST-SA SA#01): at Mathlib a4c8ef0a, `IsProbabilityMeasure (μ.map f)`
holds for every `f`, so this certifies nothing about `sphericalPart`; the certificates are G1–G3 below. Kept, and proved, under its name. -/
theorem sphericalLaw_isProbability (hd : 3 ≤ d) : IsProbabilityMeasure (sphericalLaw d) := by
  have := (normLGFLaw_spec d (by omega)).1
  unfold sphericalLaw
  infer_instance

end GMCTilings
