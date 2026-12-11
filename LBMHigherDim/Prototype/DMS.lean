import LBMHigherDim.Frozen.CopyRadialValue
import LBMHigherDim.Frozen.CopyRadialDist
import LBMHigherDim.Frozen.CopyConeMap
import LBMHigherDim.Frozen.CopySphereAvgSeq
import LBMHigherDim.Frozen.CopyMeasurableConeMap
import LBMHigherDim.Frozen.DriftPath
import LBMHigherDim.Frozen.DriftBMLaw
import LBMHigherDim.Frozen.PosPaths
import LBMHigherDim.Frozen.CondDriftLaw
import LBMHigherDim.Frozen.HitTime
import LBMHigherDim.Frozen.ShiftNN
import LBMHigherDim.Frozen.ShiftAtHit
import LBMHigherDim.Frozen.IsDMSConditionedLaw
import LBMHigherDim.Frozen.LastZeroDrift
import LBMHigherDim.Frozen.PostLastZero
import LBMHigherDim.Frozen.DmsCondLaw
import LBMHigherDim.Frozen.DmsGlue
import LBMHigherDim.Frozen.DmsRadialLaw
import LBMHigherDim.Frozen.IsDMSQuantumCone
import LBMHigherDim.Frozen.RegularFieldSet
import LBMHigherDim.Frozen.IsSublinearPath
import LBMHigherDim.Frozen.MeasurableDriftPath
import LBMHigherDim.Frozen.MeasurableDmsGlue
import LBMHigherDim.Frozen.MeasurableSetPosPaths
import LBMHigherDim.Frozen.MeasurableSetExistsHit
import LBMHigherDim.Frozen.MeasurableHitTime
import LBMHigherDim.Frozen.MeasurableShiftAtHit
import LBMHigherDim.Frozen.MeasurableSphericalPartCert
import LBMHigherDim.Frozen.MeasurableDmsConeField
import LBMHigherDim.Prototype.TierC
import GMCTilings.Cone.RadialDist
import GMCTilings.Cone.ConeLaw
import HigherDimLQGMetric.Field.SphereAvgBasic
import Mathlib

/-!
# Thin module: `Prototype/DMS`

The statement-level declarations of this former prototype (LBM-ARCH; approved by rulings L28, L29) are now frozen anchors,
one per file in `LBMHigherDim/Frozen/`, under the same names (packet LBM-FROZEN; manifest `LBMHigherDim/Frozen/frozen-anchors.json`).
This module re-exports the frozen definitions and support lemmas, with the prototype modules and upstream modules it used
to import, so that imports of it keep compiling, and keeps the prototype's proved non-anchor declarations verbatim below.

Frozen definitions and support lemmas re-exported here: `Copy.radialValue`, `Copy.radialDist`, `Copy.coneMap`, `Copy.sphereAvgSeq`, `driftPath`, `driftBMLaw`, `posPaths`, `condDriftLaw`, `hitTime`, `shiftNN`, `shiftAtHit`, `IsDMSConditionedLaw`, `lastZeroDrift`, `postLastZero`, `dmsCondLaw`, `dmsGlue`, `dmsRadialLaw`, `IsDMSQuantumCone`, `regularFieldSet`, `IsSublinearPath`, `measurable_driftPath`, `measurable_dmsGlue`, `measurableSet_posPaths`, `measurableSet_exists_hit`, `measurable_hitTime`, `measurable_shiftAtHit`, `measurable_sphericalPart_cert`.

Certificate anchors re-exported here (their providers import only frozen and upstream modules, so there is no
import cycle; LBM-FROZEN2): `Copy.measurable_coneMap`, `measurable_dmsConeField`.

Theorem anchors of this file, NOT re-exported (quarantine; the root `LBMHigherDim.lean` imports them): `theoremF`, `ae_tendstoUniformlyOn_sphereAvgSeq_lgf`, `regularFieldSet_spec`, `radialDist_add_mem_regularFieldSet`, `ae_mem_regularFieldSet`, `coneLaw_regularFieldSet`, `isAlphaQuantumCone_of_map_eq`.
Its `sorry` lemmas (proof-phase lemmas, bridges moved out of `Frozen/` by L29) are in the quarantined `LBMHigherDim.Prototype.Pending`.
Use the library proofs or the providers (`Implementation/`, `…_impl`) instead.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric

open HigherDimLFPP (Rd)

namespace Copy

variable {d : ℕ}

theorem radialValue_eq : radialValue = GMCTilings.Cone.radialValue := rfl

theorem radialDist_eq : @radialDist d = @GMCTilings.Cone.radialDist d := rfl

theorem coneMap_eq : @coneMap d = @GMCTilings.Cone.coneMap d := rfl

theorem sphereAvgSeq_eq : @sphereAvgSeq d = @HigherDimLQGMetric.sphereAvgSeq d := rfl

end Copy

variable {d : ℕ}

end LBMHigherDim
