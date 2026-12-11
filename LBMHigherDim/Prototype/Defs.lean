import LBMHigherDim.Frozen.CopyHeatK
import LBMHigherDim.Frozen.CopyMarkovLogPot
import LBMHigherDim.Frozen.CopySphA
import LBMHigherDim.Frozen.CopyCovBil
import LBMHigherDim.Frozen.CopyUnitSphereArea
import LBMHigherDim.Frozen.CopyNewtonProfile
import LBMHigherDim.Frozen.CopyFundamentalSolution
import LBMHigherDim.Frozen.CopyBallReflectionSq
import LBMHigherDim.Frozen.CopyBallGreenCorrector
import LBMHigherDim.Frozen.CopyBallGreen
import LBMHigherDim.Frozen.CopyQd
import LBMHigherDim.Frozen.CopySd
import LBMHigherDim.Frozen.CopyPolyGrowth
import LBMHigherDim.Frozen.CopyContinuousSd
import LBMHigherDim.Frozen.CopyMaPath
import LBMHigherDim.Frozen.CopyTwoSidedPath
import LBMHigherDim.Frozen.CopyTwoSidedWienerLaw
import LBMHigherDim.Frozen.CopyIsBMPath
import LBMHigherDim.Frozen.CopyIsBrownianRealRealWienerLaw
import LBMHigherDim.Frozen.CopyIsBMPathTwoSidedWienerLaw
import LBMHigherDim.Frozen.CopyEucEq
import LBMHigherDim.Frozen.CopyBrownianPathEq
import LBMHigherDim.Frozen.CopyBrownianPathMeasurableSpaceEq
import LBMHigherDim.Frozen.CopyContinuousExitTimeEq
import LBMHigherDim.Frozen.CopyMeasurableMaPath
import GMCTilings.Frozen.KappaSphere
import GMCTilings.Clock.Heat
import GMCTilings.GMC.Cov
import GMCTilings.Field.TwoSidedBM
import GMCTilings.Field.MovingAverageLaw
import ParameterizedWalk.Analysis.BallGreen
import HigherDimLQGMetric.Frozen.LogCovRd
import HigherDimLQGMetric.Frozen.UnitSphereProb
import HigherDimLQGMetric.Markov.LogPot
import BouRabeeGwynne.EuclideanWienerLaw
import Mathlib

/-!
# Thin module: `Prototype/Defs`

The statement-level declarations of this former prototype (LBM-ARCH; approved by rulings L28, L29) are now frozen anchors,
one per file in `LBMHigherDim/Frozen/`, under the same names (packet LBM-FROZEN; manifest `LBMHigherDim/Frozen/frozen-anchors.json`).
This module re-exports the frozen definitions and support lemmas, with the prototype modules and upstream modules it used
to import, so that imports of it keep compiling, and keeps the prototype's proved non-anchor declarations verbatim below.

Frozen definitions and support lemmas re-exported here: `Copy.heatK`, `Copy.markovLogPot`, `Copy.sphA`, `Copy.covBil`, `Copy.unitSphereArea`, `Copy.newtonProfile`, `Copy.fundamentalSolution`, `Copy.ballReflectionSq`, `Copy.ballGreenCorrector`, `Copy.ballGreen`, `Copy.qd`, `Copy.Sd`, `Copy.PolyGrowth`, `Copy.continuous_Sd`, `Copy.maPath`, `Copy.twoSidedPath`, `Copy.twoSidedWienerLaw`, `Copy.IsBMPath`, `Copy.isBrownianReal_realWienerLaw`, `Copy.euc_eq`, `Copy.brownianPath_eq`, `Copy.brownianPathMeasurableSpace_eq`, `Copy.continuousExitTime_eq`.

Certificate anchors re-exported here (their providers import only frozen and upstream modules, so there is no
import cycle; LBM-FROZEN2): `Copy.isBMPath_twoSidedWienerLaw`, `Copy.measurable_maPath`.

Theorem anchors of this file, NOT re-exported (quarantine; the root `LBMHigherDim.lean` imports them): none.
Its `sorry` lemmas (proof-phase lemmas, bridges moved out of `Frozen/` by L29) are in the quarantined `LBMHigherDim.Prototype.Pending`.
Use the library proofs or the providers (`Implementation/`, `…_impl`) instead.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim.Copy

open BouRabeeGwynne HigherDimLQGMetric

open HigherDimLFPP (Rd)

variable {d : ℕ}

theorem heatK_eq : @heatK d = @GMCTilings.heatK d := rfl

theorem markovLogPot_eq : @markovLogPot d = @HigherDimLQGMetric.markovLogPot d := rfl

theorem sphA_eq : @sphA d = @GMCTilings.sphA d := rfl

theorem covBil_eq : @covBil d = @GMCTilings.covBil d := rfl

theorem unitSphereArea_eq : unitSphereArea = ParameterizedWalk.unitSphereArea := rfl

theorem newtonProfile_eq : newtonProfile = ParameterizedWalk.newtonProfile := rfl

theorem fundamentalSolution_eq : fundamentalSolution = ParameterizedWalk.fundamentalSolution := rfl

theorem ballReflectionSq_eq : @ballReflectionSq d = @ParameterizedWalk.ballReflectionSq d := rfl

theorem ballGreenCorrector_eq : ballGreenCorrector = ParameterizedWalk.ballGreenCorrector := rfl

theorem ballGreen_eq : ballGreen = ParameterizedWalk.ballGreen := rfl

theorem qd_eq : qd = GMCTilings.qd := rfl

theorem Sd_eq : Sd = GMCTilings.Sd := rfl

theorem polyGrowth_eq : PolyGrowth = GMCTilings.PolyGrowth := rfl

theorem maPath_eq : maPath = GMCTilings.maPath := rfl

theorem twoSidedPath_eq : twoSidedPath = GMCTilings.twoSidedPath := rfl

theorem twoSidedWienerLaw_eq : twoSidedWienerLaw = GMCTilings.twoSidedWienerLaw := rfl

theorem isBMPath_iff {Ω : Type*} [MeasurableSpace Ω] (B : Ω → C(ℝ, ℝ)) (P : Measure Ω) :
    IsBMPath B P ↔ GMCTilings.IsBMPath B P :=
  ⟨fun h => ⟨h.measurable, h.gaussian, h.centered, h.zero, h.covariance_eq⟩,
    fun h => ⟨h.measurable, h.gaussian, h.centered, h.zero, h.covariance_eq⟩⟩

end LBMHigherDim.Copy
