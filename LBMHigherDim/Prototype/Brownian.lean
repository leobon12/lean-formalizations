import LBMHigherDim.Frozen.Bm
import LBMHigherDim.Frozen.Heat
import LBMHigherDim.Frozen.BridgePath
import LBMHigherDim.Frozen.Bridge
import LBMHigherDim.Frozen.ExitBall
import LBMHigherDim.Frozen.PathSigma
import LBMHigherDim.Frozen.PathSigmaPlus
import LBMHigherDim.Frozen.GreenBall
import LBMHigherDim.Frozen.GreenPot
import LBMHigherDim.Frozen.IsBrownianEuclideanWienerLaw
import LBMHigherDim.Frozen.MeasurableStartShift
import LBMHigherDim.Frozen.ExitBallEq
import LBMHigherDim.Prototype.Params
import LBMHigherDim.Prototype.Defs
import BouRabeeGwynne.EuclideanWienerLaw
import BouRabeeGwynne.StoppedCurveLaws
import ParameterizedWalk.Frozen.ShiftPath
import ParameterizedWalk.Frozen.PathExitTime
import GMCTilings.Clock.Exists
import Mathlib

/-!
# Thin module: `Prototype/Brownian`

The statement-level declarations of this former prototype (LBM-ARCH; approved by rulings L28, L29) are now frozen anchors,
one per file in `LBMHigherDim/Frozen/`, under the same names (packet LBM-FROZEN; manifest `LBMHigherDim/Frozen/frozen-anchors.json`).
This module re-exports the frozen definitions and support lemmas, with the prototype modules and upstream modules it used
to import, so that imports of it keep compiling, and keeps the prototype's proved non-anchor declarations verbatim below.

Frozen definitions and support lemmas re-exported here: `bm`, `heat`, `bridgePath`, `bridge`, `exitBall`, `pathSigma`, `pathSigmaPlus`, `greenBall`, `greenPot`, `isBrownian_euclideanWienerLaw`, `measurable_startShift`, `exitBall_eq`.

Theorem anchors of this file, NOT re-exported (quarantine; the root `LBMHigherDim.lean` imports them): `bm_map_eval`.
Its `sorry` lemmas (proof-phase lemmas, bridges moved out of `Frozen/` by L29) are in the quarantined `LBMHigherDim.Prototype.Pending`.
Use the library proofs or the providers (`Implementation/`, `…_impl`) instead.
-/

