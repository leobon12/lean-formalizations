import LBMHigherDim.Frozen.LbmLawFrom
import LBMHigherDim.Frozen.InvClock
import LBMHigherDim.Frozen.LbmSemigroup
import LBMHigherDim.Frozen.CoordSigma
import LBMHigherDim.Frozen.CoordShift
import LBMHigherDim.Frozen.IsStrongMarkovFamily
import LBMHigherDim.Frozen.IsFellerFamily
import LBMHigherDim.Frozen.IsSymmetricFamily
import LBMHigherDim.Frozen.HasHeatKernel
import LBMHigherDim.Frozen.HasStrongFellerResolvent
import LBMHigherDim.Frozen.IsTimeChangeEvent
import LBMHigherDim.Frozen.TcStopSigma
import LBMHigherDim.Frozen.HasStrongMarkovTC
import LBMHigherDim.Frozen.HasStrongMarkovTCIntegrated
import LBMHigherDim.Prototype.PCAF
import GMCTilings.Frozen.LbmPath
import GMCTilings.Frozen.LbmLaw
import ParameterizedWalk.Frozen.PathSpaceInstPseudoEMetricSpace
import ParameterizedWalk.Frozen.PathSpaceInstMeasurableSpace
import ParameterizedWalk.Frozen.PathSpaceInstBorelSpace
import Mathlib

/-!
# Thin module: `Prototype/LBM`

The statement-level declarations of this former prototype (LBM-ARCH; approved by rulings L28, L29) are now frozen anchors,
one per file in `LBMHigherDim/Frozen/`, under the same names (packet LBM-FROZEN; manifest `LBMHigherDim/Frozen/frozen-anchors.json`).
This module re-exports the frozen definitions and support lemmas, with the prototype modules and upstream modules it used
to import, so that imports of it keep compiling, and keeps the prototype's proved non-anchor declarations verbatim below.

Frozen definitions and support lemmas re-exported here: `lbmLawFrom`, `invClock`, `lbmSemigroup`, `coordSigma`, `coordShift`, `IsStrongMarkovFamily`, `IsFellerFamily`, `IsSymmetricFamily`, `HasHeatKernel`, `HasStrongFellerResolvent`, `IsTimeChangeEvent`, `tcStopSigma`, `HasStrongMarkovTC`, `HasStrongMarkovTCIntegrated`.

Theorem anchors of this file, NOT re-exported (quarantine; the root `LBMHigherDim.lean` imports them): `lbmLawFrom_zero`, `ae_lbmPath_eq_invClock`.
Its `sorry` lemmas (proof-phase lemmas, bridges moved out of `Frozen/` by L29) are in the quarantined `LBMHigherDim.Prototype.Pending`.
Use the library proofs or the providers (`Implementation/`, `…_impl`) instead.
-/

