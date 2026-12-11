import LBMHigherDim.Frozen.SphPath
import LBMHigherDim.Frozen.CD
import LBMHigherDim.Frozen.Companion
import LBMHigherDim.Frozen.CharPolyD
import LBMHigherDim.Frozen.MatA
import LBMHigherDim.Frozen.BD
import LBMHigherDim.Frozen.VecB
import LBMHigherDim.Frozen.SigmaR
import LBMHigherDim.Frozen.SigmaInf
import LBMHigherDim.Frozen.DerivVec
import LBMHigherDim.Frozen.DrivingPath
import LBMHigherDim.Frozen.XiFlat
import LBMHigherDim.Frozen.SolvesLangevin
import LBMHigherDim.Prototype.Params
import LBMHigherDim.Prototype.Defs
import GMCTilings.Frozen.RadialPath
import HigherDimLQGMetric.Frozen.IsNormalizedLGF
import HigherDimLQGMetric.Frozen.SphereAvg
import Mathlib

/-!
# Thin module: `Prototype/Sphere`

The statement-level declarations of this former prototype (LBM-ARCH; approved by rulings L28, L29) are now frozen anchors,
one per file in `LBMHigherDim/Frozen/`, under the same names (packet LBM-FROZEN; manifest `LBMHigherDim/Frozen/frozen-anchors.json`).
This module re-exports the frozen definitions and support lemmas, with the prototype modules and upstream modules it used
to import, so that imports of it keep compiling, and keeps the prototype's proved non-anchor declarations verbatim below.

Frozen definitions and support lemmas re-exported here: `sphPath`, `cD`, `companion`, `charPolyD`, `matA`, `bD`, `vecB`, `sigmaR`, `sigmaInf`, `derivVec`, `drivingPath`, `xiFlat`, `SolvesLangevin`.

Theorem anchors of this file, NOT re-exported (quarantine; the root `LBMHigherDim.lean` imports them): `ae_sphPath_zero_eq_radialPath`, `aemeasurable_sphPath`.
Its `sorry` lemmas (proof-phase lemmas, bridges moved out of `Frozen/` by L29) are in the quarantined `LBMHigherDim.Prototype.Pending`.
Use the library proofs or the providers (`Implementation/`, `…_impl`) instead.
-/

