import LBMHigherDim.Frozen.SphLog
import LBMHigherDim.Frozen.LgfKernel
import LBMHigherDim.Frozen.KernelPot
import LBMHigherDim.Frozen.KernelBil
import LBMHigherDim.Frozen.GmcWeight
import LBMHigherDim.Frozen.IsGSSeed
import LBMHigherDim.Frozen.GsSeed
import LBMHigherDim.Frozen.GsStep
import LBMHigherDim.Frozen.GsList
import LBMHigherDim.Frozen.GsTest
import LBMHigherDim.Frozen.GsField
import LBMHigherDim.Frozen.GsVar
import LBMHigherDim.Frozen.GsDensity
import LBMHigherDim.Frozen.GsGMC
import LBMHigherDim.Frozen.GsWick
import LBMHigherDim.Frozen.IsVagueLimitSeq
import LBMHigherDim.Frozen.WickGMC
import LBMHigherDim.Frozen.CanonGMC
import LBMHigherDim.Frozen.GmcAddFun
import LBMHigherDim.Frozen.GmcLog
import LBMHigherDim.Frozen.IsGMCOf
import LBMHigherDim.Frozen.IsGaussMartApprox
import LBMHigherDim.Frozen.MartDensity
import LBMHigherDim.Prototype.Params
import GMCTilings.Frozen.Gmc
import GMCTilings.Frozen.KappaSphere
import LBMHigherDim.Prototype.Defs
import HigherDimLQGMetric.Frozen.IsNormalizedLGF
import HigherDimLQGMetric.Frozen.SphereAvg
import HigherDimLQGMetric.Frozen.AddConst
import HigherDimLQGMetric.Frozen.UnitSphereProb
import Mathlib

/-!
# Thin module: `Prototype/GMC`

The statement-level declarations of this former prototype (LBM-ARCH; approved by rulings L28, L29) are now frozen anchors,
one per file in `LBMHigherDim/Frozen/`, under the same names (packet LBM-FROZEN; manifest `LBMHigherDim/Frozen/frozen-anchors.json`).
This module re-exports the frozen definitions and support lemmas, with the prototype modules and upstream modules it used
to import, so that imports of it keep compiling, and keeps the prototype's proved non-anchor declarations verbatim below.

Frozen definitions and support lemmas re-exported here: `sphLog`, `lgfKernel`, `kernelPot`, `kernelBil`, `gmcWeight`, `IsGSSeed`, `gsSeed`, `gsStep`, `gsList`, `gsTest`, `gsField`, `gsVar`, `gsDensity`, `gsGMC`, `gsWick`, `IsVagueLimitSeq`, `wickGMC`, `canonGMC`, `gmcAddFun`, `gmcLog`, `IsGMCOf`, `IsGaussMartApprox`, `martDensity`.

Theorem anchors of this file, NOT re-exported (quarantine; the root `LBMHigherDim.lean` imports them): `exists_isGSSeed`, `covBil_eq_kernelBil`, `measurable_canonGMC`, `ae_isVagueLimitSeq_gsGMC`, `isGMCOf_canonGMC`, `ae_canonGMC_eq_gmc`.
Its `sorry` lemmas (proof-phase lemmas, bridges moved out of `Frozen/` by L29) are in the quarantined `LBMHigherDim.Prototype.Pending`.
Use the library proofs or the providers (`Implementation/`, `…_impl`) instead.
-/

