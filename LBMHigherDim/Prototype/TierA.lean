import LBMHigherDim.Frozen.LbmGMC
import LBMHigherDim.Frozen.ClockGap
import LBMHigherDim.Frozen.MollDensity
import LBMHigherDim.Frozen.PathClockOn
import LBMHigherDim.Frozen.ClockOn
import LBMHigherDim.Frozen.TestIsomPull
import LBMHigherDim.Frozen.IsomComp
import LBMHigherDim.Frozen.SimComp
import LBMHigherDim.Frozen.SimPullPath
import LBMHigherDim.Frozen.MollOf
import LBMHigherDim.Prototype.GMC
import LBMHigherDim.Prototype.LBM
import HigherDimLQGMetric.Frozen.AffineComp
import Mathlib

/-!
# Thin module: `Prototype/TierA`

The statement-level declarations of this former prototype (LBM-ARCH; approved by rulings L28, L29) are now frozen anchors,
one per file in `LBMHigherDim/Frozen/`, under the same names (packet LBM-FROZEN; manifest `LBMHigherDim/Frozen/frozen-anchors.json`).
This module re-exports the frozen definitions and support lemmas, with the prototype modules and upstream modules it used
to import, so that imports of it keep compiling, and keeps the prototype's proved non-anchor declarations verbatim below.

Frozen definitions and support lemmas re-exported here: `lbmGMC`, `clockGap`, `mollDensity`, `pathClockOn`, `clockOn`, `testIsomPull`, `isomComp`, `simComp`, `simPullPath`, `mollOf`.

Theorem anchors of this file, NOT re-exported (quarantine; the root `LBMHigherDim.lean` imports them): `isomComp_apply`, `lbm_a1`, `lbm_a2`, `lbm_a3`, `lbm_a3_gs`, `lbm_a3_moll`, `lbm_a3_mart`, `lbm_a4`, `lbm_a5`, `lbm_a6`, `lbm_a7`, `lbm_a7_canonical`, `lbm_a8`, `lbm_a9`, `lbm_a10`.
Its `sorry` lemmas (proof-phase lemmas, bridges moved out of `Frozen/` by L29) are in the quarantined `LBMHigherDim.Prototype.Pending`.
Use the library proofs or the providers (`Implementation/`, `…_impl`) instead.
-/

