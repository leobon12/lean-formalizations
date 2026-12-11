import LBMHigherDim.Frozen.TvDist
import LBMHigherDim.Frozen.LogDist
import LBMHigherDim.Frozen.NormAt
import LBMHigherDim.Frozen.ZoomField
import LBMHigherDim.Frozen.ZoomPassage
import LBMHigherDim.Frozen.BallOpens
import LBMHigherDim.Prototype.GMC
import GMCTilings.Frozen.IsAlphaQuantumCone
import GMCTilings.Frozen.IsFirstPassageLimit
import GMCTilings.Frozen.ConeRadialLaw
import GMCTilings.Frozen.ConeMove
import HigherDimLQGMetric.Frozen.AffineComp
import HigherDimLQGMetric.Frozen.RestrictTo
import HigherDimLQGMetric.Frozen.DistOnMeasurableSpace
import Mathlib

/-!
# Thin module: `Prototype/Cone`

The statement-level declarations of this former prototype (LBM-ARCH; approved by rulings L28, L29) are now frozen anchors,
one per file in `LBMHigherDim/Frozen/`, under the same names (packet LBM-FROZEN; manifest `LBMHigherDim/Frozen/frozen-anchors.json`).
This module re-exports the frozen definitions and support lemmas, with the prototype modules and upstream modules it used
to import, so that imports of it keep compiling, and keeps the prototype's proved non-anchor declarations verbatim below.

Frozen definitions and support lemmas re-exported here: `tvDist`, `logDist`, `normAt`, `zoomField`, `zoomPassage`, `ballOpens`.

Theorem anchors of this file, NOT re-exported (quarantine; the root `LBMHigherDim.lean` imports them): `ae_sphereAvg_continuous_lgf`, `ae_sphereAvg_continuous_cone`.
Its `sorry` lemmas (proof-phase lemmas, bridges moved out of `Frozen/` by L29) are in the quarantined `LBMHigherDim.Prototype.Pending`.
Use the library proofs or the providers (`Implementation/`, `…_impl`) instead.
-/

