import GMCTilings.Frozen.HalfSpeed
import GMCTilings.Frozen.PwClock
import GMCTilings.Frozen.IsLocallyDecaying
import GMCTilings.Frozen.HasLocalGeometry
import GMCTilings.Prototype.LBM
import GMCTilings.Prototype.PWBridge
import GMCTilings.Prototype.Params

/-!
# Thin module: `Prototype/Bridges`

The statement-level declarations of this former prototype (GST-ARCH; approved by ruling G20) are now frozen anchors, one per
file in `GMCTilings/Frozen/`, under the same names (packet GST-FROZEN, ruling G19; manifest
`GMCTilings/Frozen/frozen-anchors.json`). This module re-exports them, with the prototype modules it used to import, so that
imports of it keep compiling, and keeps the prototype's proof-side declarations (residue) verbatim below.

Frozen definitions and support lemmas re-exported here: `halfSpeed`, `pwClock`, `IsLocallyDecaying`, `HasLocalGeometry`.

Theorem anchors of this file, NOT re-exported (quarantine; the root `GMCTilings.lean` imports them): `ae_measurePCAF_eq_pwClock`, `ae_targetPath_eq_stopped_lbmPath`, `exists_retainedTilings`, `tendsto_prokhorovDist_of_stopped`. Use the
library proofs (`…_proof`) or the providers (`GMCTilings/Implementation/`, `…_impl`) instead.
-/

