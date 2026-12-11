import LBMHigherDim.Frozen.TwoSidedPath
import LBMHigherDim.Frozen.TwoSidedLBM
import LBMHigherDim.Frozen.EmbedLevelSet
import LBMHigherDim.Frozen.EmbedRadius
import LBMHigherDim.Frozen.RecenterScale
import LBMHigherDim.Prototype.LBM
import LBMHigherDim.Prototype.Cone
import Mathlib

/-!
# Thin module: `Prototype/ConeLBM`

The statement-level declarations of this former prototype (LBM-ARCH; approved by rulings L28, L29) are now frozen anchors,
one per file in `LBMHigherDim/Frozen/`, under the same names (packet LBM-FROZEN; manifest `LBMHigherDim/Frozen/frozen-anchors.json`).
This module re-exports the frozen definitions and support lemmas, with the prototype modules and upstream modules it used
to import, so that imports of it keep compiling, and keeps the prototype's proved non-anchor declarations verbatim below.

Frozen definitions and support lemmas re-exported here: `twoSidedPath`, `twoSidedLBM`, `embedLevelSet`, `embedRadius`, `recenterScale`.

Theorem anchors of this file, NOT re-exported (quarantine; the root `LBMHigherDim.lean` imports them): none.
Its `sorry` lemmas (proof-phase lemmas, bridges moved out of `Frozen/` by L29) are in the quarantined `LBMHigherDim.Prototype.Pending`.
Use the library proofs or the providers (`Implementation/`, `…_impl`) instead.
-/

