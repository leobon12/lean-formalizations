import GMCTilings.Frozen.Config
import GMCTilings.Frozen.IsPoissonLaw
import GMCTilings.Frozen.PppLaw
import GMCTilings.Frozen.IsCoxGiven
import Mathlib

/-!
# Thin module: `Prototype/PointProcess`

The statement-level declarations of this former prototype (GST-ARCH; approved by ruling G20) are now frozen anchors, one per
file in `GMCTilings/Frozen/`, under the same names (packet GST-FROZEN, ruling G19; manifest
`GMCTilings/Frozen/frozen-anchors.json`). This module re-exports them, with the prototype modules it used to import, so that
imports of it keep compiling, and keeps the prototype's proof-side declarations (residue) verbatim below.

Frozen definitions and support lemmas re-exported here: `Config`, `IsPoissonLaw`, `pppLaw`, `IsCoxGiven`.

Theorem anchors of this file, NOT re-exported (quarantine; the root `GMCTilings.lean` imports them): none. Use the
library proofs (`…_proof`) or the providers (`GMCTilings/Implementation/`, `…_impl`) instead.
-/

