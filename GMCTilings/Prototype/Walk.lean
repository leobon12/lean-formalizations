import GMCTilings.Frozen.JumpProb
import GMCTilings.Frozen.IsWalkLaw
import GMCTilings.Frozen.WalkTrajLaw
import GMCTilings.Frozen.PolyLine
import GMCTilings.Frozen.PolyLineEqOn
import GMCTilings.Frozen.ContinuousPolyLine
import GMCTilings.Frozen.InterpPath
import GMCTilings.Frozen.InterpWalkLaw
import GMCTilings.Frozen.AnnealedWalkLaw
import GMCTilings.Prototype.Voronoi
import ParameterizedWalk.Frozen.PathSpaceProkhorovDist
import ParameterizedWalk.Frozen.PathSpaceInstMeasurableSpace

/-!
# Thin module: `Prototype/Walk`

The statement-level declarations of this former prototype (GST-ARCH; approved by ruling G20) are now frozen anchors, one per
file in `GMCTilings/Frozen/`, under the same names (packet GST-FROZEN, ruling G19; manifest
`GMCTilings/Frozen/frozen-anchors.json`). This module re-exports them, with the prototype modules it used to import, so that
imports of it keep compiling, and keeps the prototype's proof-side declarations (residue) verbatim below.

Frozen definitions and support lemmas re-exported here: `jumpProb`, `IsWalkLaw`, `walkTrajLaw`, `polyLine`, `polyLine_eq_on`, `continuous_polyLine`, `interpPath`, `interpWalkLaw`, `annealedWalkLaw`.

Theorem anchors of this file, NOT re-exported (quarantine; the root `GMCTilings.lean` imports them): none. Use the
library proofs (`…_proof`) or the providers (`GMCTilings/Implementation/`, `…_impl`) instead.
-/

