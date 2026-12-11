import GMCTilings.Frozen.RadialProfile
import GMCTilings.Frozen.RadialPath
import GMCTilings.Frozen.ConePath
import GMCTilings.Frozen.RadialPart
import GMCTilings.Frozen.SphericalPart
import GMCTilings.Frozen.LgfRadialLaw
import GMCTilings.Frozen.SphericalLaw
import GMCTilings.Frozen.PathShift
import GMCTilings.Frozen.RecordLevel
import GMCTilings.Frozen.RecordMeasure
import GMCTilings.Frozen.ConeRadialLaw
import GMCTilings.Frozen.IsAlphaQuantumCone
import HigherDimLQGMetric.Frozen.NormLGFLawSpec
import HigherDimLQGMetric.Frozen.SphereAvgSpec
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# Thin module: `Prototype/Field`

The statement-level declarations of this former prototype (GST-ARCH; approved by ruling G20) are now frozen anchors, one per
file in `GMCTilings/Frozen/`, under the same names (packet GST-FROZEN, ruling G19; manifest
`GMCTilings/Frozen/frozen-anchors.json`). This module re-exports them, with the prototype modules it used to import, so that
imports of it keep compiling, and keeps the prototype's proof-side declarations (residue) verbatim below.

Frozen definitions and support lemmas re-exported here: `radialProfile`, `radialPath`, `conePath`, `radialPart`, `sphericalPart`, `lgfRadialLaw`, `sphericalLaw`, `pathShift`, `recordLevel`, `recordMeasure`, `coneRadialLaw`, `IsAlphaQuantumCone`.

Theorem anchors of this file, NOT re-exported (quarantine; the root `GMCTilings.lean` imports them): none. Use the
library proofs (`…_proof`) or the providers (`GMCTilings/Implementation/`, `…_impl`) instead.
-/

