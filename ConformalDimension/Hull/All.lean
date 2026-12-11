import ConformalDimension.Hull.Basic
import ConformalDimension.Hull.Escape
import ConformalDimension.Hull.Hulls
import ConformalDimension.Hull.Bands
import ConformalDimension.Hull.Shells
import ConformalDimension.Hull.ThinBands
import ConformalDimension.Hull.Measurability

/-!
# Escape-level hulls (packet PA-1, blueprint A §A2; ruling C9): all modules

`Basic` (metric facts, geodesic maps, `dDiam`, the preconnected-frontier lemma), `Escape` (Definition E, E0–E6, E7(e)),
`Hulls` (`H°`, `H•`, `Σ`, E7–E10, `inRad`/`outRad`), `Bands` (Lemma 2.2′, `IsGoodBand`, Lemma 2.3′, `F_*`, `F̃`, (2.2)),
`Shells` (SH1–SH4), `ThinBands` (SH5–SH7), `Measurability` (Borel `F_*`, semicontinuity of the radii).
-/
