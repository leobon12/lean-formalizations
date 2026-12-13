import HigherDimLFPP.Frozen.Rd
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Connected.Basic

/-!
# Frozen definition: `LocalMeasureNonexistence.Domain`

LM: `source/higher-dimensional-local-measure-nonexistence.pdf` (sha256 in `source/SHA256SUMS`), p. 1, Definition 1.1
("a domain `U ⊆ ℝ^d`", `.txt` l. 35); p. 2, Theorem 1.2 ("For each domain `U ⊆ ℝ^d`", "every deterministic subdomain",
l. 51, 60); p. 6, §4 ("Both `D∗` and `A` are domains when `d ≥ 2`", l. 307 — both are open in every dimension, and connected
exactly when `d ≥ 2`, so LM's domains are the connected open sets).

Whole-file definition anchor (manifest `LocalMeasureNonexistence/Frozen/frozen-anchors.json`; drafted by ST-LM; statement
audits AUD-STLM-1, AUD-STLM-2 (both PASS for `Domain`), `planning/audits/`). State: definition anchor (no proof hole);
author approval and freeze recorded in `planning/RULINGS.md`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LocalMeasureNonexistence

open HigherDimLFPP (Rd)

/-- **Domains of `ℝ^d`** (LM Definition 1.1, Theorem 1.2, §4): the connected open subsets of `ℝ^d`. Mathlib's
`IsConnected` includes nonemptiness. A *subdomain* of `U` (LM (2)) is a `V : Domain d` with `V.1 ≤ U.1`. -/
abbrev Domain (d : ℕ) : Type :=
  {U : TopologicalSpace.Opens (Rd d) // IsConnected (U : Set (Rd d))}

end LocalMeasureNonexistence
