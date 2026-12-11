import GMCTilings.Frozen.Nuclei
import GMCTilings.Frozen.VoronoiCell
import GMCTilings.Frozen.VoronoiCond
import GMCTilings.Frozen.VoronoiPi
import GMCTilings.Frozen.RootNucleus
import GMCTilings.Frozen.RootRatio
import GMCTilings.Prototype.PointProcess
import BouRabeeGwynne.PaperObjects

/-!
# Thin module: `Prototype/Voronoi`

The statement-level declarations of this former prototype (GST-ARCH; approved by ruling G20) are now frozen anchors, one per
file in `GMCTilings/Frozen/`, under the same names (packet GST-FROZEN, ruling G19; manifest
`GMCTilings/Frozen/frozen-anchors.json`). This module re-exports them, with the prototype modules it used to import, so that
imports of it keep compiling, and keeps the prototype's proof-side declarations (residue) verbatim below.

Frozen definitions and support lemmas re-exported here: `nuclei`, `voronoiCell`, `voronoiCond`, `voronoiPi`, `rootNucleus`, `rootRatio`.

Theorem anchors of this file, NOT re-exported (quarantine; the root `GMCTilings.lean` imports them): none. Use the
library proofs (`…_proof`) or the providers (`GMCTilings/Implementation/`, `…_impl`) instead.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory
open scoped ENNReal

namespace GMCTilings

open BouRabeeGwynne
variable {d : ℕ}

/-- Voronoi cells are intersections of halfspaces, hence convex (compare `ParameterizedWalk.convex_voronoiSet`). -/
lemma convex_voronoiCell (S : Set (Euc d)) (v : Euc d) : Convex ℝ (voronoiCell S v) := by
  have : voronoiCell S v = ⋂ w ∈ S, {x | ‖x - v‖ ≤ ‖x - w‖} := by
    ext x; simp [voronoiCell]
  rw [this]
  refine convex_iInter₂ fun w _ => ?_
  have hs : {x : Euc d | ‖x - v‖ ≤ ‖x - w‖} =
      {x | inner ℝ (w - v) x ≤ (‖w‖ ^ 2 - ‖v‖ ^ 2) / 2} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_sub_sq_real, inner_sub_left,
      real_inner_comm x w, real_inner_comm x v]
    constructor <;> intro h <;> linarith
  rw [hs]
  exact convex_halfSpace_le (innerₗ (Euc d) (w - v)).isLinear _

lemma isClosed_voronoiCell (S : Set (Euc d)) (v : Euc d) : IsClosed (voronoiCell S v) := by
  have : voronoiCell S v = ⋂ w ∈ S, {x | ‖x - v‖ ≤ ‖x - w‖} := by
    ext x; simp [voronoiCell]
  rw [this]
  exact isClosed_biInter fun w _ => isClosed_le (by fun_prop) (by fun_prop)

end GMCTilings
