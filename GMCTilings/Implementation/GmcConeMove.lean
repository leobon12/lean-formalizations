import GMCTilings.Spec.Held

/-!
# Provider of the frozen theorem `gmc_coneMove`

Implementation module of the theorem anchor `GMCTilings/Frozen/GmcConeMove.lean` (packet GST-FROZEN). It declares
`GMCTilings.gmc_coneMove_impl` with the frozen statement verbatim (copied from `GMCTilings/Prototype/Statement.lean` by
`planning/tools/gen_frozen.py`), proved by `GMCTilings.gmc_coneMove_proof` (`GMCTilings.Spec.Held`, GST-SPEC (GST-W4)). It imports library modules only, never the anchor.
Sealing (orchestrator): the anchor's body becomes `by exact GMCTilings.gmc_coneMove_impl`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
variable {d : ℕ}

/-- (1.6), deterministic and simultaneous in `(z, r, b)` (T3 (D1)). -/
theorem gmc_coneMove_impl {β Q : ℝ} (z : Euc d) {r : ℝ} (hr : 0 < r) (b : ℝ) (h : DistRd d)
    (hh : ∃ μ, IsGMCLimit β h μ) :
    IsGMCLimit β (coneMove Q z r b h)
      ((ENNReal.ofReal (Real.exp (β * b) * r ^ (β * Q - β ^ 2 / 2 - d))) •
        (gmc β h).map (fun x => r⁻¹ • (x - z))) :=
  by apply GMCTilings.gmc_coneMove_proof <;> assumption

end GMCTilings
