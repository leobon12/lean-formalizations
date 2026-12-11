import GMCTilings.Frozen.MollTest
import GMCTilings.Frozen.KappaMoll
import GMCTilings.Frozen.KappaSphere
import GMCTilings.Frozen.GmcApprox
import GMCTilings.Frozen.IsGMCLimit
import GMCTilings.Frozen.Gmc
import GMCTilings.Frozen.ConeMove
import HigherDimLQGMetric.Frozen.UnitSphereProb
import HigherDimLQGMetric.Frozen.RadialProfile
import HigherDimLQGMetric.Frozen.AddConst
import HigherDimLQGMetric.Frozen.AffineComp
import HigherDimLQGMetric.Field.Basic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Thin module: `Prototype/GMC`

The statement-level declarations of this former prototype (GST-ARCH; approved by ruling G20) are now frozen anchors, one per
file in `GMCTilings/Frozen/`, under the same names (packet GST-FROZEN, ruling G19; manifest
`GMCTilings/Frozen/frozen-anchors.json`). This module re-exports them, with the prototype modules it used to import, so that
imports of it keep compiling, and keeps the prototype's proof-side declarations (residue) verbatim below.

Frozen definitions and support lemmas re-exported here: `mollTest`, `kappaMoll`, `kappaSphere`, `gmcApprox`, `IsGMCLimit`, `gmc`, `coneMove`.

Theorem anchors of this file, NOT re-exported (quarantine; the root `GMCTilings.lean` imports them): none. Use the
library proofs (`…_proof`) or the providers (`GMCTilings/Implementation/`, `…_impl`) instead.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology
open scoped ENNReal

namespace GMCTilings

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
variable {d : ℕ}

/-- The vague limit is unique, so the choice in `gmc` is canonical. -/
theorem IsGMCLimit.unique {β : ℝ} {h : DistRd d} {μ μ' : Measure (Rd d)} (hμ : IsGMCLimit β h μ)
    (hμ' : IsGMCLimit β h μ') : μ = μ' := by
  have := hμ.1
  have := hμ'.1
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
  exact tendsto_nhds_unique (hμ.2 f f.continuous f.hasCompactSupport) (hμ'.2 f f.continuous f.hasCompactSupport)

theorem gmc_eq_of_isGMCLimit {β : ℝ} {h : DistRd d} {μ : Measure (Rd d)} (hμ : IsGMCLimit β h μ) : gmc β h = μ := by
  have hex : ∃ μ, IsGMCLimit β h μ := ⟨μ, hμ⟩
  unfold gmc
  simp only [hex, ↓reduceDIte]
  exact hex.choose_spec.unique hμ

end GMCTilings
