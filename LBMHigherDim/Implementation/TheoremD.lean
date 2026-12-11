import LBMHigherDim.Cone.TheoremD

/-!
# Provider of the frozen theorem `theoremD`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/TheoremD.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.theoremD_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/TierC.lean` by `planning/tools/gen_frozen.py`), proved by `LBMHigherDim.theoremD'` (`LBMHigherDim.Cone.TheoremD`, LBM-CONE (L52)).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.theoremD_impl` applied to the explicit binder names.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)
variable {d : ℕ}

/-- **Theorem D** (LBM-D, normalized at `z`, ruling L13): `h^{σ_b,b}|_{B(0,R)} → h⋆|_{B(0,R)}` in total variation. -/
theorem theoremD_impl (hd : Even d) (hd2 : 2 ≤ d) {γ : ℝ} (hγ : Subcritical d γ) {β : ℝ} (hβ : β < GMCTilings.coupling d γ)
    (z : Rd d) {R : ℝ} (hR : 0 < R) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistRd d} (hh : IsNormalizedLGF h P) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {hs : Ω' → DistRd d} (hcone : GMCTilings.IsAlphaQuantumCone d β (GMCTilings.coupling d γ - β) hs P') :
    Tendsto (fun b : ℝ => tvDist
      (P.map fun ω => restrictTo (ballOpens d R) (zoomField (GMCTilings.coupling d γ) β z
        (zoomPassage (GMCTilings.coupling d γ) β z b (h ω)) b (h ω)))
      (P'.map fun ω => restrictTo (ballOpens d R) (hs ω))) atTop (𝓝 0) :=
  by exact LBMHigherDim.theoremD' hd hd2 hγ hβ z hR hh hcone

end LBMHigherDim
