import LBMHigherDim.Field.SphereUnif

/-!
# Provider of the frozen theorem `ae_sphereAvg_continuous_lgf`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/AeSphereAvgContinuousLgf.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.ae_sphereAvg_continuous_lgf_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/Cone.lean` by `planning/tools/gen_frozen.py`), proved by `LBMHigherDim.ae_sphereAvg_continuous_lgf'` (`LBMHigherDim.Field.SphereUnif`, LBM-FIELD (L36)).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.ae_sphereAvg_continuous_lgf_impl` applied to the explicit binder names.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
variable {d : ℕ}

/-- SA#09 (S-21; ruling L22 (1)): for a whole-space LGF, a.s. HD's frozen `sphereAvg` is given by a convergent limit at EVERY
`(r, x)`, `r > 0`, and is jointly continuous there; so it is the jointly continuous version of L0.4(b) and L6's `𝔞`. -/
theorem ae_sphereAvg_continuous_lgf_impl {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistRd d} (hd : 2 ≤ d) (hh : IsWholeSpaceLGF h P) :
    ∀ᵐ ω ∂P, ContinuousOn (fun p : ℝ × Rd d => sphereAvg (h ω) p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ) ∧
      ∀ r > 0, ∀ x, Tendsto (fun n : ℕ => ∫ u, h ω (bumpTest n (x + r • u)) ∂(unitSphereProb d)) atTop
        (𝓝 (sphereAvg (h ω) r x)) :=
  by exact LBMHigherDim.ae_sphereAvg_continuous_lgf' hd hh

end LBMHigherDim
