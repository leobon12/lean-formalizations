import LBMHigherDim.Prototype.DMS
import LBMHigherDim.Field.SphereUnif

/-!
# Provider of the frozen theorem `ae_tendstoUniformlyOn_sphereAvgSeq_lgf`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/AeTendstoUniformlyOnSphereAvgSeqLgf.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.ae_tendstoUniformlyOn_sphereAvgSeq_lgf_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/DMS.lean` by `planning/tools/gen_frozen.py`), proved by `HigherDimLQGMetric.IsWholeSpaceLGF.ae_tendstoUniformlyOn_sphereAvgSeq` (`['LBMHigherDim.Prototype.DMS', 'LBMHigherDim.Field.SphereUnif']`, LBM-FIELD (L36; `Copy.sphereAvgSeq` is `HigherDimLQGMetric.sphereAvgSeq` by `rfl`)).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.ae_tendstoUniformlyOn_sphereAvgSeq_lgf_impl` applied to the explicit binder names.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
variable {d : ℕ}

/-- **Lemma L4.4a**: a.s. the mollified sphere averages of a whole-space LGF converge uniformly on every compact subset of
`(0,∞) × ℝ^d` (FIELD's `IsWholeSpaceLGF.ae_tendstoUniformlyOn_sphereAvgSeq` is the provider candidate). -/
theorem ae_tendstoUniformlyOn_sphereAvgSeq_lgf_impl {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistRd d} (hd : 2 ≤ d) (hh : IsWholeSpaceLGF h P) :
    ∀ᵐ ω ∂P, ∀ K : Set (ℝ × Rd d), IsCompact K → K ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ →
      TendstoUniformlyOn (fun (n : ℕ) (p : ℝ × Rd d) => Copy.sphereAvgSeq (h ω) p.1 p.2 n)
        (fun p => sphereAvg (h ω) p.1 p.2) atTop K :=
  by exact HigherDimLQGMetric.IsWholeSpaceLGF.ae_tendstoUniformlyOn_sphereAvgSeq hd hh

end LBMHigherDim
