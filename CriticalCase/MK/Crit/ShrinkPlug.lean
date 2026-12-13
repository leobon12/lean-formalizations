import CriticalCase.MK.Crit.Shrink
import CriticalCase.MK.Crit.TreePlug
import CriticalCase.Chaos.BarrierPlug
import CriticalCase.MK.Gauss.Comparison

/-!
# KTH-2, unconditional

The KTH-2 plan headline `shrinkAt_crit` (PACKETS-MK.md, block KTH-2; SigsB) from the conditional `shrinkAt_crit_of`
(P-MK-KTH-2) with the landed headlines of BAR (`prob_barrier_compl_le`, PLUG-2), KTH-1 (`lintegral_treeHtInfM_rpow_le`,
PLUG-4) and OT (`lintegral_exp_sup_killed_le`). The term is the one rehearsed in `planning/drafts/P-MK-KTH-2/PlugIn.lean`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.MK.Crit

open MinkowskiContent HigherDimLQGMetric

variable {d : ℕ}

/-- KTH-2: the critical shrinking, in MK-A's interface form (every `m ≥ 2`). -/
theorem shrinkAt_crit [NeZero d] (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ γ D) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) : ShrinkAt P W D :=
  shrinkAt_crit_of CriticalCase.Chaos.prob_barrier_compl_le lintegral_treeHtInfM_rpow_le
    CriticalCase.MK.Gauss.lintegral_exp_sup_killed_le hd hγ hγd hξ hD hW

end CriticalCase.MK.Crit
