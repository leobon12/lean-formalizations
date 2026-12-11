import PositiveQMetric.S12.BridgedLFPP
import PositiveQMetric.S11.Prop112Allowed
import PositiveQMetric.A112.S11.LFPPAlmostSure
import PositiveQMetric.A112.S11.LFPPArray
import PositiveQMetric.A112.S11.LFPPCoupling
import PositiveQMetric.A112.S11.LFPPFieldFacts
import PositiveQMetric.A112.S11.LFPPRealization

/-! PR-SV-11 round 8 (ruling Q27): the declarations of `PositiveQMetric.S12.BridgedLFPP` that depend on
`S11Prop112`, restated for the allowed-cutoff form `S11Prop112A` (suffix `A`). Generated
copy; proofs unchanged except for the renaming. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open S11 Assembly

attribute [local instance] epigraphBorel

namespace S11.S11LFPPCouplingA

variable {p : Parameters} {ε : ℕ → Scale} {I2 : S11Prop112A p ε} {I8 : S11Prop82 p ε}
variable (C : S11LFPPCouplingA p ε I2 I8)

/-- The retained limit joint code: the epigraph coordinate and its rational array. -/
def lfppJointCode (ω : C.Ω) : JointMetricCode p.d :=
  (C.epiLim ω, fun pq => C.epiLim ω (HigherDimLFPP.ratPt pq.1, HigherDimLFPP.ratPt pq.2))

theorem measurable_lfppJointCode : Measurable C.lfppJointCode := by
  have hev : ∀ z : Space p.d × Space p.d, Measurable fun ω => C.epiLim ω z := fun z =>
    (Appendix.EpigraphFun.lowerSemicontinuous_eval (X := Space p.d × Space p.d)).measurable.comp
      (C.measurable_epiLim.prodMk measurable_const)
  exact C.measurable_epiLim.prodMk (Measurable.of_eval fun pq => hev _)

end S11.S11LFPPCouplingA

end PositiveQMetric

