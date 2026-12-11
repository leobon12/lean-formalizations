import PositiveQMetric.S15.BridgedNoiseKernel
import PositiveQMetric.S11.Prop112Allowed
import PositiveQMetric.A112.Interfaces.I09Close
import PositiveQMetric.A112.Interfaces.TransferAssembly
import PositiveQMetric.A112.Interfaces.TransferInputs
import PositiveQMetric.A112.Interfaces.TransferProjection
import PositiveQMetric.A112.S11.CubeCoordinates
import PositiveQMetric.A112.S11.FieldPairings
import PositiveQMetric.A112.S11.FieldPairingsAssembly
import PositiveQMetric.A112.S11.LFPPAlmostSure
import PositiveQMetric.A112.S11.LFPPArray
import PositiveQMetric.A112.S11.LFPPCoupling
import PositiveQMetric.A112.S11.LFPPFieldFacts
import PositiveQMetric.A112.S11.LFPPRealization
import PositiveQMetric.A112.S11.NoiseKeeping
import PositiveQMetric.A112.S11.NoiseKeepingHstage
import PositiveQMetric.A112.S11.NoiseKeepingHstageFinal
import PositiveQMetric.A112.S11.NoiseKeepingStage
import PositiveQMetric.A112.S12.BridgedLFPP
import PositiveQMetric.A112.S12.BridgedLFPPProbability

/-! PR-SV-11 round 8 (ruling Q27): the declarations of `PositiveQMetric.S15.BridgedNoiseKernel` that depend on
`S11Prop112`, restated for the allowed-cutoff form `S11Prop112A` (suffix `A`). Generated
copy; proofs unchanged except for the renaming. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

open Assembly S11 Interfaces

attribute [local instance] epigraphBorel lscMetricTopology lscMetricMeasurable

variable {p : Parameters} {ε : ℕ → Scale} {I2 : S11Prop112A p ε} {I8 : S11Prop82 p ε}
  {N : S11NoiseModel p}

/-- The retained rational array of the limit metric, on the noise-keeping coupling's space
(`limitArray` of the projected coupling). -/
def lfppArrayA (C : S11LFPPNoiseCouplingA p ε I2 I8 N) (x : S11NSpace p.d I8.Core N.J) :
    S12.RationalPairArray p.d :=
  C.toPairing.base.limitArray x

theorem measurable_lfppArrayA (C : S11LFPPNoiseCouplingA p ε I2 I8 N) :
    Measurable (lfppArrayA C) :=
  C.toPairing.base.measurable_limitArray

/-- **The regular conditional law of the limit metric given the limiting noise**, on a
noise-keeping coupling. The metric is coded by its rational array; the Borel limit metric is
`S12.borelMetricOfArray (limitArray ω)` (`lfppBorelMetric`). -/
def lfppMetricKernelA (C : S11LFPPNoiseCouplingA p ε I2 I8 N) :
    Kernel (ℕ → ℝ) (S12.RationalPairArray p.d) :=
  condDistrib (lfppArrayA C) C.noiseLim C.P

instance lfppMetricKernel_markovA (C : S11LFPPNoiseCouplingA p ε I2 I8 N) :
    IsMarkovKernel (lfppMetricKernelA C) := by
  unfold lfppMetricKernelA
  infer_instance

/-- Interface I09's `I09StageInputA` holds on the noise-keeping coupling of the source model. -/
theorem src_i09StageInputA (H : XferS11InputsA p) (hε : Tendsto ε atTop smallScales)
    (C : SrcCouplingA p ε I2 I8) : I09StageInputA C :=
  SrcCouplingA.lfpp_stageConditionalProductInputA C H.hQ hε H.I1 H.I2c (pointMoment_of_internal H.I3)

/-- The replica input for the source model's couplings (PR-SV-14's `I09ReplicaDenseInputA`). -/
def I09SrcReplicaInputA (p : Parameters) : Prop :=
  ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales →
    ∀ (I2 : S11Prop112A p ε) (I8 : S11Prop82 p ε) (C : SrcCouplingA p ε I2 I8),
      I09ReplicaDenseInputA C

/-- Interface I09's `I09CloseInputA` from the replica input alone (model: the source model). -/
theorem i09CloseInput_of_src_replicaA (H : XferS11InputsA p) (hrep : I09SrcReplicaInputA p) :
    I09CloseInputA p :=
  fun ε hε I2 I8 => ⟨srcModel p ε, fun C => ⟨src_i09StageInputA H hε C, hrep ε hε I2 I8 C⟩⟩

/-- **I09 (`FieldDeterminationStatement`)** from the same two inputs. -/
theorem i09_holds_srcA (p : Parameters) (H : XferS11InputsA p) (hrep : I09SrcReplicaInputA p) :
    FieldDeterminationStatement p :=
  i09_holds_closeA p H (i09CloseInput_of_src_replicaA H hrep)

end PositiveQMetric.S15

