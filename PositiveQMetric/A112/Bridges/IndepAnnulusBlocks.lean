import PositiveQMetric.Bridges.IndepAnnulusBlocks
import PositiveQMetric.S11.Prop112Allowed
import PositiveQMetric.A112.Bridges.IndepFineIdentify
import PositiveQMetric.A112.Bridges.IndepNoiseKeeping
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
import PositiveQMetric.A112.S11.NoiseKeepingStage
import PositiveQMetric.A112.S12.BridgedLFPP
import PositiveQMetric.A112.S12.BridgedLFPPProbability

/-! PR-SV-11 round 8 (ruling Q27): the declarations of `PositiveQMetric.Bridges.IndepAnnulusBlocks` that depend on
`S11Prop112`, restated for the allowed-cutoff form `S11Prop112A` (suffix `A`). Generated
copy; proofs unchanged except for the renaming. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric Classical
open scoped ENNReal NNReal

namespace PositiveQMetric.Bridges

open Assembly S11 S14

variable {d : ℕ}

variable {p : Parameters} {ε : ℕ → Scale}

/-- **Per-annulus fine blocks on the noise-keeping coupling.** -/
def SrcCouplingA.annulusBlocksA {I2 : S11Prop112A p ε} {I8 : S11Prop82 p ε}
    (C : SrcCouplingA p ε I2 I8) (hε : Tendsto ε atTop smallScales) {g : ℕ}
    (hg : srcR p.d * (1 / 2 : ℝ) ^ g ≤ 1 / 8) :
    FineBlockLimit C.P
      (fun a : RatAnnulus p.d => e24Footprint (e24WorkRegion p.d) (1 / 64) a.center a.radius) :=
  fineBlockLimitOfNoiseCouplingA C _ (blkSel g) fun M κ hdisj =>
    srcModel_blocks_indep hε hg M κ hdisj

end PositiveQMetric.Bridges

