import PositiveQMetric.Interfaces.TransferAssembly
import PositiveQMetric.S11.Prop112Allowed
import PositiveQMetric.A112.Interfaces.TransferInputs
import PositiveQMetric.A112.Interfaces.TransferProjection
import PositiveQMetric.A112.S11.CubeCoordinates
import PositiveQMetric.A112.S11.LFPPAlmostSure
import PositiveQMetric.A112.S11.LFPPArray
import PositiveQMetric.A112.S11.LFPPCoupling
import PositiveQMetric.A112.S11.LFPPFieldFacts
import PositiveQMetric.A112.S11.LFPPRealization
import PositiveQMetric.A112.S12.BridgedLFPP
import PositiveQMetric.A112.S12.BridgedLFPPProbability

/-! PR-SV-11 round 8 (ruling Q27): the declarations of `PositiveQMetric.Interfaces.TransferAssembly` that depend on
`S11Prop112`, restated for the allowed-cutoff form `S11Prop112A` (suffix `A`). Generated
copy; proofs unchanged except for the renaming. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped ENNReal

namespace PositiveQMetric.Interfaces

open Assembly

attribute [local instance] epigraphBorel

variable {p : Parameters}

/-- **I13 from the §§12.1–12.4 inputs alone.** -/
theorem xfer_i13_holdsA (H : XferS11InputsA p) : ReferenceLawStatement p :=
  i13_holds p (I10DeterministicPointFinitenessInput_holdsA H) (I13CanonicalBoundedBallsInput_holdsA H)

/-- **I16 from the §§12.1–12.4 inputs alone.** -/
theorem xfer_i16_holdsA (H : XferS11InputsA p) : GeometryStatement p := by
  intro _ _ D hD
  refine i16_geometry_of_ae D ?_ (I10DeterministicPointFinitenessInput_holdsA H D hD)
  filter_upwards [xfer_ae_isLengthA H hD, I13CanonicalBoundedBallsInput_holdsA H D hD,
    xfer_ae_localIntrinsicRationalDensityA H hD] with h h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- **I10 from the §§12.1–12.4 inputs** and the architecture's I09 premise of `i10_holds`. -/
theorem xfer_i10_holdsA (H : XferS11InputsA p) (hfield : FieldDeterminationStatement p) :
    ReconstructionStatement p :=
  i10_holds p hfield (I10OriginalSpaceGoodInput_holdsA H) (I10DeterministicPointFinitenessInput_holdsA H)

/-- **Proposition 13.10 for the SV-11.2 enhanced limit** (the paper's own statement: "every
enhanced canonical subsequential metric is determined by `h`"): along every cutoff sequence
tending to zero, SOME enhanced coupling of the actual normalized LFPP arrays (SV-11.2,
`S11.S11LFPPCouplingA`) has its limiting metric almost surely equal to a Borel rule of its
limiting field. Owners: PR-SV-15 / IF-09 (SV-15.1–SV-15.6 and SV-12.18 on the enhanced coupling,
which must also retain the white noise), with PR-SV-11 for the coupling. -/
def XferEnhancedFieldDeterminationInputA (p : Parameters) : Prop :=
  ∀ (ε : ℕ → Scale), Tendsto ε atTop smallScales →
    ∃ (I2 : S11.S11Prop112A p ε) (I8 : S11.S11Prop82 p ε) (S : S11.S11LFPPCouplingA p ε I2 I8)
      (D : Rule p), BorelRule D ∧ ∀ᵐ ω ∂S.P, epi (D (S.hlim ω)) = S.epiLim ω

/-- **I09 from Proposition 13.10 on the enhanced limit** (assembly note 7 for I09): the Borel
version of the enhanced limit is a Borel version of EVERY raw coupled limit along the same
cutoffs, because `{(h, e) : e = epi (D h)}` is a Borel set of `Distribution × EpigraphFun` and the
two joint `(h, epi D)` laws agree (`xfer_projection_lawA`). No other input is used. -/
theorem xfer_i09_of_enhancedA (hEnh : XferEnhancedFieldDeterminationInputA p) :
    FieldDeterminationStatement p := by
  intro ε C hC
  obtain ⟨I2, I8, S, D, hDB, hSD⟩ := hEnh ε hC.1
  let G : Set (Distribution p.d × Appendix.EpigraphFun (Space p.d × Space p.d)) :=
    {x | epi (D x.1) = x.2}
  have hG : MeasurableSet G :=
    measurableSet_eq_fun ((by exact hDB : Measurable fun h => epi (D h)).comp measurable_fst)
      measurable_snd
  refine ⟨D, hDB, ?_⟩
  filter_upwards [xfer_transfer_measurableA S hC (G := G) (by exact hG) hSD] with ω hω
  have hω' : epi (D (C.field ω)) = epi (C.metric ω) := hω
  exact Subtype.ext (show (D (C.field ω)).1 = (C.metric ω).1 from
    congrArg (fun e : Appendix.EpigraphFun (Space p.d × Space p.d) => e.1) hω')

end PositiveQMetric.Interfaces

