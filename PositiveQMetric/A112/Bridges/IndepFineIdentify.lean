import PositiveQMetric.Bridges.IndepFineIdentify
import PositiveQMetric.S11.Prop112Allowed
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

/-! PR-SV-11 round 8 (ruling Q27): the declarations of `PositiveQMetric.Bridges.IndepFineIdentify` that depend on
`S11Prop112`, restated for the allowed-cutoff form `S11Prop112A` (suffix `A`). Generated
copy; proofs unchanged except for the renaming. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal
open HigherDimLQGMetric (addFun ofCont)

namespace PositiveQMetric.Bridges

open Assembly S11

variable {p : Parameters} {ε : ℕ → Scale} {I2 : S11Prop112A p ε} {I8 : S11Prop82 p ε}

/-- The fine-coordinate array at scale `s`, dense index `j`, polycube `V`, rational pair. -/
def fineArrayAtA (Y : FIdx p.d → ℝ≥0∞) (s : ℕ) (U : Set (Space p.d)) (N : ℕ)
    (pq : (Fin p.d → ℚ) × (Fin p.d → ℚ)) (m : ℕ) : ℝ≥0∞ :=
  ⨅ V : BufferPolycube U (HigherDimLFPP.ratPt pq.1) (HigherDimLFPP.ratPt pq.2),
    Y (s, coarseIdx (0 : C(Space p.d, ℝ)) N m, V.1, pq.1, pq.2)

/-- The limit along `m` (as a `liminf`, measurable in the coordinates). -/
def fineArrayLimA (Y : FIdx p.d → ℝ≥0∞) (s : ℕ) (U : Set (Space p.d)) (N : ℕ)
    (pq : (Fin p.d → ℚ) × (Fin p.d → ℚ)) : ℝ≥0∞ :=
  liminf (fun m => fineArrayAtA Y s U N pq m) atTop

theorem measurable_fineArrayLimA (s : ℕ) (U : Set (Space p.d)) (N : ℕ)
    (pq : (Fin p.d → ℚ) × (Fin p.d → ℚ)) :
    Measurable (fun Y : FIdx p.d → ℝ≥0∞ => fineArrayLimA Y s U N pq) := by
  unfold fineArrayLimA fineArrayAtA
  exact Measurable.liminf fun m => Measurable.iInf fun V => measurable_pi_apply _

namespace SrcCouplingA

variable (C : SrcCouplingA p ε I2 I8)

/-- **SV-12.13 for the coarse-deleted fine metric on the coupling.** Almost surely, for every
scale, bounded rational polycube and rational pair in it, the `e^{−ξ G_s}`-weighted intrinsic
distance of the Borel limit metric is the limit of the buffer's own limiting fine coordinates at
the dense indices approximating `0`. -/
theorem ae_fineArrayA (hε : Tendsto ε atTop smallScales) (k₀ : ℕ)
    (hgood : ∀ᵐ x ∂C.P, C.toPairing.base.Good k₀ x) :
    ∀ᵐ x ∂C.P, ∀ (s : ℕ) (U : RationalPolycube p.d) (N : ℕ), (∀ y ∈ U.openSet, ‖y‖ < N) →
      ∀ (pq : (Fin p.d → ℚ) × (Fin p.d → ℚ)), HigherDimLFPP.ratPt pq.1 ∈ U.openSet →
        HigherDimLFPP.ratPt pq.2 ∈ U.openSet →
        Tendsto (fun m => fineArrayAtA (C.fineLim x) s U.openSet N pq m) atTop
          (𝓝 ((C.toPairing.base.lfppBorelMetric x).toExtMetric.weightedDistOn
            (fun z => Real.exp (-p.ξ.1 * C.GlimA s x z)) U.openSet
            (HigherDimLFPP.ratPt pq.1, HigherDimLFPP.ratPt pq.2))) := by
  have hd : 0 < p.d := parameters_dim_pos p
  have hεφ : Tendsto (fun k => (ε (C.φ k)).1) atTop (𝓝 0) :=
    tendsto_comap_iff.mp (C.toPairing.base.tendsto_cutoff hε)
  filter_upwards [hgood, C.ae_fineA, C.ae_tendsto_GA, C.ae_tendsto_noise_fine] with
    x hx hfine hG hconv s U N hUN pq hp hq
  let ρr := C.toPairing.base.realizationAt k₀ x hx
  rw [C.toPairing.base.lfppBorelMetric_eq hx hd]
  have hlim := fineWeighted_tendsto_lim ρr hd p.ξ.1 p.ρ (fun k => ε (C.φ k)) hεφ
    (fun k => ⟨a p (ε (C.φ k)), a_pos p _⟩) (fun k => C.toPairing.base.hk k x)
    (fun k => C.toPairing.base.realizationAt_Dext_eq k₀ x hx k)
    (fun k => C.GkA s k x) (C.GlimA s x) (hG s) U.isOpen hUN pq.1 pq.2 hp hq
  refine hlim.congr fun m => ?_
  unfold fineArrayAtA
  refine iInf_congr fun V => ?_
  have hc := (continuous_apply (s, coarseIdx (0 : C(Space p.d, ℝ)) N m, V.1, pq.1, pq.2) |>.tendsto _).comp hconv.2
  refine Tendsto.liminf_eq (hc.congr fun k => ?_)
  change C.finek k x (s, coarseIdx (0 : C(Space p.d, ℝ)) N m, V.1, pq.1, pq.2) = _
  rw [hfine k]
  rfl

end SrcCouplingA

end PositiveQMetric.Bridges

