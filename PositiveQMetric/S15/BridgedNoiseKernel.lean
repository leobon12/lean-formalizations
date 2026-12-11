import PositiveQMetric.S11.NoiseKeepingHstageFinal
import PositiveQMetric.Interfaces.I09Close
import PositiveQMetric.Appendix.A78

/-!
# The regular conditional law of the limit metric given the noise (Prop. 12.17 → Prop. 13.10)

§§12.1–12.4 round 6 (PR-SV-11, c0da38263) proves, on the noise-keeping coupling of the white-noise
source model (`S11.SrcCoupling`), S12's finite-stage products given the limiting noise
(`lfpp_stageConditionalProductInput`) and Proposition 12.17 in conditional-independence form.
Proposition 13.10 consumes 12.17 after disintegration, under the regular conditional law of the
metric given the noise (`DisjointOpenConditionalProductInput`). This file builds that law and
the kernel form.

* `ae_fiber_condDistrib_of_ae`: an almost-sure property of a Polish-valued code passes to almost
  every fiber of its regular conditional law given `W`; the property need not be measurable.
  The image of a measurable good set is analytic (`MeasurableSet.analyticSet_image`), hence
  null-measurable (A.8 / `analyticSet_um`).
* `lfppMetricKernel C = condDistrib limitArray noiseLim P`: the regular conditional law of the
  limit metric given the limiting noise. The metric is coded by its rational array (standard
  Borel), from which it is the 12.18 decoder `S12.borelMetricOfArray` (`lfppBorelMetric`).
* **`lfpp_disjointOpenConditionalProductInput`**: S15's `DisjointOpenConditionalProductInput` for
  this law, from S11's stage products, S15's `disjointOpenConditionalProductInput_of_stages`, A.2
  and a.s. continuity of the metric points.
* `src_i09StageInput`, `src_i09_product`: the same for I09's kernel of the sample point
  (`Interfaces.i09CloseKernel`); interface I09's `I09StageInput` holds for the source model.
* **Proposition 13.10 / I09's chain with the product discharged**: `i09_close_coupling_src`,
  `i09CloseInput_of_src_replica`, `i09_close_src`, `i09_holds_src` keep only the replica input
  (SV-14.18 on the conditional replicas, PR-SV-14). `lfpp_metricKernel_dirac` gives
  Proposition 13.10 in kernel form: almost surely the regular conditional law of the limit metric
  given the noise is a point mass at a Borel function of the noise.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

open Assembly S11 Interfaces

attribute [local instance] epigraphBorel lscMetricTopology lscMetricMeasurable

/-! ### Almost-sure properties on the fibers of a regular conditional law -/

/-- **Fiber transfer.** If `prop (X ω)` holds almost surely, then for almost every `w`, `prop`
holds almost surely under the regular conditional law of `X` given `W = w`. `prop` need not be
measurable: a measurable good set has an analytic, hence universally measurable, image. -/
theorem ae_fiber_condDistrib_of_ae {Ω S Y : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace S] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [Nonempty Y] (μ : Measure Ω) [IsProbabilityMeasure μ] {W : Ω → S} (hW : Measurable W)
    {X : Ω → Y} (hX : Measurable X) {prop : Y → Prop} (hprop : ∀ᵐ ω ∂μ, prop (X ω)) :
    ∀ᵐ w ∂μ.map W, ∀ᵐ y ∂condDistrib X W μ w, prop y := by
  obtain ⟨N, hNsup, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hprop)
  have hG : ∀ ω ∈ Nᶜ, prop (X ω) := fun ω hω => by
    by_contra h
    exact hω (hNsup h)
  have hA : AnalyticSet (X '' Nᶜ) := hNm.compl.analyticSet_image hX
  have hAn : NullMeasurableSet (X '' Nᶜ) (μ.map X) :=
    SupercriticalConformalCovariance.Selection.analyticSet_um hA (μ.map X) inferInstance
  obtain ⟨T, hTA, hTm, hTeq⟩ := hAn.exists_measurable_subset_ae_eq
  have h1 : ∀ᵐ ω ∂μ, X ω ∈ T := by
    have hiff : ∀ᵐ ω ∂μ, (X ω ∈ T ↔ X ω ∈ X '' Nᶜ) :=
      ae_of_ae_map hX.aemeasurable hTeq.mem_iff
    have hNc : ∀ᵐ ω ∂μ, ω ∉ N := measure_eq_zero_iff_ae_notMem.mp hN0
    filter_upwards [hiff, hNc] with ω h h'
    exact h.mpr ⟨ω, h', rfl⟩
  have h2 : ∀ᵐ z ∂μ.map (fun ω => (W ω, X ω)), z.2 ∈ T :=
    (ae_map_iff (hW.prodMk hX).aemeasurable (hTm.preimage measurable_snd)).mpr h1
  rw [← compProd_map_condDistrib (μ := μ) hW.aemeasurable hX.aemeasurable] at h2
  filter_upwards [Measure.ae_ae_of_ae_compProd h2] with w hw
  filter_upwards [hw] with y hy
  obtain ⟨ω, hω, rfl⟩ := hTA hy
  exact hG ω hω

/-! ### The regular conditional law of the limit metric given the limiting noise -/

/-- Bounded intrinsic codes of the decoded metric are measurable in the rational array (A.2). -/
theorem measurable_borelMetricOfArray_intrinsic {d : ℕ} {V : Set (Space d)} (hV : IsOpen V)
    (hb : Bornology.IsBounded V) :
    Measurable fun a : S12.RationalPairArray d =>
      S12.Backward.intrinsicRationalArray (S12.borelMetricOfArray a).toExtMetric V := by
  have hdec : Measurable (S12.borelMetricOfArray (d := d)) := by
    change Measurable[_, @borel _ (TopologicalSpace.induced S12.Backward.metricAsEpigraph
      inferInstance)] S12.borelMetricOfArray
    rw [borel_comap, measurable_comap_iff]
    exact S12.measurable_borelMetricOfArray
  exact (measurable_intrinsicRationalArray_bounded hV hb).comp hdec

variable {p : Parameters} {ε : ℕ → Scale} {I2 : S11Prop112 p ε} {I8 : S11Prop82 p ε}
  {N : S11NoiseModel p}

/-- The retained rational array of the limit metric, on the noise-keeping coupling's space
(`limitArray` of the projected coupling). -/
def lfppArray (C : S11LFPPNoiseCoupling p ε I2 I8 N) (x : S11NSpace p.d I8.Core N.J) :
    S12.RationalPairArray p.d :=
  C.toPairing.base.limitArray x

theorem measurable_lfppArray (C : S11LFPPNoiseCoupling p ε I2 I8 N) :
    Measurable (lfppArray C) :=
  C.toPairing.base.measurable_limitArray

/-- **The regular conditional law of the limit metric given the limiting noise**, on a
noise-keeping coupling. The metric is coded by its rational array; the Borel limit metric is
`S12.borelMetricOfArray (limitArray ω)` (`lfppBorelMetric`). -/
def lfppMetricKernel (C : S11LFPPNoiseCoupling p ε I2 I8 N) :
    Kernel (ℕ → ℝ) (S12.RationalPairArray p.d) :=
  condDistrib (lfppArray C) C.noiseLim C.P

instance lfppMetricKernel_markov (C : S11LFPPNoiseCoupling p ε I2 I8 N) :
    IsMarkovKernel (lfppMetricKernel C) := by
  unfold lfppMetricKernel
  infer_instance

/-- The joint law of (limiting noise, limit array) disintegrates along `lfppMetricKernel`. -/
theorem lfppMetricKernel_joint (C : S11LFPPNoiseCoupling p ε I2 I8 N) :
    C.P.map (fun ω => (C.noiseLim ω, lfppArray C ω)) =
      C.P.map C.noiseLim ⊗ₘ lfppMetricKernel C :=
  (compProd_map_condDistrib (μ := C.P) C.measurable_noiseLim.aemeasurable
    (measurable_lfppArray C).aemeasurable).symm

/-- **Proposition 12.17 in the form of Proposition 13.10** for the actual LFPP limit: under
the regular conditional law of the limit metric given the limiting noise, the actual intrinsic
codes on pairwise disjoint open sets are independent, for almost every noise value. Inputs:
`0 < Q` and Theorem 11.1(1)–(3) (§10), through S11's stage products. -/
theorem lfpp_disjointOpenConditionalProductInput (C : SrcCoupling p ε I2 I8) (hQ : 0 < Q p)
    (hε : Tendsto ε atTop smallScales) (I1 : S11NormalizerRatioLFPP p)
    (I2c : S11InverseCrossingLFPP p) (I3 : S11PointMomentLFPP p) :
    DisjointOpenConditionalProductInput (C.P.map C.noiseLim) (lfppMetricKernel C)
      (fun a => (S12.borelMetricOfArray a).toExtMetric) := by
  have hW : Measurable C.noiseLim := C.measurable_noiseLim
  have hX := measurable_lfppArray C
  have hcont : ∀ᵐ w ∂C.P.map C.noiseLim, ∀ᵐ a ∂lfppMetricKernel C w,
      Continuous (S12.borelMetricOfArray a).toExtMetric.val :=
    ae_fiber_condDistrib_of_ae C.P hW hX
      (prop := fun a => Continuous (S12.borelMetricOfArray a).toExtMetric.val)
      (C.toPairing.base.ae_continuous_lfppBorelMetric hQ hε I1 I2c I3)
  have hstage : StageConditionalProductInput C.P C.noiseLim hW (lfppArray C)
      (fun a => (S12.borelMetricOfArray a).toExtMetric) :=
    SrcCoupling.lfpp_stageConditionalProductInput C hQ hε I1 I2c I3
  exact disjointOpenConditionalProductInput_of_stages C.P hW hX (lfppMetricKernel C)
    (lfppMetricKernel_joint C) _ (fun V hV hb => measurable_borelMetricOfArray_intrinsic hV hb)
    hcont hstage

/-- **Proposition 12.17 in kernel form along every cutoff sequence.** From the §§8, 10–11
bundle: for every cutoff sequence and Proposition 11.2 / 8.2 data, the source model's
noise-keeping coupling exists, and the regular conditional law of its limit metric given the
limiting noise satisfies `DisjointOpenConditionalProductInput`. -/
theorem lfpp_disjointOpenConditionalProductInput_bundle (H : XferS11Inputs p)
    (hε : Tendsto ε atTop smallScales) (I2 : S11Prop112 p ε) (I8 : S11Prop82 p ε) :
    ∃ C : SrcCoupling p ε I2 I8,
      DisjointOpenConditionalProductInput (C.P.map C.noiseLim) (lfppMetricKernel C)
        (fun a => (S12.borelMetricOfArray a).toExtMetric) := by
  obtain ⟨C⟩ := exists_lfppNoiseCoupling I2 I8 (srcModel p ε)
  exact ⟨C, lfpp_disjointOpenConditionalProductInput C H.hQ hε H.I1 H.I2c
    (pointMoment_of_internal H.I3)⟩

/-! ### Interface I09's kernel of the sample point -/

/-- Interface I09's `I09StageInput` holds on the noise-keeping coupling of the source model. -/
theorem src_i09StageInput (H : XferS11Inputs p) (hε : Tendsto ε atTop smallScales)
    (C : SrcCoupling p ε I2 I8) : I09StageInput C :=
  SrcCoupling.lfpp_stageConditionalProductInput C H.hQ hε H.I1 H.I2c (pointMoment_of_internal H.I3)

/-- `DisjointOpenConditionalProductInput` for I09's regular conditional law of the sample point
given the limiting noise (`i09CloseKernel`), on the source model's coupling. -/
theorem src_i09_product (H : XferS11Inputs p) (hε : Tendsto ε atTop smallScales)
    (C : SrcCoupling p ε I2 I8) :
    DisjointOpenConditionalProductInput (C.P.map C.noiseLim) (i09CloseKernel C)
      (fun m => (i09CloseCode C m).toExtMetric) := by
  have := i09_nonempty_space C
  have hW : Measurable C.noiseLim := C.measurable_noiseLim
  have hjoint : C.P.map (fun x => (C.noiseLim x, id x)) =
      C.P.map C.noiseLim ⊗ₘ i09CloseKernel C :=
    (compProd_map_condDistrib hW.aemeasurable aemeasurable_id).symm
  have hcont : ∀ᵐ w ∂C.P.map C.noiseLim, ∀ᵐ m ∂i09CloseKernel C w,
      Continuous (i09CloseCode C m).toExtMetric.val := by
    filter_upwards [i09_ae_fiber C.P hW (i09_close_facts H hε C)] with w hw
    filter_upwards [hw] with m hm
    exact sv12_continuous_val _ hm.2.1
  exact disjointOpenConditionalProductInput_of_stages C.P hW measurable_id (i09CloseKernel C)
    hjoint (fun m => (i09CloseCode C m).toExtMetric) (i09_close_measurable_intrinsic C) hcont
    (src_i09StageInput H hε C)

/-! ### Proposition 13.10 / I09's chain with the product discharged -/

/-- **Proposition 13.10 on the source model's noise-keeping coupling**, with the stage products
proved: only SV-14.18 on the conditional replicas (`I09ReplicaDenseInput`) and the §§8, 10–11
bundle remain. -/
theorem i09_close_coupling_src (H : XferS11Inputs p) (hε : Tendsto ε atTop smallScales)
    (C : SrcCoupling p ε I2 I8) (hrep : I09ReplicaDenseInput C) :
    ∃ D : Rule p, BorelRule D ∧
      ∀ᵐ x ∂C.toPairing.base.P, epi (D (C.toPairing.base.hlim x)) = C.toPairing.base.epiLim x :=
  i09_close_coupling H hε C (src_i09StageInput H hε C) hrep

/-- The replica input for the source model's couplings (PR-SV-14's `I09ReplicaDenseInput`). -/
def I09SrcReplicaInput (p : Parameters) : Prop :=
  ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales →
    ∀ (I2 : S11Prop112 p ε) (I8 : S11Prop82 p ε) (C : SrcCoupling p ε I2 I8),
      I09ReplicaDenseInput C

/-- Interface I09's `I09CloseInput` from the replica input alone (model: the source model). -/
theorem i09CloseInput_of_src_replica (H : XferS11Inputs p) (hrep : I09SrcReplicaInput p) :
    I09CloseInput p :=
  fun ε hε I2 I8 => ⟨srcModel p ε, fun C => ⟨src_i09StageInput H hε C, hrep ε hε I2 I8 C⟩⟩

/-- **`XferEnhancedFieldDeterminationInput` (Proposition 13.10 on the SV-11.2 enhanced limit)**
from the §§8, 10–11 bundle and the replica input only. -/
theorem i09_close_src (p : Parameters) (H : XferS11Inputs p) (hrep : I09SrcReplicaInput p) :
    XferEnhancedFieldDeterminationInput p :=
  i09_close p H (i09CloseInput_of_src_replica H hrep)

/-- **I09 (`FieldDeterminationStatement`)** from the same two inputs. -/
theorem i09_holds_src (p : Parameters) (H : XferS11Inputs p) (hrep : I09SrcReplicaInput p) :
    FieldDeterminationStatement p :=
  i09_holds_close p H (i09CloseInput_of_src_replica H hrep)

/-- **Proposition 13.10 in kernel form.** On the source model's coupling, almost surely in the
noise, the regular conditional law of the limit metric (its rational array) given the limiting
noise is a point mass at `F w`, for one Borel `F`. -/
theorem lfpp_metricKernel_dirac (H : XferS11Inputs p) (hε : Tendsto ε atTop smallScales)
    (C : SrcCoupling p ε I2 I8) (hrep : I09ReplicaDenseInput C) :
    ∃ F : (ℕ → ℝ) → S12.RationalPairArray p.d, Measurable F ∧
      ∀ᵐ w ∂C.P.map C.noiseLim, lfppMetricKernel C w = Measure.dirac (F w) := by
  have hd : 0 < p.d := by have := p.dimension; omega
  obtain ⟨F, hF, hgraph⟩ := i09_close_graph H hε C (src_i09StageInput H hε C) hrep
  obtain ⟨k₀, hgood⟩ := i09_close_good H hε C
  have hAeq : (fun x => (C.noiseLim x, lfppArray C x)) =ᵐ[C.P]
      fun x => (C.noiseLim x, i09CloseArray C x) := by
    filter_upwards [hgood] with x hx
    obtain ⟨hx, hcx⟩ := hx
    refine Prod.ext rfl (funext fun pq => ?_)
    change C.toPairing.base.epiLim x _ = (i09CloseCode C x).toExtMetric _
    rw [hcx]
    exact (C.toPairing.base.realizationAt_metric k₀ x hx hd _).symm
  have hdet : C.P.map C.noiseLim ⊗ₘ lfppMetricKernel C =
      C.P.map C.noiseLim ⊗ₘ Kernel.deterministic F hF := by
    rw [← lfppMetricKernel_joint C, Measure.map_congr hAeq, hgraph,
      Measure.compProd_deterministic hF]
  refine ⟨F, hF, ?_⟩
  filter_upwards [Kernel.ae_eq_of_compProd_eq hdet] with w hw
  rw [hw, Kernel.deterministic_apply]

end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.ae_fiber_condDistrib_of_ae
#print axioms PositiveQMetric.S15.measurable_borelMetricOfArray_intrinsic
#print axioms PositiveQMetric.S15.lfppMetricKernel_joint
#print axioms PositiveQMetric.S15.lfpp_disjointOpenConditionalProductInput
#print axioms PositiveQMetric.S15.lfpp_disjointOpenConditionalProductInput_bundle
#print axioms PositiveQMetric.S15.src_i09StageInput
#print axioms PositiveQMetric.S15.src_i09_product
#print axioms PositiveQMetric.S15.i09_close_coupling_src
#print axioms PositiveQMetric.S15.i09CloseInput_of_src_replica
#print axioms PositiveQMetric.S15.i09_close_src
#print axioms PositiveQMetric.S15.i09_holds_src
#print axioms PositiveQMetric.S15.lfpp_metricKernel_dirac
