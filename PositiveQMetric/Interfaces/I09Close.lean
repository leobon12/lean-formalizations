import PositiveQMetric.Interfaces.TransferAssembly
import PositiveQMetric.Interfaces.I09FieldDetermination
import PositiveQMetric.S11.NoiseKeeping
import PositiveQMetric.S12.BridgedLFPP
import PositiveQMetric.S12.BridgedLFPPProbability
import PositiveQMetric.S15.BridgedReplicas

/-!
# I09 closed: Proposition 13.10 on the noise-keeping SV-11.2 coupling

`XferEnhancedFieldDeterminationInput p` (XFER-1, `TransferAssembly.lean`) asks, along every
cutoff sequence, for SOME SV-11.2 coupling of the actual normalized LFPP whose limiting metric
is almost surely a Borel rule of its limiting field. `i09_close` proves it from

* XFER-1's bundle `XferS11Inputs p` (`0 < Q p`, Theorem 11.1(1)–(3), Propositions 11.2, 8.2;
  owners §10 and §8), and
* `I09CloseInput p`: a white-noise model of the field for which every noise-keeping coupling
  (PR-SV-11's `S11LFPPNoiseCoupling`, round 5) has
  - `I09StageInput`: S12's finite-stage conditional products given the limiting noise
    (`S15.StageConditionalProductInput`, the `hstage` of SV-12.17; owner PR-SV-11, whose
    `stage_iCondIndepFun_noiseLim` reduces it to the SV-12.16 identification `hcode`), and
  - `I09ReplicaDenseInput`: SV-14.18's conclusion (`S14.ProfileDenseComparisonInput`) for two
    conditionally independent replicas of the limit metric given the limiting noise (owner
    PR-SV-14; consumed through `S15.replica_rational_comparison_of_profileDense`, the
    Corollary 13.9 sentence of SV-15.1). No landed theorem produces it on the replica space.

The coupling is PR-SV-11's `exists_lfppNoiseCoupling`; its projection
`C.toPairing.base : S11LFPPCoupling` is the coupling of the target statement. The proof
(`i09_close_coupling`):

1. §12 facts for the Borel limit metric `lfppBorelMetric` from the realization on the good event
   (`S15.realization_geometry`, `realization_reconstruction`, `realization_rational_posfin`,
   `S11Realization.metric_isLength`), moved to almost every fiber of the regular conditional law
   `κ = condDistrib id noiseLim P` (`i09_ae_fiber`);
2. SV-12.17 in S15's form from the stages (`S15.disjointOpenConditionalProductInput_of_stages`),
   SV-15.3 (`translated_cells_conditional_product`), Corollary 13.9 for replicas, SV-15.2
   (`exists_measurable_geodesic` + SV-13.10), SV-15.1/15.4/15.5
   (`S15.noise_fibers_rational_constant`) and `S15.compProd_map_eq_graph`: the joint law of
   (limiting noise, limiting rational array) is a noise graph;
3. SV-12.18 on the NOISE MODEL (`exists_field_borel_version_of_noise_graph_limit`, Lemma A.7):
   the prelimit arrays of the model field converge jointly with the noise to that graph law
   (the coupling's index laws are the model's, `S11LFPPNoiseCoupling.joint_law`), so the graph
   function is a Borel function `G` of the field;
4. back to the coupling through the joint (noise, field) law (`noiseLim_field_law`), then the
   12.18 decoder: `epi (borelMetricOfArray (G h)) = epiLim` almost surely.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.Interfaces

open Assembly S11

attribute [local instance] epigraphBorel

/-! ### The named inputs -/

section Inputs

variable {p : Parameters} {ε : ℕ → Scale} {I2 : S11Prop112 p ε} {I8 : S11Prop82 p ε}
  {N : S11NoiseModel p}

/-- The noise-keeping coupling's space is nonempty (it carries a probability measure). -/
theorem i09_nonempty_space (C : S11LFPPNoiseCoupling p ε I2 I8 N) :
    Nonempty (S11NSpace p.d I8.Core N.J) :=
  nonempty_of_isProbabilityMeasure C.P

/-- The Borel limit metric of the noise-keeping coupling (the 12.18 decoder of the retained
epigraph coordinate's rational array, `lfppBorelMetric`). -/
def i09CloseCode (C : S11LFPPNoiseCoupling p ε I2 I8 N) (x : S11NSpace p.d I8.Core N.J) :
    LSCMetric (Space p.d) :=
  C.toPairing.base.lfppBorelMetric x

/-- The regular conditional law of the sample point given the limiting noise. -/
def i09CloseKernel (C : S11LFPPNoiseCoupling p ε I2 I8 N) :
    Kernel (ℕ → ℝ) (S11NSpace p.d I8.Core N.J) :=
  have := i09_nonempty_space C
  condDistrib id C.noiseLim C.P

instance i09CloseKernel_markov (C : S11LFPPNoiseCoupling p ε I2 I8 N) :
    IsMarkovKernel (i09CloseKernel C) := by
  have := i09_nonempty_space C
  unfold i09CloseKernel
  infer_instance

/-- **SV-12.17's finite stages (S12's `hstage`) on the noise-keeping coupling**: finitely many
bounded open buffers with pairwise disjoint closures have conditionally independent intrinsic
codes of the limit metric given the limiting noise. Owner: PR-SV-11 (§§12.1–12.4; reduced by
`S11.stage_iCondIndepFun_noiseLim` to the SV-12.16 identification `hcode`), with PR-SV-12. -/
def I09StageInput (C : S11LFPPNoiseCoupling p ε I2 I8 N) : Prop :=
  S15.StageConditionalProductInput C.P C.noiseLim C.measurable_noiseLim id
    fun x => (i09CloseCode C x).toExtMetric

/-- **SV-14.18 on the conditional replicas** (Corollary 13.9's density step, SV-15.1: "Take two
independent enhanced conditional samples given `W`. Their common profile has raw ratio one, so
Corollary 13.9 gives a deterministic comparison"): `S14.ProfileDenseComparisonInput` on the
replica law `law(W) ⊗ (κ ⊗ κ)`, with one positive profile for both replicas. Owner: PR-SV-14
(SV-14.18, `comparison_of_profile_small_bridged`, on the replica space). -/
def I09ReplicaDenseInput (C : S11LFPPNoiseCoupling p ε I2 I8 N) : Prop :=
  ∃ prof : ℝ → ℝ, (∀ r, 0 < r → 0 < prof r) ∧
    S14.ProfileDenseComparisonInput (S15.replicaLaw (C.P.map C.noiseLim) (i09CloseKernel C))
      (fun x => (i09CloseCode C x.2.1).toExtMetric) (fun x => (i09CloseCode C x.2.2).toExtMetric)
      prof prof

end Inputs

/-- **The open producer obligations of Proposition 13.10 on the enhanced limit.** Along every
cutoff sequence tending to zero and for all Proposition 11.2 / 8.2 data, there is a white-noise
model of the field (PR-SV-11's `S11NoiseModel`, e.g. `S11Prop112.noiseModel` with the SV-12.16
fine codes) such that every noise-keeping coupling satisfies the stage products (PR-SV-11) and
SV-14.18 on its conditional replicas (PR-SV-14). -/
def I09CloseInput (p : Parameters) : Prop :=
  ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales →
    ∀ (I2 : S11Prop112 p ε) (I8 : S11Prop82 p ε),
      ∃ N : S11NoiseModel p, ∀ C : S11LFPPNoiseCoupling p ε I2 I8 N,
        I09StageInput C ∧ I09ReplicaDenseInput C

/-! ### Helpers -/

/-- An almost-sure property of the sample point holds on almost every fiber of its regular
conditional law given `W` (no measurability of the property is needed). -/
theorem i09_ae_fiber {Ω S : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace S] (μ : Measure Ω) [IsProbabilityMeasure μ] {W : Ω → S}
    (hW : Measurable W) {Q : Ω → Prop} (hQ : ∀ᵐ x ∂μ, Q x) :
    ∀ᵐ w ∂μ.map W, ∀ᵐ m ∂condDistrib id W μ w, Q m := by
  have hj := compProd_map_condDistrib (μ := μ) hW.aemeasurable aemeasurable_id
  have h1 : (μ.map fun a => (W a, id a)).map Prod.snd = μ := by
    rw [Measure.map_map measurable_snd (hW.prodMk measurable_id)]
    exact Measure.map_id
  have h2 : ∀ᵐ z ∂(μ.map fun a => (W a, id a)), Q z.2 :=
    ae_of_ae_map measurable_snd.aemeasurable (by rw [h1]; exact hQ)
  rw [← hj] at h2
  exact Measure.ae_ae_of_ae_compProd h2

/-- The almost-sure §12 facts consumed by SV-15.1–SV-15.5: length metric (SV-11.14), bounded
balls (SV-11.15), germ access (SV-11.23), intrinsic rational density (SV-11.16), global
rational-envelope reconstruction (Prop. 12.11), positive finite rational distances (12.4). -/
def I09LimitFacts {d : ℕ} (M : LSCMetric (Space d)) : Prop :=
  M.toExtMetric.IsLength ∧ MetricBallsBoundedInput M.toExtMetric ∧
    BoundedPathGermAccessInput M.toExtMetric ∧ LocalIntrinsicRationalDensityInput M.toExtMetric ∧
    (∀ z, M.toExtMetric z = S12.rationalEnvelope
      (fun pq => M.toExtMetric (HigherDimLFPP.ratPt pq.1, HigherDimLFPP.ratPt pq.2)) z) ∧
    ∀ a b : Fin d → ℚ, a ≠ b →
      0 < M.toExtMetric (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b) ∧
        M.toExtMetric (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b) < ∞

/-- Every realized §§12.1–12.4 limit has these facts (landed theorems). -/
theorem i09LimitFacts_realization {d : ℕ} (hd3 : 3 ≤ d) (hd : 0 < d)
    (ρ : S11Realization d) : I09LimitFacts (ρ.metric hd) := by
  obtain ⟨g1, g2, g3⟩ := S15.realization_geometry hd3 ρ
  exact ⟨ρ.metric_isLength hd, g1, g2, g3, S15.realization_reconstruction hd ρ,
    fun a b hab => S15.realization_rational_posfin hd ρ a b hab⟩

/-! ### Proposition 13.10 on the noise-keeping coupling -/

section Main

variable {p : Parameters} {ε : ℕ → Scale} {I2 : S11Prop112 p ε} {I8 : S11Prop82 p ε}
  {N : S11NoiseModel p}

/-- The rational array of the Borel limit metric. -/
def i09CloseArray (C : S11LFPPNoiseCoupling p ε I2 I8 N) (m : S11NSpace p.d I8.Core N.J) :
    S12.RationalPairArray p.d :=
  i09RationalArray (i09CloseCode C m)

/-- The good event: the code is the realization's limit metric. -/
theorem i09_close_good (H : XferS11Inputs p) (hε : Tendsto ε atTop smallScales)
    (C : S11LFPPNoiseCoupling p ε I2 I8 N) :
    ∃ k₀ : ℕ, ∀ᵐ x ∂C.P, ∃ hx : C.toPairing.base.Good k₀ x,
      i09CloseCode C x = (C.toPairing.base.realizationAt k₀ x hx).metric
        (by have := p.dimension; omega) := by
  obtain ⟨k₀, hk₀⟩ := C.toPairing.base.ae_good H.hQ hε H.I1 H.I2c (pointMoment_of_internal H.I3)
  exact ⟨k₀, hk₀.mono fun x hx => ⟨hx, C.toPairing.base.lfppBorelMetric_eq hx _⟩⟩

/-- Almost surely the §12 facts hold for the code. -/
theorem i09_close_facts (H : XferS11Inputs p) (hε : Tendsto ε atTop smallScales)
    (C : S11LFPPNoiseCoupling p ε I2 I8 N) :
    ∀ᵐ x ∂C.P, I09LimitFacts (i09CloseCode C x) := by
  obtain ⟨k₀, hgood⟩ := i09_close_good H hε C
  filter_upwards [hgood] with x hx
  obtain ⟨hx, hcx⟩ := hx
  rw [hcx]
  exact i09LimitFacts_realization p.dimension _ _

theorem i09_close_measurable_epi (C : S11LFPPNoiseCoupling p ε I2 I8 N) :
    Measurable fun x => epi (i09CloseCode C x) :=
  S12.measurable_borelMetricOfArray.comp C.toPairing.base.measurable_limitArray

theorem i09_close_measurable_eval (C : S11LFPPNoiseCoupling p ε I2 I8 N) :
    Measurable fun zxy : S11NSpace p.d I8.Core N.J × (Space p.d × Space p.d) =>
      (i09CloseCode C zxy.1).toExtMetric zxy.2 :=
  measurable_eval_of_measurable_epi (i09CloseCode C) (i09_close_measurable_epi C)

theorem i09_close_measurable_pair (C : S11LFPPNoiseCoupling p ε I2 I8 N) (a b : Fin p.d → ℚ) :
    Measurable fun m => (i09CloseCode C m).toExtMetric
      (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b) := by
  have h := (measurable_lscMetric_eval (d := p.d) (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b)).comp
    C.toPairing.base.measurable_lfppBorelMetric
  exact h

theorem i09_close_measurable_array (C : S11LFPPNoiseCoupling p ε I2 I8 N) :
    Measurable (i09CloseArray C) :=
  measurable_pi_iff.mpr fun ab => i09_close_measurable_pair C ab.1 ab.2

theorem i09_close_measurable_intrinsic (C : S11LFPPNoiseCoupling p ε I2 I8 N)
    (V : Set (Space p.d)) (hV : IsOpen V) (hVb : Bornology.IsBounded V) :
    Measurable fun m => S12.Backward.intrinsicRationalArray (i09CloseCode C m).toExtMetric V :=
  C.toPairing.base.measurable_lfpp_intrinsic_bounded hV hVb

theorem i09_close_measurable_cell (C : S11LFPPNoiseCoupling p ε I2 I8 N) (δ' : ℝ)
    (θ : Fin p.d → ℝ) (i : Fin p.d → ℤ) :
    Measurable fun m => S15.cellArray (i09CloseCode C m).toExtMetric δ' θ i := by
  have hbuf : S15.BufferedIntrinsicMeasurabilityInput fun m => (i09CloseCode C m).toExtMetric := by
    intro V a b
    have h := (measurable_pi_apply (a, b)).comp
      (i09_close_measurable_intrinsic C V.openSet V.isOpen V.isBounded)
    convert h using 1
    funext m
    exact (S15.intrinsicRationalArray_eq_internalEDist _ _ (a, b)).symm
  exact (measurable_pi_apply i).comp
    ((S15.measurable_cellArray _ δ' hbuf).comp (measurable_id.prodMk measurable_const))

/-- SV-15.2: Borel constant-speed geodesics between distinct rational points, on the coupling. -/
theorem i09_close_geodesics (H : XferS11Inputs p) (hε : Tendsto ε atTop smallScales)
    (C : S11LFPPNoiseCoupling p ε I2 I8 N) (a b : Fin p.d → ℚ) :
    ∃ P : S11NSpace p.d I8.Core N.J → C(unitInterval, Space p.d),
      (Measurable fun zt : S11NSpace p.d I8.Core N.J × unitInterval => P zt.1 zt.2) ∧
      (a ≠ b → ∀ᵐ m ∂C.P, S15.IsConstantSpeedGeodesic (i09CloseCode C m).toExtMetric
        (HigherDimLFPP.ratPt a) (HigherDimLFPP.ratPt b) (P m)
        ((i09CloseCode C m).toExtMetric (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b)).toNNReal) := by
  classical
  let _ : MeasurableSpace C(unitInterval, Space p.d) := borel _
  have : BorelSpace C(unitInterval, Space p.d) := ⟨rfl⟩
  have : PolishSpace C(unitInterval, Space p.d) :=
    LQGMetric.polishSpace_continuousMap unitInterval (Space p.d)
  have : Nonempty C(unitInterval, Space p.d) := ⟨ContinuousMap.const _ 0⟩
  let len : S11NSpace p.d I8.Core N.J → ℝ≥0 := fun m =>
    ((i09CloseCode C m).toExtMetric (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b)).toNNReal
  have hlenm : Measurable len := (i09_close_measurable_pair C a b).ennreal_toNNReal
  by_cases hab : a = b
  · exact ⟨fun _ => ContinuousMap.const _ 0, measurable_const, fun h => absurd hab h⟩
  have hex := S15.geodesicExistenceInput_of_length C.P (i09CloseCode C)
    (HigherDimLFPP.ratPt a) (HigherDimLFPP.ratPt b) len (by
      filter_upwards [i09_close_facts H hε C] with m hm
      obtain ⟨hpos, hfin⟩ := hm.2.2.2.2.2 a b hab
      exact ⟨hm.1, hm.2.1, ENNReal.toNNReal_pos hpos.ne' hfin.ne,
        (ENNReal.coe_toNNReal hfin.ne).symm⟩)
  have := i09_nonempty_space C
  obtain ⟨P, hP, hgeo⟩ : ∃ P : S11NSpace p.d I8.Core N.J → C(unitInterval, Space p.d),
      Measurable P ∧ ∀ᵐ z ∂C.P, S15.IsConstantSpeedGeodesic (i09CloseCode C z).toExtMetric
        (HigherDimLFPP.ratPt a) (HigherDimLFPP.ratPt b) (P z) (len z) := by
    let U := upgradeStandardBorel (S11NSpace p.d I8.Core N.J)
    have hB : @BorelSpace (S11NSpace p.d I8.Core N.J) U.toTopologicalSpace
        (inferInstance : MeasurableSpace (S11NSpace p.d I8.Core N.J)) :=
      @BorelSpace.mk _ U.toTopologicalSpace _ (eq_borel_upgradeStandardBorel _)
    exact @S15.exists_measurable_geodesic (S11NSpace p.d I8.Core N.J) (Space p.d)
      U.toTopologicalSpace U.toPolishSpace _ hB _ _ _ _ _ _ _ _ _ C.P _ (i09CloseCode C)
      (HigherDimLFPP.ratPt a) (HigherDimLFPP.ratPt b) len (i09_close_measurable_eval C) hlenm hex
  exact ⟨P, continuous_eval.measurable.comp (hP.prodMap measurable_id), fun _ => hgeo⟩

/-- **SV-15.1–SV-15.5 on the coupling**: almost every fiber of the conditional law given the
limiting noise has an almost surely constant rational array. -/
theorem i09_close_fiber_constant (H : XferS11Inputs p) (hε : Tendsto ε atTop smallScales)
    (C : S11LFPPNoiseCoupling p ε I2 I8 N) (hstage : I09StageInput C)
    (hrep : I09ReplicaDenseInput C) :
    ∃ F : (ℕ → ℝ) → S12.RationalPairArray p.d, Measurable F ∧
      ∀ᵐ w ∂C.P.map C.noiseLim, ∀ᵐ m ∂i09CloseKernel C w, i09CloseArray C m = F w := by
  classical
  have hd : 0 < p.d := by have := p.dimension; omega
  have := i09_nonempty_space C
  have hW : Measurable C.noiseLim := C.measurable_noiseLim
  have hfib : ∀ᵐ w ∂C.P.map C.noiseLim, ∀ᵐ m ∂i09CloseKernel C w,
      I09LimitFacts (i09CloseCode C m) :=
    i09_ae_fiber C.P hW (i09_close_facts H hε C)
  have hpair := i09_close_measurable_pair C
  -- SV-12.17 in S15's form, from the stages
  have hjoint : C.P.map (fun x => (C.noiseLim x, id x)) =
      C.P.map C.noiseLim ⊗ₘ i09CloseKernel C :=
    (compProd_map_condDistrib hW.aemeasurable aemeasurable_id).symm
  have hcont : ∀ᵐ w ∂C.P.map C.noiseLim, ∀ᵐ m ∂i09CloseKernel C w,
      Continuous (i09CloseCode C m).toExtMetric.val := by
    filter_upwards [hfib] with w hw
    filter_upwards [hw] with m hm
    exact sv12_continuous_val _ hm.2.1
  have hprodIn := S15.disjointOpenConditionalProductInput_of_stages C.P hW measurable_id
    (i09CloseKernel C) hjoint (fun m => (i09CloseCode C m).toExtMetric)
    (i09_close_measurable_intrinsic C) hcont hstage
  -- meshes and the enumeration of cells
  have : Nonempty (Fin p.d) := ⟨⟨0, hd⟩⟩
  obtain ⟨e⟩ : Nonempty (ℕ ≃ (Fin p.d → ℤ)) := nonempty_equiv_of_countable
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hδ : ∀ n, 0 < δ n := fun n => by positivity
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hprod : ∀ n (θ : Fin p.d → ℝ), ∀ᵐ w ∂C.P.map C.noiseLim,
      iIndepFun (fun i m => S15.cellArray (i09CloseCode C m).toExtMetric (δ n) θ i)
        (i09CloseKernel C w) :=
    fun n θ => S15.translated_cells_conditional_product _ _ (i09CloseCode C) hprodIn hcont
      (hδ n) θ
  -- Corollary 13.9 for the conditional replicas
  obtain ⟨prof, hprof, hdense⟩ := hrep
  obtain ⟨c, hc, hcopy⟩ := S15.replica_rational_comparison_of_profileDense
    (C.P.map C.noiseLim) (i09CloseKernel C) (fun m => (i09CloseCode C m).toExtMetric) prof hprof
    hdense
  -- fiber versions of the §12 facts
  have hgeom : ∀ᵐ w ∂C.P.map C.noiseLim, ∀ᵐ m ∂i09CloseKernel C w,
      MetricBallsBoundedInput (i09CloseCode C m).toExtMetric ∧
      BoundedPathGermAccessInput (i09CloseCode C m).toExtMetric ∧
      LocalIntrinsicRationalDensityInput (i09CloseCode C m).toExtMetric := by
    filter_upwards [hfib] with w hw
    filter_upwards [hw] with m hm
    exact ⟨hm.2.1, hm.2.2.1, hm.2.2.2.1⟩
  have hrec : ∀ᵐ w ∂C.P.map C.noiseLim, ∀ᵐ m ∂i09CloseKernel C w, ∀ x,
      (i09CloseCode C m).toExtMetric x = S12.rationalEnvelope
        (fun pq => (i09CloseCode C m).toExtMetric
          (HigherDimLFPP.ratPt pq.1, HigherDimLFPP.ratPt pq.2)) x := by
    filter_upwards [hfib] with w hw
    filter_upwards [hw] with m hm
    exact hm.2.2.2.2.1
  have hposfin : ∀ᵐ w ∂C.P.map C.noiseLim, ∀ a b : Fin p.d → ℚ, a ≠ b →
      ∀ᵐ m ∂i09CloseKernel C w,
        0 < (i09CloseCode C m).toExtMetric (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b) ∧
          (i09CloseCode C m).toExtMetric (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b) < ∞ := by
    filter_upwards [hfib] with w hw a b hab
    filter_upwards [hw] with m hm
    exact hm.2.2.2.2.2 a b hab
  -- SV-15.2
  choose sel hselm hselG using i09_close_geodesics H hε C
  let len : (Fin p.d → ℚ) → (Fin p.d → ℚ) → S11NSpace p.d I8.Core N.J → ℝ≥0 := fun a b m =>
    ((i09CloseCode C m).toExtMetric (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b)).toNNReal
  have hlenm : ∀ a b, Measurable (len a b) := fun a b => (hpair a b).ennreal_toNNReal
  have hsel : ∀ a b : Fin p.d → ℚ, a ≠ b → ∀ᵐ w ∂C.P.map C.noiseLim,
      ∀ᵐ m ∂i09CloseKernel C w, S15.IsConstantSpeedGeodesic (i09CloseCode C m).toExtMetric
        (HigherDimLFPP.ratPt a) (HigherDimLFPP.ratPt b) (sel a b m) (len a b m) :=
    fun a b hab => i09_ae_fiber C.P hW (hselG a b hab)
  -- SV-15.1, 15.4, 15.5
  have hconst := S15.noise_fibers_rational_constant (C.P.map C.noiseLim) (i09CloseKernel C)
    (i09CloseCode C) e δ hδ hδlim c hc (i09_close_measurable_cell C) hpair hprod hgeom hrec
    hposfin hcopy sel len hselm hlenm hsel
  let F : (ℕ → ℝ) → S12.RationalPairArray p.d := fun w ab => ENNReal.ofReal
    (∫ m', ((i09CloseCode C m').toExtMetric
      (HigherDimLFPP.ratPt ab.1, HigherDimLFPP.ratPt ab.2)).toReal ∂i09CloseKernel C w)
  have hF : Measurable F := measurable_pi_iff.mpr fun ab => ENNReal.measurable_ofReal.comp
    ((hpair ab.1 ab.2).ennreal_toReal.stronglyMeasurable.integral_kernel
      (κ := i09CloseKernel C)).measurable
  refine ⟨F, hF, ?_⟩
  filter_upwards [hconst, hfib] with w hw hgw
  filter_upwards [hw, hgw] with m hm hgm
  funext ab
  have hfin : (i09CloseCode C m).toExtMetric
      (HigherDimLFPP.ratPt ab.1, HigherDimLFPP.ratPt ab.2) ≠ ∞ := by
    by_cases hab : ab.1 = ab.2
    · rw [hab, (i09CloseCode C m).toExtMetric.self]
      exact ENNReal.zero_ne_top
    · exact (hgm.2.2.2.2.2 ab.1 ab.2 hab).2.ne
  change (i09CloseCode C m).toExtMetric (HigherDimLFPP.ratPt ab.1, HigherDimLFPP.ratPt ab.2) =
    ENNReal.ofReal _
  rw [← hm ab.1 ab.2, ENNReal.ofReal_toReal hfin]

/-- The joint law of (limiting noise, limiting rational array) on the coupling is a noise graph. -/
theorem i09_close_graph (H : XferS11Inputs p) (hε : Tendsto ε atTop smallScales)
    (C : S11LFPPNoiseCoupling p ε I2 I8 N) (hstage : I09StageInput C)
    (hrep : I09ReplicaDenseInput C) :
    ∃ F : (ℕ → ℝ) → S12.RationalPairArray p.d, Measurable F ∧
      C.P.map (fun x => (C.noiseLim x, i09CloseArray C x)) =
        (C.P.map C.noiseLim).map (fun w => (w, F w)) := by
  have := i09_nonempty_space C
  have hW : Measurable C.noiseLim := C.measurable_noiseLim
  obtain ⟨F, hF, hconst⟩ := i09_close_fiber_constant H hε C hstage hrep
  have hA := i09_close_measurable_array C
  have hjoint : C.P.map (fun x => (C.noiseLim x, id x)) =
      C.P.map C.noiseLim ⊗ₘ i09CloseKernel C :=
    (compProd_map_condDistrib hW.aemeasurable aemeasurable_id).symm
  have hgraphκ := S15.compProd_map_eq_graph (C.P.map C.noiseLim) (i09CloseKernel C)
    (i09CloseArray C) hA F hF hconst
  refine ⟨F, hF, ?_⟩
  have hm : Measurable fun x : (ℕ → ℝ) × S11NSpace p.d I8.Core N.J => (x.1, i09CloseArray C x.2) :=
    measurable_fst.prodMk (hA.comp measurable_snd)
  rw [← hgraphκ, ← hjoint, Measure.map_map hm (hW.prodMk measurable_id)]
  rfl

/-- The coupling's (noise, prelimit array) converge almost surely to (noise, limit array). -/
theorem i09_close_ae_tendsto (H : XferS11Inputs p) (hε : Tendsto ε atTop smallScales)
    (C : S11LFPPNoiseCoupling p ε I2 I8 N) :
    ∀ᵐ x ∂C.P, Tendsto (fun k => (C.noisek k x,
      i09LFPPArray p (ε (C.φ k)) (C.toPairing.base.hk k x))) atTop
      (𝓝 (C.noiseLim x, i09CloseArray C x)) := by
  have hd : 0 < p.d := by have := p.dimension; omega
  obtain ⟨k₀, hgood⟩ := i09_close_good H hε C
  filter_upwards [C.ae_tendsto_noise_fine, hgood] with x hnf hx
  obtain ⟨hx, hcx⟩ := hx
  refine hnf.1.prodMk_nhds (tendsto_pi_nhds.mpr fun pq => ?_)
  have h := (((C.toPairing.base.realizationAt k₀ x hx).prop_12_3 hd).2.2.2.2 pq.1 pq.2).1
  have htarget : i09CloseArray C x pq = (C.toPairing.base.realizationAt k₀ x hx).metric hd
      (HigherDimLFPP.ratPt pq.1, HigherDimLFPP.ratPt pq.2) := by
    change (i09CloseCode C x).toExtMetric _ = _
    rw [hcx]
    rfl
  rw [htarget]
  refine h.congr fun k => ?_
  change ENNReal.ofReal ((prelimitMetric p (ε (C.φ k)) (C.toPairing.base.hk k x)).1 _) = _
  rw [ofReal_prelimitMetric]
  rfl

/-- The index laws of the coupling are the noise model's. -/
theorem i09_close_law (C : S11LFPPNoiseCoupling p ε I2 I8 N) (k : ℕ) :
    C.P.map (fun x => (C.noisek k x, i09LFPPArray p (ε (C.φ k)) (C.toPairing.base.hk k x))) =
      N.PW.map (fun ω => ((fun j => N.noise j ω), i09LFPPArray p (ε (C.φ k)) (N.field ω))) := by
  have hX := measurable_i09LFPPArray p (ε (C.φ k))
  have hm : Measurable fun t : (ℕ → ℝ) × (N.J → ℝ≥0∞) × Distribution p.d =>
      (t.1, i09LFPPArray p (ε (C.φ k)) t.2.2) :=
    measurable_fst.prodMk (hX.comp (measurable_snd.comp measurable_snd))
  have h := congrArg (Measure.map fun t : (ℕ → ℝ) × (N.J → ℝ≥0∞) × Distribution p.d =>
    (t.1, i09LFPPArray p (ε (C.φ k)) t.2.2)) (C.joint_law k)
  rwa [Measure.map_map hm ((C.measurable_noisek k).prodMk ((C.measurable_finek k).prodMk
      (C.toPairing.base.measurable_hk k))),
    Measure.map_map hm ((measurable_pi_iff.mpr N.measurable_noise).prodMk
      ((measurable_pi_iff.mpr fun j => N.measurable_fine (C.φ k) j).prodMk
        N.measurable_field))] at h

/-- **Convergence in law on the noise model** (the `hconv` premise of SV-12.18). -/
theorem i09_close_conv (H : XferS11Inputs p) (hε : Tendsto ε atTop smallScales)
    (C : S11LFPPNoiseCoupling p ε I2 I8 N) :
    TendstoInDistribution
      (fun k ω => ((fun j => N.noise j ω), i09LFPPArray p (ε (C.φ k)) (N.field ω))) atTop id
      (fun _ => N.PW) (C.P.map fun x => (C.noiseLim x, i09CloseArray C x)) := by
  have hW : Measurable C.noiseLim := C.measurable_noiseLim
  have hW' : Measurable fun ω (j : ℕ) => N.noise j ω := measurable_pi_iff.mpr N.measurable_noise
  have hXm : ∀ k, Measurable (i09LFPPArray p (ε (C.φ k))) := fun k => measurable_i09LFPPArray p _
  have hcop := tendstoInDistribution_of_ae_tendsto (μ' := C.P) (l := atTop)
    (X := fun k x => (C.noisek k x, i09LFPPArray p (ε (C.φ k)) (C.toPairing.base.hk k x)))
    (fun k => ((C.measurable_noisek k).prodMk
      ((hXm k).comp (C.toPairing.base.measurable_hk k))).aemeasurable)
    (hW.prodMk (i09_close_measurable_array C)).aemeasurable (i09_close_ae_tendsto H hε C)
  refine ⟨fun k => (hW'.prodMk ((hXm k).comp N.measurable_field)).aemeasurable,
    aemeasurable_id, ?_⟩
  have ht := hcop.tendsto
  have hlim' : (⟨(C.P.map fun x => (C.noiseLim x, i09CloseArray C x)).map id, inferInstance⟩ :
      ProbabilityMeasure ((ℕ → ℝ) × S12.RationalPairArray p.d)) =
      ⟨C.P.map fun x => (C.noiseLim x, i09CloseArray C x), inferInstance⟩ :=
    Subtype.ext Measure.map_id
  rw [hlim']
  exact ht.congr fun k => Subtype.ext (i09_close_law C k)

/-- **Proposition 13.10 on the noise-keeping SV-11.2 coupling.** With the §§8, 10–11 inputs, the
stage products and SV-14.18 on the conditional replicas, the limiting metric of the projected
coupling is almost surely a Borel rule of its limiting field. -/
theorem i09_close_coupling (H : XferS11Inputs p) (hε : Tendsto ε atTop smallScales)
    (C : S11LFPPNoiseCoupling p ε I2 I8 N) (hstage : I09StageInput C)
    (hrep : I09ReplicaDenseInput C) :
    ∃ D : Rule p, BorelRule D ∧
      ∀ᵐ x ∂C.toPairing.base.P, epi (D (C.toPairing.base.hlim x)) = C.toPairing.base.epiLim x := by
  have hd : 0 < p.d := by have := p.dimension; omega
  have hW : Measurable C.noiseLim := C.measurable_noiseLim
  have hW' : Measurable fun ω (j : ℕ) => N.noise j ω := measurable_pi_iff.mpr N.measurable_noise
  have hA := i09_close_measurable_array C
  obtain ⟨F, hF, hgraphμ⟩ := i09_close_graph H hε C hstage hrep
  -- SV-12.18 on the noise model
  have hlawN : C.P.map C.noiseLim = N.PW.map fun ω (j : ℕ) => N.noise j ω := by
    have h := congrArg (Measure.map Prod.fst) C.noiseLim_field_law
    rwa [Measure.map_map measurable_fst (hW.prodMk C.toPairing.base.measurable_hlim),
      Measure.map_map measurable_fst (hW'.prodMk N.measurable_field)] at h
  have hgraph : NoiseGraphInput (C.P.map fun x => (C.noiseLim x, i09CloseArray C x))
      (N.PW.map fun ω (j : ℕ) => N.noise j ω) F :=
    ⟨hF, by rw [← hlawN]; exact hgraphμ⟩
  let _ : MetricSpace (S12.RationalPairArray p.d) :=
    TopologicalSpace.metrizableSpaceMetric (S12.RationalPairArray p.d)
  obtain ⟨_, G, hG, hFG, _⟩ := exists_field_borel_version_of_noise_graph_limit N.PW
    (C.P.map fun x => (C.noiseLim x, i09CloseArray C x)) (fun ω (j : ℕ) => N.noise j ω) hW'
    N.field N.measurable_field (fun k => i09LFPPArray p (ε (C.φ k)))
    (fun k => measurable_i09LFPPArray p _) F hgraph (i09_close_conv H hε C)
  -- back to the coupling
  have hWF : ∀ᵐ x ∂C.P, F (C.noiseLim x) = G (C.toPairing.base.hlim x) := by
    have hE : MeasurableSet {z : (ℕ → ℝ) × Distribution p.d | F z.1 = G z.2} :=
      measurableSet_eq_fun (hF.comp measurable_fst) (hG.comp measurable_snd)
    have h1 : ∀ᵐ z ∂(N.PW.map fun ω => ((fun j => N.noise j ω), N.field ω)), F z.1 = G z.2 :=
      (ae_map_iff (hW'.prodMk N.measurable_field).aemeasurable hE).mpr hFG
    rw [← C.noiseLim_field_law] at h1
    exact ae_of_ae_map (hW.prodMk C.toPairing.base.measurable_hlim).aemeasurable h1
  have hAF : ∀ᵐ x ∂C.P, i09CloseArray C x = F (C.noiseLim x) := by
    have hE : MeasurableSet {z : (ℕ → ℝ) × S12.RationalPairArray p.d | z.2 = F z.1} :=
      measurableSet_eq_fun measurable_snd (hF.comp measurable_fst)
    have h1 : ∀ᵐ z ∂((C.P.map C.noiseLim).map fun w => (w, F w)), z.2 = F z.1 :=
      (ae_map_iff (measurable_id.prodMk hF).aemeasurable hE).mpr (ae_of_all _ fun _ => rfl)
    rw [← hgraphμ] at h1
    exact ae_of_ae_map (hW.prodMk hA).aemeasurable h1
  -- the Borel rule and the 12.18 decoder
  obtain ⟨k₀, hgood⟩ := i09_close_good H hε C
  refine ⟨fun g => S12.borelMetricOfArray (G g), S12.measurable_borelMetricOfArray.comp hG, ?_⟩
  filter_upwards [hgood, hWF, hAF] with x hx h1 h2
  obtain ⟨hx, hcx⟩ := hx
  rw [← h1, ← h2]
  have hAx : i09CloseArray C x = C.toPairing.base.limitArray x := by
    funext pq
    change (i09CloseCode C x).toExtMetric _ = C.toPairing.base.epiLim x _
    rw [hcx]
    exact C.toPairing.base.realizationAt_metric k₀ x hx hd _
  rw [hAx]
  change epi (C.toPairing.base.lfppBorelMetric x) = C.toPairing.base.epiLim x
  rw [C.toPairing.base.lfppBorelMetric_eq hx hd]
  exact Subtype.ext (funext fun z => C.toPairing.base.realizationAt_metric k₀ x hx hd z)

end Main

/-- **`XferEnhancedFieldDeterminationInput` (Proposition 13.10 on the SV-11.2 enhanced limit)**
from XFER-1's §§8, 10–11 bundle and the stage / replica inputs of the noise-keeping coupling. -/
theorem i09_close (p : Parameters) (H : XferS11Inputs p) (hN : I09CloseInput p) :
    XferEnhancedFieldDeterminationInput p := by
  intro ε hε
  obtain ⟨I2⟩ := H.I2 ε hε
  obtain ⟨I8⟩ := H.I8 ε hε
  obtain ⟨N, hNC⟩ := hN ε hε I2 I8
  obtain ⟨C⟩ := exists_lfppNoiseCoupling I2 I8 N
  obtain ⟨hstage, hrep⟩ := hNC C
  obtain ⟨D, hDB, hDE⟩ := i09_close_coupling H hε C hstage hrep
  exact ⟨I2, I8, C.toPairing.base, D, hDB, hDE⟩

/-- **I09 (`FieldDeterminationStatement`)** from the same inputs, through XFER-1's transfer. -/
theorem i09_holds_close (p : Parameters) (H : XferS11Inputs p) (hN : I09CloseInput p) :
    FieldDeterminationStatement p :=
  xfer_i09_of_enhanced (i09_close p H hN)

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i09_ae_fiber
#print axioms PositiveQMetric.Interfaces.i09LimitFacts_realization
#print axioms PositiveQMetric.Interfaces.i09_close_fiber_constant
#print axioms PositiveQMetric.Interfaces.i09_close_conv
#print axioms PositiveQMetric.Interfaces.i09_close_coupling
#print axioms PositiveQMetric.Interfaces.i09_close
#print axioms PositiveQMetric.Interfaces.i09_holds_close
