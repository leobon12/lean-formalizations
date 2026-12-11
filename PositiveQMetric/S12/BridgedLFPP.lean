import PositiveQMetric.S12.BridgedNoiseGraph
import PositiveQMetric.S11.LFPPRealization

/-!
# Proposition 12.18 for the actual LFPP coupling of §§12.1–12.4 (round 2)

PR-SV-11 round 2 (`S11/LFPPRealization.lean`, `s11_lfpp_construction`) builds the SV-11.2
enhanced coupling `C : S11.S11LFPPCoupling p ε I2 I8` of the actual normalized LFPP and, almost
surely, an `S11Realization` whose prelimit metrics are `a_ε⁻¹ D^ε_{h^k}` of the coupled field
copies `h^k = C.hk k` and whose limit is the retained epigraph coordinate `C.epiLim`.

This file discharges, for that coupling, the remaining PR-SV-12 hypotheses of SV-12.18/12.21
that the construction covers:

* `prelimitJointCode_lfpp`: my prelimit joint code with the pinned median normalizer is exactly
  S11's coordinates (`epiVal`, the normalized LFPP rational array);
* `ae_tendsto_lfppJointCode`: almost surely the coupled (field, prelimit joint code) converge to
  (limit field `C.hlim`, limit joint code `lfppJointCode C`);
* `tendstoInDistribution_lfppJointCode`: **joint convergence in law** of
  `(h, prelimit joint code of h)` for the limit field `h = C.hlim` (the field copies have the
  field law), the `hconv` premise of SV-12.18 with the field as conditioning variable;
* `ae_realizationLimitCode_lfpp`: the **realization hypothesis**, pathwise on the coupling;
* `exists_originalSpace_good_event_of_graph_pathwise`,
  `exists_borel_assignment_of_graph_pathwise`: SV-12.18/12.21 with the good-limit hypothesis
  stated on the probability space itself (no transfer of a possibly non-measurable predicate
  between probability spaces is needed);
* `lfpp_borel_assignment_of_field_determination`: **Proposition 12.18 for the actual LFPP
  limit**: given field determination of the enhanced limit (`C`'s limit joint code is a Borel
  function of the limit field, Proposition 13.10 / IF-09), one Borel assignment with the Weyl,
  length, locality and composition clauses on one probability-one event.

The coupling retains the field copies, not the white noise `W`, so the conditioning variable is
the field (`S11FieldModel`, A.1's Polish model). The W-graph route of ruling Q6 (SV-15.5 →
SV-12.18 → SV-15.6) remains available through `bridged_exists_borel_assignment_of_array_noise_graph`
when a coupling retaining `W` is supplied.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open S11 Assembly

attribute [local instance] epigraphBorel

/-- The pinned median normalizer `a_ε` as a positive scale. -/
def medianScale (p : Parameters) (ε : Scale) : Scale := ⟨a p ε, S11.a_pos p ε⟩

/-- My prelimit joint code with the median normalizer is S11's retained coordinates. -/
theorem prelimitJointCode_lfpp (p : Parameters) (ε : Scale) (h : Distribution p.d) :
    prelimitJointCode p.ξ.1 p.ρ ε (medianScale p ε) h =
      (epiVal p ε h, fun pq => normalizedLFPP p ε h
        (HigherDimLFPP.ratPt pq.1, HigherDimLFPP.ratPt pq.2)) := by
  refine Prod.ext ?_ ?_
  · apply Appendix.EpigraphFun.ext
    intro z
    change normalizedApproximation p.ξ.1 p.ρ ε (medianScale p ε) h z =
      ENNReal.ofReal ((prelimitMetric p ε h).1 z)
    rw [ofReal_prelimitMetric]
    rcases z with ⟨x, y⟩
    rw [normalizedApproximation_apply]
    rfl
  · funext pq
    change normalizedApproximation p.ξ.1 p.ρ ε (medianScale p ε) h _ = _
    rw [normalizedApproximation_apply]
    rfl

namespace S11.S11LFPPCoupling

variable {p : Parameters} {ε : ℕ → Scale} {I2 : S11Prop112 p ε} {I8 : S11Prop82 p ε}
variable (C : S11LFPPCoupling p ε I2 I8)

/-- The retained limit joint code: the epigraph coordinate and its rational array. -/
def lfppJointCode (ω : C.Ω) : JointMetricCode p.d :=
  (C.epiLim ω, fun pq => C.epiLim ω (HigherDimLFPP.ratPt pq.1, HigherDimLFPP.ratPt pq.2))

theorem measurable_lfppJointCode : Measurable C.lfppJointCode := by
  have hev : ∀ z : Space p.d × Space p.d, Measurable fun ω => C.epiLim ω z := fun z =>
    (Appendix.EpigraphFun.lowerSemicontinuous_eval (X := Space p.d × Space p.d)).measurable.comp
      (C.measurable_epiLim.prodMk measurable_const)
  exact C.measurable_epiLim.prodMk (Measurable.of_eval fun pq => hev _)

/-- The limit field in A.1's Polish model. -/
def hlimModel (ω : C.Ω) : S11FieldModel p.d := C.hlim ω

theorem measurable_hlimModel : Measurable C.hlimModel := C.measurable_hlim

/-- The coupled field copies in A.1's Polish model. -/
def hkModel (k : ℕ) (ω : C.Ω) : S11FieldModel p.d := C.hk k ω

theorem measurable_hkModel (k : ℕ) : Measurable (C.hkModel k) := C.measurable_hk k

/-- The prelimit joint code read on the field model. -/
def modelJointCode (k : ℕ) (x : S11FieldModel p.d) :
    S11FieldModel p.d × JointMetricCode p.d :=
  (x, prelimitJointCode p.ξ.1 p.ρ (ε (C.φ k)) (medianScale p (ε (C.φ k)))
    (S11FieldModel.distribution x))

theorem measurable_modelJointCode (k : ℕ) : Measurable (C.modelJointCode k) :=
  measurable_id.prodMk ((measurable_prelimitJointCode _ _ _ _).comp
    (S11FieldModel.measurable_distribution p.d))

/-- On a good outcome the coupled (field, prelimit joint code) converge to the limit. -/
theorem tendsto_lfppJointCode {k₀ : ℕ} {ω : C.Ω} (hω : C.Good k₀ ω) :
    Tendsto (fun k => C.modelJointCode k (C.hkModel k ω))
      atTop (𝓝 (C.hlimModel ω, C.lfppJointCode ω)) := by
  have hd : 0 < p.d := by have := p.dimension; omega
  let ρ := C.realizationAt k₀ ω hω
  have hfield : Tendsto (fun k => C.hkModel k ω) atTop (𝓝 (C.hlimModel ω)) := by
    exact hω.2.1 (.inl ())
  have hepi : Tendsto (fun k => epiVal p (ε (C.φ k)) (C.hk k ω)) atTop (𝓝 (C.epiLim ω)) :=
    (hω.2.1 (.inr (.inr (.inr ())))).congr fun k => C.epik_eq_of_graph hω.1 k
  have hrat : ∀ pq : (Fin p.d → ℚ) × (Fin p.d → ℚ),
      Tendsto (fun k => normalizedLFPP p (ε (C.φ k)) (C.hk k ω)
        (HigherDimLFPP.ratPt pq.1, HigherDimLFPP.ratPt pq.2)) atTop
        (𝓝 (C.epiLim ω (HigherDimLFPP.ratPt pq.1, HigherDimLFPP.ratPt pq.2))) := by
    intro pq
    have h := ((ρ.prop_12_3 hd).2.2.2.2 pq.1 pq.2).1
    rw [C.realizationAt_metric k₀ ω hω hd] at h
    refine h.congr fun k => ?_
    change ENNReal.ofReal ((prelimitMetric p (ε (C.φ k)) (C.hk k ω)).1 _) = _
    rw [ofReal_prelimitMetric]
  refine hfield.prodMk_nhds ?_
  change Tendsto (fun k => prelimitJointCode p.ξ.1 p.ρ (ε (C.φ k)) (medianScale p (ε (C.φ k)))
    (C.hk k ω)) atTop (𝓝 (C.lfppJointCode ω))
  simp_rw [prelimitJointCode_lfpp]
  exact hepi.prodMk_nhds (tendsto_pi_nhds.mpr hrat)

/-- Joint convergence in law of `(h, prelimit joint code of h)` for the limit field `h`. -/
theorem tendstoInDistribution_lfppJointCode (hQ : 0 < Q p) (hε : Tendsto ε atTop smallScales)
    (I1 : S11NormalizerRatioLFPP p) (I2c : S11InverseCrossingLFPP p)
    (I3 : S11PointMomentLFPP p) :
    TendstoInDistribution
      (fun k ω => (C.hlimModel ω, prelimitJointCode p.ξ.1 p.ρ (ε (C.φ k))
        (medianScale p (ε (C.φ k))) (C.hlim ω))) atTop id (fun _ => C.P)
      (C.P.map fun ω => (C.hlimModel ω, C.lfppJointCode ω)) := by
  obtain ⟨k₀, hk₀⟩ := C.ae_good hQ hε I1 I2c I3
  have hlimM : Measurable fun ω => (C.hlimModel ω, C.lfppJointCode ω) :=
    C.measurable_hlimModel.prodMk C.measurable_lfppJointCode
  have hcop := tendstoInDistribution_of_ae_tendsto (l := atTop)
    (X := fun k ω => C.modelJointCode k (C.hkModel k ω))
    (fun k => ((C.measurable_modelJointCode k).comp (C.measurable_hkModel k)).aemeasurable)
    hlimM.aemeasurable (hk₀.mono fun ω hω => C.tendsto_lfppJointCode hω)
  have hlaw : ∀ k, C.P.map (fun ω => (C.hlimModel ω, prelimitJointCode p.ξ.1 p.ρ (ε (C.φ k))
      (medianScale p (ε (C.φ k))) (C.hlim ω))) =
      C.P.map (fun ω => C.modelJointCode k (C.hkModel k ω)) := by
    intro k
    have h1 : C.P.map C.hlimModel = C.P.map (C.hkModel k) := by
      change C.P.map C.hlim = C.P.map (C.hk k)
      rw [C.hlim_law, C.hk_law]
    calc _ = (C.P.map C.hlimModel).map (C.modelJointCode k) :=
          (Measure.map_map (C.measurable_modelJointCode k) C.measurable_hlimModel).symm
      _ = (C.P.map (C.hkModel k)).map (C.modelJointCode k) := by rw [h1]
      _ = _ := Measure.map_map (C.measurable_modelJointCode k) (C.measurable_hkModel k)
  refine ⟨fun k => ((C.measurable_modelJointCode k).comp
    C.measurable_hlimModel).aemeasurable, aemeasurable_id, ?_⟩
  have ht := hcop.tendsto
  have hlim' : (⟨(C.P.map fun ω => (C.hlimModel ω, C.lfppJointCode ω)).map id, inferInstance⟩ :
      ProbabilityMeasure (S11FieldModel p.d × JointMetricCode p.d)) =
      ⟨C.P.map fun ω => (C.hlimModel ω, C.lfppJointCode ω), inferInstance⟩ :=
    Subtype.ext (Measure.map_id)
  rw [hlim']
  refine ht.congr fun k => Subtype.ext (hlaw k).symm

/-- **Realization hypothesis, pathwise.** Almost surely the limit joint code of the coupling is
the limit code of an SV-11 realization (`d ≥ 3`). -/
theorem ae_realizationLimitCode_lfpp (hd : 3 ≤ p.d) (hQ : 0 < Q p)
    (hε : Tendsto ε atTop smallScales)
    (I1 : S11NormalizerRatioLFPP p) (I2c : S11InverseCrossingLFPP p)
    (I3 : S11PointMomentLFPP p) :
    ∀ᵐ ω ∂C.P, RealizationLimitCode hd (C.lfppJointCode ω) := by
  obtain ⟨k₀, hk₀⟩ := C.ae_good hQ hε I1 I2c I3
  filter_upwards [hk₀] with ω hω
  refine ⟨C.realizationAt k₀ ω hω, ?_, fun pq => ?_⟩
  · funext z
    exact (C.realizationAt_metric k₀ ω hω _ z).symm
  · exact (C.realizationAt_metric k₀ ω hω _ _).symm

end S11.S11LFPPCoupling

/-- **SV-12.18, pathwise good-limit form.** As `exists_originalSpace_good_event_of_noise_graph`,
with the enhanced-limit hypothesis stated almost surely on the probability space itself. -/
theorem exists_originalSpace_good_event_of_graph_pathwise {d : ℕ} (ξ : ℝ) (ρ : Mollifier d)
    (ε b : ℕ → Scale)
    {Ω S : Type*} [MeasurableSpace Ω]
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Ω → S) (hW : Measurable W) (h : Ω → Distribution d) (hh : Measurable h)
    (ν : Measure (S × JointMetricCode d)) [IsProbabilityMeasure ν]
    (F : S → JointMetricCode d) (hgraph : NoiseGraphInput ν (P.map W) F)
    (hconv : TendstoInDistribution
      (fun n ω => (W ω, prelimitJointCode ξ ρ (ε n) (b n) (h ω))) atTop id (fun _ => P) ν)
    (hlimitΩ : ∀ᵐ ω ∂P, EnhancedLimitCodeGood (F (W ω))) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∃ G : Distribution d → JointMetricCode d,
      Measurable G ∧ F ∘ W =ᵐ[P] G ∘ h ∧
      ∀ᵐ ω ∂P, ∃ D : LSCMetric (Space d),
        (D : Space d × Space d → ℝ≥0∞) = (G (h ω)).1 ∧
        OriginalSpaceGoodField ξ ρ (ε ∘ ns) (b ∘ ns) (h ω) D := by
  let _ : MetricSpace (JointMetricCode d) :=
    TopologicalSpace.metrizableSpaceMetric (JointMetricCode d)
  have : Nonempty (JointMetricCode d) :=
    ⟨(⟨fun _ => 0, lowerSemicontinuous_const⟩, fun _ => 0)⟩
  obtain ⟨_, G, hG, hFG, ns, hns, hlim⟩ := exists_field_borel_version_of_noise_graph_limit
    P ν W hW h hh (fun n => prelimitJointCode ξ ρ (ε n) (b n))
    (fun n => measurable_prelimitJointCode ξ ρ (ε n) (b n)) F hgraph hconv
  refine ⟨ns, hns, G, hG, hFG, ?_⟩
  filter_upwards [hlimitΩ, hFG, hlim] with ω hgoodω hFGω hlimω
  change F (W ω) = G (h ω) at hFGω
  rw [hFGω] at hgoodω
  obtain ⟨D, hD1, harr, hlen, hb, hdens, hgerm⟩ := hgoodω
  refine ⟨D, hD1, hlen, hb, hdens, hgerm, ?_, ?_⟩
  · have h1 : Tendsto (fun n => (prelimitJointCode ξ ρ (ε (ns n)) (b (ns n)) (h ω)).1)
        atTop (𝓝 (G (h ω)).1) := (continuous_fst.tendsto _).comp hlimω
    have h2 := Appendix.EpigraphFun.tendsto_iff_epiConverges.mp h1
    have h3 := (epiConverges_iff_lscTendsto _ _).mp h2
    have hEq : (fun p => (((G (h ω)).1 : Space d × Space d → ℝ≥0∞) p : EReal)) =
        fun p => ((D.toExtMetric p : ℝ≥0∞) : EReal) := by
      funext p
      exact congrArg (fun x : ℝ≥0∞ => (x : EReal)) (congrFun hD1 p).symm
    unfold EpigraphConvergenceInput
    rw [hEq] at h3
    exact h3
  · intro p q
    have h1 : Tendsto (fun n => (prelimitJointCode ξ ρ (ε (ns n)) (b (ns n)) (h ω)).2 (p, q))
        atTop (𝓝 ((G (h ω)).2 (p, q))) :=
      ((continuous_apply (p, q)).tendsto _).comp ((continuous_snd.tendsto _).comp hlimω)
    obtain ⟨hval, hfin⟩ := harr (p, q)
    refine ⟨hval ▸ hfin, ?_⟩
    rw [← hval]
    exact h1

/-- **SV-12.18 + SV-12.21, pathwise good-limit form**, with Lemma 12.8 discharged. -/
theorem exists_borel_assignment_of_graph_pathwise {d : ℕ} (ξ : ℝ) (ρ : Mollifier d)
    (ε b : ℕ → Scale) (hε : Tendsto (fun n => (ε n).1) atTop (𝓝 0))
    {Ω S : Type*} [MeasurableSpace Ω]
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Ω → S) (hW : Measurable W) (h : Ω → Distribution d) (hh : Measurable h)
    (ν : Measure (S × JointMetricCode d)) [IsProbabilityMeasure ν]
    (F : S → JointMetricCode d) (hgraph : NoiseGraphInput ν (P.map W) F)
    (hconv : TendstoInDistribution
      (fun n ω => (W ω, prelimitJointCode ξ ρ (ε n) (b n) (h ω))) atTop id (fun _ => P) ν)
    (hlimitΩ : ∀ᵐ ω ∂P, EnhancedLimitCodeGood (F (W ω))) :
    ∃ (ns : ℕ → ℕ) (A : Distribution d → LSCMetric (Space d)),
      StrictMono ns ∧
      @Measurable _ _ _ (S12.Backward.metricEpigraphMeasurableSpace _) A ∧
      ∀ᵐ ω ∂P, ∃ D : LSCMetric (Space d),
        (D : Space d × Space d → ℝ≥0∞) = (F (W ω)).1 ∧
        OriginalSpaceGoodField ξ ρ (ε ∘ ns) (b ∘ ns) (h ω) D ∧
        ∀ f : C(Space d, ℝ),
          (A (HigherDimLQGMetric.addFun (h ω) f) : Space d × Space d → ℝ≥0∞) =
            D.toExtMetric.weylScale ξ f ∧
          (A (HigherDimLQGMetric.addFun (h ω) f)).toExtMetric.IsLength ∧
          (∀ (U : Set (Space d)), IsOpen U → ∀ p : U × U,
            (A (HigherDimLQGMetric.addFun (h ω) f)).toExtMetric.internal U p =
              S12.Backward.localRationalEnvelope U
                (S12.Backward.bufferedLFPPArray ξ ρ (ε ∘ ns) (b ∘ ns) U
                  (HigherDimLQGMetric.addFun (h ω) f)) (p.1, p.2)) ∧
          (∀ t : C(Space d, ℝ),
            (A (HigherDimLQGMetric.addFun (HigherDimLQGMetric.addFun (h ω) f) t) :
              Space d × Space d → ℝ≥0∞) =
                (A (HigherDimLQGMetric.addFun (h ω) f)).toExtMetric.weylScale ξ t) := by
  obtain ⟨ns, hns, G, _, hFG, hgood⟩ := exists_originalSpace_good_event_of_graph_pathwise
    ξ ρ ε b P W hW h hh ν F hgraph hconv hlimitΩ
  have hεns : Tendsto (fun n => (ε (ns n)).1) atTop (𝓝 0) := hε.comp hns.tendsto_atTop
  refine ⟨ns, S12.Backward.borelAssignment ξ ρ (ε ∘ ns) (b ∘ ns), hns,
    S12.Backward.measurable_borelAssignment ξ ρ (ε ∘ ns) (b ∘ ns), ?_⟩
  filter_upwards [hgood, hFG] with ω hω hFGω
  obtain ⟨D, hD1, hDgood⟩ := hω
  change F (W ω) = G (h ω) at hFGω
  obtain ⟨hc, hlen, henv, hbuffer⟩ := backward_inputs_of_originalSpaceGoodField ξ ρ (ε ∘ ns)
    (b ∘ ns) hεns (h ω) D hDgood (Interfaces.rationalLinkRecoveryInput_holds d)
  refine ⟨D, by rw [hD1, hFGω], hDgood, fun f => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact S12.Backward.borelAssignment_eq_weylScale ξ ρ _ _ (h ω) D hc henv hbuffer f
  · rw [S12.Backward.borelAssignment_eq_weighted ξ ρ _ _ (h ω) D hc henv hbuffer f]
    exact D.toExtMetric.weightedMetric_isLength hc _
  · exact fun U hU p => S12.Backward.borelAssignment_internal_eq_localEnvelope
      ξ ρ _ _ (h ω) D hc henv hbuffer f U hU p
  · exact fun t => S12.Backward.borelAssignment_weyl ξ ρ _ _ (h ω) D hc hlen henv hbuffer f t

/-- **Proposition 12.18 for the actual LFPP limit (SV-12.18 + SV-12.21).** On the SV-11.2
coupling `C` of the actual normalized LFPP (`s11_lfpp_construction`), suppose the limit joint
code is a Borel function `G` of the limit field (field determination of the enhanced limit:
Proposition 13.10, produced through IF-09 from SV-15.5). Then, along a deterministic further
subsequence, almost surely the limit field `h = C.hlim` is good on the original space for the
limit metric `C.epiLim`, and one Borel rule `A` of the input distribution satisfies, for every
continuous `f`, `A_{h+f} = e^{ξf}·D`, the length property, intrinsic locality and the Weyl
composition rule. The only other hypotheses are the standing `Q > 0` and §10's Theorem 11.1
inputs of the construction. -/
theorem lfpp_borel_assignment_of_field_determination {p : Parameters} {ε : ℕ → Scale}
    {I2 : S11Prop112 p ε} {I8 : S11Prop82 p ε} (C : S11LFPPCoupling p ε I2 I8)
    (hd : 3 ≤ p.d) (hQ : 0 < Q p) (hε : Tendsto ε atTop smallScales)
    (I1 : S11NormalizerRatioLFPP p) (I2c : S11InverseCrossingLFPP p)
    (I3 : S11PointMomentLFPP p)
    (G : S11FieldModel p.d → JointMetricCode p.d) (hG : Measurable G)
    (hdet : ∀ᵐ ω ∂C.P, C.lfppJointCode ω = G (C.hlimModel ω)) :
    ∃ (ns : ℕ → ℕ) (A : Distribution p.d → LSCMetric (Space p.d)),
      StrictMono ns ∧
      @Measurable _ _ _ (S12.Backward.metricEpigraphMeasurableSpace _) A ∧
      ∀ᵐ ω ∂C.P, ∃ D : LSCMetric (Space p.d),
        (D : Space p.d × Space p.d → ℝ≥0∞) = C.epiLim ω ∧
        OriginalSpaceGoodField p.ξ.1 p.ρ ((ε ∘ C.φ) ∘ ns)
          ((fun k => medianScale p (ε (C.φ k))) ∘ ns) (C.hlim ω) D ∧
        ∀ f : C(Space p.d, ℝ),
          (A (HigherDimLQGMetric.addFun (C.hlim ω) f) : Space p.d × Space p.d → ℝ≥0∞) =
            D.toExtMetric.weylScale p.ξ.1 f ∧
          (A (HigherDimLQGMetric.addFun (C.hlim ω) f)).toExtMetric.IsLength ∧
          (∀ (U : Set (Space p.d)), IsOpen U → ∀ q : U × U,
            (A (HigherDimLQGMetric.addFun (C.hlim ω) f)).toExtMetric.internal U q =
              S12.Backward.localRationalEnvelope U
                (S12.Backward.bufferedLFPPArray p.ξ.1 p.ρ ((ε ∘ C.φ) ∘ ns)
                  ((fun k => medianScale p (ε (C.φ k))) ∘ ns) U
                  (HigherDimLQGMetric.addFun (C.hlim ω) f)) (q.1, q.2)) ∧
          (∀ t : C(Space p.d, ℝ),
            (A (HigherDimLQGMetric.addFun (HigherDimLQGMetric.addFun (C.hlim ω) f) t) :
              Space p.d × Space p.d → ℝ≥0∞) =
                (A (HigherDimLQGMetric.addFun (C.hlim ω) f)).toExtMetric.weylScale p.ξ.1 t) := by
  have hε0 : Tendsto (fun n => (ε (C.φ n)).1) atTop (𝓝 0) :=
    (tendsto_comap_iff.mp hε).comp C.mono.tendsto_atTop
  let ν : Measure (S11FieldModel p.d × JointMetricCode p.d) :=
    C.P.map fun ω => (C.hlimModel ω, C.lfppJointCode ω)
  have hgraph : NoiseGraphInput ν (C.P.map C.hlimModel) G := by
    refine ⟨hG, ?_⟩
    have hm : Measurable fun w : S11FieldModel p.d => (w, G w) := measurable_id.prodMk hG
    calc ν = C.P.map (fun ω => (C.hlimModel ω, G (C.hlimModel ω))) :=
          Measure.map_congr (hdet.mono fun ω hω => by simp only [hω])
      _ = (C.P.map C.hlimModel).map (fun w => (w, G w)) :=
          (Measure.map_map hm C.measurable_hlimModel).symm
  have hconv := C.tendstoInDistribution_lfppJointCode hQ hε I1 I2c I3
  have hlimitΩ : ∀ᵐ ω ∂C.P, EnhancedLimitCodeGood (G (C.hlimModel ω)) := by
    filter_upwards [C.ae_realizationLimitCode_lfpp hd hQ hε I1 I2c I3, hdet] with ω hω hdω
    rw [← hdω]
    exact enhancedLimitCodeGood_of_realizationLimitCode hd hω
  obtain ⟨ns, A, hns, hA, hall⟩ := exists_borel_assignment_of_graph_pathwise p.ξ.1 p.ρ
    (ε ∘ C.φ) (fun k => medianScale p (ε (C.φ k))) hε0 C.P C.hlimModel
    C.measurable_hlimModel C.hlim C.measurable_hlim ν G hgraph hconv hlimitΩ
  refine ⟨ns, A, hns, hA, ?_⟩
  filter_upwards [hall, hdet] with ω hω hdω
  obtain ⟨D, hD1, hgoodD, hrest⟩ := hω
  refine ⟨D, ?_, hgoodD, hrest⟩
  rw [hD1, ← hdω]
  rfl

end PositiveQMetric

#print axioms PositiveQMetric.prelimitJointCode_lfpp
#print axioms PositiveQMetric.S11.S11LFPPCoupling.tendsto_lfppJointCode
#print axioms PositiveQMetric.S11.S11LFPPCoupling.tendstoInDistribution_lfppJointCode
#print axioms PositiveQMetric.S11.S11LFPPCoupling.ae_realizationLimitCode_lfpp
#print axioms PositiveQMetric.exists_originalSpace_good_event_of_graph_pathwise
#print axioms PositiveQMetric.exists_borel_assignment_of_graph_pathwise
#print axioms PositiveQMetric.lfpp_borel_assignment_of_field_determination
