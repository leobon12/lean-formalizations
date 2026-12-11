import PositiveQMetric.S12.BridgedRealization
import PositiveQMetric.S12.OriginalSpaceEvent
import PositiveQMetric.Interfaces.I10LinkRecovery

/-!
# SV-12.18 and SV-12.21 with the landed producers of their named inputs

Proposition 12.18 (paper pp. 50–51, text lines 2659–2730), restated with the inputs
whose producers have landed replaced by those producers:

* `RationalLinkRecoveryInput` (SV-11.18–SV-11.19, Lemma 12.8 in deterministic form) is
  `Interfaces.rationalLinkRecoveryInput_holds` (IF-10, from PR-SV-11's
  `S11.finite_path_recovery`). Every theorem below drops it.
* `EnhancedLimitCodeGood (F w)` (the Proposition 12.3 / 12.7 / (12.4) / Lemma 12.10
  conclusions for the enhanced limit code) is derived from a realization
  `ρ : S11.S11Realization d` of §§12.1–12.4 (PR-SV-11): `enhancedLimitCodeGood_of_realization`.
  The remaining hypothesis says only that, for law-a.e. noise value, the graph code is the
  limit metric of an SV-11 realization together with its rational array: the coupling-level
  instantiation of `S11Realization` that PR-SV-11 leaves to the orchestrator.
* SV-15.5 exports `NoiseGraphInput` for the (real) rational array
  (`S15.rational_array_noiseGraph`, `Interfaces.I09EnhancedLimit.noiseGraph`).
  `noiseGraphInput_map` transports any graph law through a measurable map of the code;
  `noiseGraphInput_of_pushforward` turns the array graph into the joint-code graph used here,
  once the enhanced joint law is the push-forward of the array law by a measurable
  reconstruction of the code from the array.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open S11

attribute [local instance] epigraphBorel

/-- A graph law stays a graph law under a measurable map of the code coordinate. -/
theorem noiseGraphInput_map {S T T' : Type*} [MeasurableSpace S] [MeasurableSpace T]
    [MeasurableSpace T'] {ν : Measure (S × T)} {lawW : Measure S} {F : S → T}
    (hg : NoiseGraphInput ν lawW F) {Ψ : T → T'} (hΨ : Measurable Ψ) :
    NoiseGraphInput (ν.map (Prod.map id Ψ)) lawW (Ψ ∘ F) := by
  refine ⟨hΨ.comp hg.1, ?_⟩
  have hm : Measurable (fun w : S => (w, F w)) := measurable_id.prodMk hg.1
  rw [hg.2, Measure.map_map (measurable_id.prodMap hΨ) hm]
  rfl

/-- SV-15.5's array graph gives the joint-code graph whenever the enhanced joint law of
(noise, joint code) is the push-forward of the joint law of (noise, array) by a
measurable reconstruction `Ψ` of the code from the array. -/
theorem noiseGraphInput_of_pushforward {S T T' : Type*} [MeasurableSpace S]
    [MeasurableSpace T] [MeasurableSpace T'] {νArr : Measure (S × T)} {ν : Measure (S × T')}
    {lawW : Measure S} {F : S → T} (hg : NoiseGraphInput νArr lawW F)
    {Ψ : T → T'} (hΨ : Measurable Ψ) (hν : ν = νArr.map (Prod.map id Ψ)) :
    NoiseGraphInput ν lawW (Ψ ∘ F) :=
  hν ▸ noiseGraphInput_map hg hΨ

/-- The §§12.1–12.4 conclusions for a code that is the limit of an SV-11 realization. -/
theorem enhancedLimitCodeGood_of_realization {d : ℕ} (hd : 3 ≤ d) (ρ : S11Realization d)
    (c : JointMetricCode d)
    (h1 : ((c.1 : Space d × Space d → ℝ≥0∞)) = ρ.metric (by omega))
    (h2 : ∀ pq : (Fin d → ℚ) × (Fin d → ℚ),
      c.2 pq = ρ.metric (by omega) (HigherDimLFPP.ratPt pq.1, HigherDimLFPP.ratPt pq.2)) :
    EnhancedLimitCodeGood c := by
  have hd0 : 0 < d := by omega
  refine ⟨ρ.metric hd0, h1.symm, fun pq => ⟨h2 pq, ?_⟩, ρ.lengthMetricInput hd0,
    ρ.metricBallsBoundedInput hd0, ρ.localIntrinsicRationalDensityInput hd0,
    ρ.boundedPathGermAccessInput hd⟩
  rw [h2 pq]
  exact (ρ.rational_pairs hd0 pq.1 pq.2).1

/-- The realization form of the enhanced-limit hypothesis of SV-12.18: for law-a.e. noise
value the graph code is the limit metric of an SV-11 realization with its rational array. -/
def RealizationLimitCode {d : ℕ} (hd : 3 ≤ d) (c : JointMetricCode d) : Prop :=
  ∃ ρ : S11Realization d, ((c.1 : Space d × Space d → ℝ≥0∞)) = ρ.metric (by omega) ∧
    ∀ pq : (Fin d → ℚ) × (Fin d → ℚ),
      c.2 pq = ρ.metric (by omega) (HigherDimLFPP.ratPt pq.1, HigherDimLFPP.ratPt pq.2)

theorem enhancedLimitCodeGood_of_realizationLimitCode {d : ℕ} (hd : 3 ≤ d)
    {c : JointMetricCode d} (hc : RealizationLimitCode hd c) : EnhancedLimitCodeGood c := by
  obtain ⟨ρ, h1, h2⟩ := hc
  exact enhancedLimitCodeGood_of_realization hd ρ c h1 h2

/-- **SV-12.18 (bridged)**, last clause: pathwise weighted buffered reconstruction on the
original space, with Lemma 12.8 discharged by the landed §§12.1–12.4 recovery. -/
theorem bridged_originalSpaceWeightedBuffered_of_epigraph {d : ℕ} (ξ : ℝ) (ρ : Mollifier d)
    (ε b : ℕ → Scale) (hε : Tendsto (fun n => (ε n).1) atTop (𝓝 0))
    (h : Distribution d) (D : LSCMetric (Space d))
    (hD : Continuous D.toExtMetric.val)
    (hlen : LengthMetricInput D.toExtMetric)
    (hb : MetricBallsBoundedInput D.toExtMetric)
    (hdens : LocalIntrinsicRationalDensityInput D.toExtMetric)
    (hepi : EpigraphConvergenceInput
      (fun n => normalizedApproximation ξ ρ (ε n) (b n) h) D.toExtMetric)
    (hrat : ∀ p q : Fin d → ℚ,
      D.toExtMetric (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q) < ∞ ∧
      Tendsto (fun n => normalizedApproximation ξ ρ (ε n) (b n) h
          (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q)) atTop
        (𝓝 (D.toExtMetric (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q)))) :
    S12.Backward.OriginalSpaceWeightedBufferedInput ξ ρ ε b h D hD :=
  originalSpaceWeightedBuffered_of_epigraph ξ ρ ε b hε h D hD hlen hb hdens hepi hrat
    (Interfaces.rationalLinkRecoveryInput_holds d)

/-- **SV-12.21 (bridged)**: one Borel rule with simultaneous Weyl scaling and locality on
the original-space good event; Lemma 12.8 discharged. -/
theorem bridged_exists_borel_assignment_of_originalSpace_event {d : ℕ} (ξ : ℝ)
    (ρ : Mollifier d) (ε b : ℕ → Scale) (hε : Tendsto (fun n => (ε n).1) atTop (𝓝 0))
    (μ : Measure (Distribution d)) (baseMetric : Distribution d → LSCMetric (Space d))
    (hgood : ∀ᵐ h ∂μ, OriginalSpaceGoodField ξ ρ ε b h (baseMetric h)) :
    ∃ A : Distribution d → LSCMetric (Space d),
      @Measurable _ _ _ (S12.Backward.metricEpigraphMeasurableSpace _) A ∧
      ∀ᵐ h ∂μ, ∀ f : C(Space d, ℝ),
        (A (HigherDimLQGMetric.addFun h f) : Space d × Space d → ℝ≥0∞) =
          (baseMetric h).toExtMetric.weylScale ξ f ∧
        (A (HigherDimLQGMetric.addFun h f)).toExtMetric.IsLength ∧
        (∀ (U : Set (Space d)), IsOpen U → ∀ p : U × U,
          (A (HigherDimLQGMetric.addFun h f)).toExtMetric.internal U p =
            S12.Backward.localRationalEnvelope U
              (S12.Backward.bufferedLFPPArray ξ ρ ε b U (HigherDimLQGMetric.addFun h f))
              (p.1, p.2)) ∧
        (∀ t : C(Space d, ℝ),
          (A (HigherDimLQGMetric.addFun (HigherDimLQGMetric.addFun h f) t) :
            Space d × Space d → ℝ≥0∞) =
              (A (HigherDimLQGMetric.addFun h f)).toExtMetric.weylScale ξ t) :=
  exists_borel_assignment_of_originalSpace_event ξ ρ ε b hε μ baseMetric hgood
    (Interfaces.rationalLinkRecoveryInput_holds d)

/-- **SV-12.21 (bridged), locality**: one Borel rule of the restriction to each open `U`. -/
theorem bridged_intrinsic_local_rule_of_originalSpace_event {d : ℕ} (ξ : ℝ)
    (ρ : Mollifier d) (ε b : ℕ → Scale) (hε : Tendsto (fun n => (ε n).1) atTop (𝓝 0))
    (U : TopologicalSpace.Opens (Space d)) :
    ∃ F : HigherDimLQGMetric.DistOn U → Appendix.EpigraphFun (S12.EuclideanPair d),
      @Measurable _ _ _ (borel _) F ∧
      ∀ (h : Distribution d) (D : LSCMetric (Space d)),
        OriginalSpaceGoodField ξ ρ ε b h D →
        ∀ (f : C(Space d, ℝ)) (p : U × U),
          (S12.Backward.borelAssignment ξ ρ ε b
              (HigherDimLQGMetric.addFun h f)).toExtMetric.internal U p =
            F (HigherDimLQGMetric.restrictTo U (HigherDimLQGMetric.addFun h f))
              (WithLp.toLp 2 (p.1, p.2)) :=
  intrinsic_local_rule_of_originalSpace_event ξ ρ ε b hε
    (Interfaces.rationalLinkRecoveryInput_holds d) U

/-- **SV-12.18 (bridged)**: the original-space good event from the noise-graph premise,
with the enhanced-limit hypothesis in the realization form of §§12.1–12.4. -/
theorem bridged_exists_originalSpace_good_event_of_noise_graph {d : ℕ} (hd : 3 ≤ d)
    (ξ : ℝ) (ρ : Mollifier d) (ε b : ℕ → Scale)
    {Ω S : Type*} [MeasurableSpace Ω]
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Ω → S) (hW : Measurable W) (h : Ω → Distribution d) (hh : Measurable h)
    (ν : Measure (S × JointMetricCode d)) [IsProbabilityMeasure ν]
    (F : S → JointMetricCode d) (hgraph : NoiseGraphInput ν (P.map W) F)
    (hconv : TendstoInDistribution
      (fun n ω => (W ω, prelimitJointCode ξ ρ (ε n) (b n) (h ω))) atTop id (fun _ => P) ν)
    (hreal : ∀ᵐ w ∂(P.map W), RealizationLimitCode hd (F w)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∃ G : Distribution d → JointMetricCode d,
      Measurable G ∧ F ∘ W =ᵐ[P] G ∘ h ∧
      ∀ᵐ ω ∂P, ∃ D : LSCMetric (Space d),
        (D : Space d × Space d → ℝ≥0∞) = (G (h ω)).1 ∧
        OriginalSpaceGoodField ξ ρ (ε ∘ ns) (b ∘ ns) (h ω) D :=
  exists_originalSpace_good_event_of_noise_graph ξ ρ ε b P W hW h hh ν F hgraph hconv
    (hreal.mono fun _ hw => enhancedLimitCodeGood_of_realizationLimitCode hd hw)

/-- **SV-12.18 + SV-12.21 (bridged)** on the original probability space, from the Q6
noise-graph premise: Lemma 12.8 discharged, the enhanced-limit hypothesis in the
realization form of §§12.1–12.4. -/
theorem bridged_exists_borel_assignment_of_noise_graph {d : ℕ} (hd : 3 ≤ d) (ξ : ℝ)
    (ρ : Mollifier d) (ε b : ℕ → Scale) (hε : Tendsto (fun n => (ε n).1) atTop (𝓝 0))
    {Ω S : Type*} [MeasurableSpace Ω]
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Ω → S) (hW : Measurable W) (h : Ω → Distribution d) (hh : Measurable h)
    (ν : Measure (S × JointMetricCode d)) [IsProbabilityMeasure ν]
    (F : S → JointMetricCode d) (hgraph : NoiseGraphInput ν (P.map W) F)
    (hconv : TendstoInDistribution
      (fun n ω => (W ω, prelimitJointCode ξ ρ (ε n) (b n) (h ω))) atTop id (fun _ => P) ν)
    (hreal : ∀ᵐ w ∂(P.map W), RealizationLimitCode hd (F w)) :
    ∃ (ns : ℕ → ℕ) (A : Distribution d → LSCMetric (Space d)),
      StrictMono ns ∧
      @Measurable _ _ _ (S12.Backward.metricEpigraphMeasurableSpace _) A ∧
      ∀ᵐ ω ∂P, ∃ D : LSCMetric (Space d),
        (D : Space d × Space d → ℝ≥0∞) = (F (W ω)).1 ∧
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
                (A (HigherDimLQGMetric.addFun (h ω) f)).toExtMetric.weylScale ξ t) :=
  exists_borel_assignment_of_noise_graph ξ ρ ε b hε P W hW h hh ν F hgraph hconv
    (hreal.mono fun _ hw => enhancedLimitCodeGood_of_realizationLimitCode hd hw)
    (Interfaces.rationalLinkRecoveryInput_holds d)

end PositiveQMetric

#print axioms PositiveQMetric.noiseGraphInput_map
#print axioms PositiveQMetric.noiseGraphInput_of_pushforward
#print axioms PositiveQMetric.enhancedLimitCodeGood_of_realization
#print axioms PositiveQMetric.bridged_originalSpaceWeightedBuffered_of_epigraph
#print axioms PositiveQMetric.bridged_exists_borel_assignment_of_originalSpace_event
#print axioms PositiveQMetric.bridged_intrinsic_local_rule_of_originalSpace_event
#print axioms PositiveQMetric.bridged_exists_originalSpace_good_event_of_noise_graph
#print axioms PositiveQMetric.bridged_exists_borel_assignment_of_noise_graph
