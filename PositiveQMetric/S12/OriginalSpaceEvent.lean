import PositiveQMetric.S12.Assignment
import PositiveQMetric.S12.GraphLimits
import PositiveQMetric.S12.EnvelopeBorel
import PositiveQMetric.S11.BoundaryLimit

/-!
# SV-12.18: from the noise-graph premise to the original-space good event

Proposition 12.18, paper p. 50, text lines 2659–2681, as the conditional
implication required by ruling Q6: "Suppose that the conditional comparison
and resampling argument proves that an enhanced limiting metric is a
measurable function of W. ... Since the original sequence uses the same W,
Lemma A.7 turns joint convergence to a measurable function of W into
convergence in probability on that probability space. Apply this to the
global metric and its consistent global rational point distances ... Choose
a deterministic further subsequence along which that metric and that
countable rational array converge almost surely."

The joint code is the pair (A.4 epigraph of the global metric, rational pair
array); A.7 is applied to this JOINT coordinate (no continuity of rational
evaluation is used). The premise `NoiseGraphInput` is the W-graph law;
Proposition 13.10 is neither imported nor assumed. The properties of the
enhanced limit code (`EnhancedLimitCodeGood`) are the conclusions of
Propositions 12.3, 12.7, (12.4) and Lemma 12.10 for that limit, transferred
through the graph law (SV-11 producers).

The final theorem composes with SV-12.21 on the original probability space:
one Borel rule of the input distribution, and on one probability-one event,
simultaneously for every continuous `f`, the Weyl identity, length, actual
intrinsic locality and the composed Weyl rule.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

/-- A.4's Borel structure on the epigraph code, used as an instance in this
file only (the default carrier has no other measurable structure). -/
@[reducible] def epigraphBorel (X : Type*) [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] :
    MeasurableSpace (Appendix.EpigraphFun X) := borel _

attribute [local instance] epigraphBorel

instance epigraphBorel_borelSpace (X : Type*) [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] :
    @BorelSpace (Appendix.EpigraphFun X) _ (epigraphBorel X) := @BorelSpace.mk _ _ (borel _) rfl

/-- The joint code of Proposition 12.18: the A.4 epigraph of the global
metric and its rational pair array. -/
abbrev JointMetricCode (d : ℕ) :=
  Appendix.EpigraphFun (Space d × Space d) × S12.RationalPairArray d

/-- The normalized global prelimit distance as an A.4 epigraph element. -/
def normalizedApproximationEpi {d : ℕ} (ξ : ℝ) (ρ : Mollifier d) (ε c : Scale)
    (g : Distribution d) : Appendix.EpigraphFun (Space d × Space d) :=
  ⟨fun z => normalizedApproximation ξ ρ ε c g z, by
    have heq : (fun z => normalizedApproximation ξ ρ ε c g z) =
        fun z : Space d × Space d => ENNReal.ofReal c.1⁻¹ * lfppDistance ξ ρ ε g z.1 z.2 :=
      funext fun z => normalizedApproximation_apply ξ ρ ε c g z.1 z.2
    rw [heq]
    exact ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp
      (continuous_lfppDistance ξ ρ ε g)).lowerSemicontinuous⟩

/-- The prelimit joint code: normalized global metric and rational array. -/
def prelimitJointCode {d : ℕ} (ξ : ℝ) (ρ : Mollifier d) (ε c : Scale)
    (g : Distribution d) : JointMetricCode d :=
  (normalizedApproximationEpi ξ ρ ε c g,
    fun pq => normalizedApproximation ξ ρ ε c g
      (HigherDimLFPP.ratPt pq.1, HigherDimLFPP.ratPt pq.2))

/-- Each normalized prelimit distance is a Borel function of the input. -/
theorem measurable_normalizedApproximation_apply {d : ℕ} (ξ : ℝ) (ρ : Mollifier d)
    (ε c : Scale) (z : Space d × Space d) :
    Measurable fun g : Distribution d => normalizedApproximation ξ ρ ε c g z := by
  rcases z with ⟨x, y⟩
  simp_rw [normalizedApproximation_apply]
  exact measurable_const.mul (measurable_lfppDistanceIn ξ ρ ε isOpen_univ x y)

/-- On a compact set, the infimum of a continuous function is attained on a
countable dense subset of that set. -/
theorem compact_iInf_eq_countable {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] {K : Set X} (hK : IsCompact K) :
    ∃ S : Set X, S ⊆ K ∧ S.Countable ∧ ∀ f : X → ℝ≥0∞, Continuous f →
      (⨅ x ∈ K, f x) = ⨅ x ∈ S, f x := by
  obtain ⟨S, hSK, hSc, hKS⟩ := hK.isSeparable.exists_countable_dense_subset
  refine ⟨S, hSK, hSc, fun f hf => le_antisymm (iInf₂_mono' fun x hx => ⟨x, hSK hx, le_rfl⟩) ?_⟩
  refine le_iInf₂ fun x hx => ?_
  have hclosed : IsClosed {y | (⨅ z ∈ S, f z) ≤ f y} := isClosed_le continuous_const hf
  have hsub : S ⊆ {y | (⨅ z ∈ S, f z) ≤ f y} := fun y hy => (iInf₂_le y hy : (⨅ z ∈ S, f z) ≤ f y)
  exact hclosed.closure_subset_iff.mpr hsub (hKS hx)

/-- The prelimit joint code is a Borel function of the input distribution,
for A.4's Borel structure on the epigraph coordinate. -/
theorem measurable_prelimitJointCode {d : ℕ} (ξ : ℝ) (ρ : Mollifier d) (ε c : Scale) :
    Measurable (prelimitJointCode (d := d) ξ ρ ε c) := by
  apply Measurable.prodMk
  · apply S12.measurable_epigraphFun_of_compactMinima
    intro K hK
    obtain ⟨S, _, hSc, hS⟩ := compact_iInf_eq_countable hK
    have heq : (fun g : Distribution d => ⨅ x ∈ K, normalizedApproximationEpi ξ ρ ε c g x) =
        fun g => ⨅ x ∈ S, normalizedApproximation ξ ρ ε c g x := by
      funext g
      apply hS
      have heq' : (fun z => normalizedApproximation ξ ρ ε c g z) =
          fun z : Space d × Space d => ENNReal.ofReal c.1⁻¹ * lfppDistance ξ ρ ε g z.1 z.2 :=
        funext fun z => normalizedApproximation_apply ξ ρ ε c g z.1 z.2
      change Continuous (fun z => normalizedApproximation ξ ρ ε c g z)
      rw [heq']
      exact (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp
        (continuous_lfppDistance ξ ρ ε g)
    rw [heq]
    exact Measurable.biInf S hSc fun x _ => measurable_normalizedApproximation_apply ξ ρ ε c x
  · exact measurable_pi_iff.mpr fun pq => measurable_normalizedApproximation_apply ξ ρ ε c _

/-- The conclusions of Propositions 12.3, 12.7, (12.4) and Lemma 12.10 for an
enhanced limit code: a separating Euclidean-lsc metric with finite rational
evaluations equal to the code's array, a length metric with bounded metric
balls, local intrinsic rational density and bounded-path germ access. -/
def EnhancedLimitCodeGood {d : ℕ} (c : JointMetricCode d) : Prop :=
  ∃ D : LSCMetric (Space d), (D : Space d × Space d → ℝ≥0∞) = c.1 ∧
    (∀ pq : (Fin d → ℚ) × (Fin d → ℚ),
      c.2 pq = D.toExtMetric (HigherDimLFPP.ratPt pq.1, HigherDimLFPP.ratPt pq.2) ∧
      c.2 pq < ∞) ∧
    LengthMetricInput D.toExtMetric ∧ MetricBallsBoundedInput D.toExtMetric ∧
    LocalIntrinsicRationalDensityInput D.toExtMetric ∧
    BoundedPathGermAccessInput D.toExtMetric

/-- **SV-12.18.** From the W-graph-law premise and joint convergence in law
of `(W, joint prelimit code)` along the retained subsequence, there are a
deterministic further subsequence `ns` and a Borel function `G` of the field
with `F(W) = G(h)` almost surely, such that almost surely the joint code of
the original prelimit metrics of `h` converges along `ns` and the base field
`h` is good on the original space for the limit metric. -/
theorem exists_originalSpace_good_event_of_noise_graph {d : ℕ} (ξ : ℝ) (ρ : Mollifier d)
    (ε b : ℕ → Scale)
    {Ω S : Type*} [MeasurableSpace Ω]
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Ω → S) (hW : Measurable W) (h : Ω → Distribution d) (hh : Measurable h)
    (ν : Measure (S × JointMetricCode d)) [IsProbabilityMeasure ν]
    (F : S → JointMetricCode d) (hgraph : NoiseGraphInput ν (P.map W) F)
    (hconv : TendstoInDistribution
      (fun n ω => (W ω, prelimitJointCode ξ ρ (ε n) (b n) (h ω))) atTop id (fun _ => P) ν)
    (hlimit : ∀ᵐ w ∂(P.map W), EnhancedLimitCodeGood (F w)) :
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
  have hlimitΩ : ∀ᵐ ω ∂P, EnhancedLimitCodeGood (F (W ω)) :=
    ae_of_ae_map hW.aemeasurable hlimit
  filter_upwards [hlimitΩ, hFG, hlim] with ω hgoodω hFGω hlimω
  change F (W ω) = G (h ω) at hFGω
  rw [hFGω] at hgoodω
  obtain ⟨D, hD1, harr, hlen, hb, hdens, hgerm⟩ := hgoodω
  refine ⟨D, hD1, hlen, hb, hdens, hgerm, ?_, ?_⟩
  · -- epigraph convergence from the first coordinate (Lemma A.4)
    have h1 : Tendsto (fun n => (prelimitJointCode ξ ρ (ε (ns n)) (b (ns n)) (h ω)).1)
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

/-- **SV-12.18 + SV-12.21 on the original probability space.** Under the
W-graph-law premise (ruling Q6), there is one Borel rule `A` of the input
distribution such that, almost surely, for the limit metric `D` of the
original-space subsequence and simultaneously for every continuous `f`:
`A_{h+f} = e^{ξf}·D`, `A_{h+f}` is a length metric, its actual intrinsic
distances in every open `U` are the relative rational envelope of the literal
local formula of `h+f` in `U` (locality), and `A_{h+f+t} = e^{ξt}·A_{h+f}`
for every continuous `t`. -/
theorem exists_borel_assignment_of_noise_graph {d : ℕ} (ξ : ℝ) (ρ : Mollifier d)
    (ε b : ℕ → Scale) (hε : Tendsto (fun n => (ε n).1) atTop (𝓝 0))
    {Ω S : Type*} [MeasurableSpace Ω]
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Ω → S) (hW : Measurable W) (h : Ω → Distribution d) (hh : Measurable h)
    (ν : Measure (S × JointMetricCode d)) [IsProbabilityMeasure ν]
    (F : S → JointMetricCode d) (hgraph : NoiseGraphInput ν (P.map W) F)
    (hconv : TendstoInDistribution
      (fun n ω => (W ω, prelimitJointCode ξ ρ (ε n) (b n) (h ω))) atTop id (fun _ => P) ν)
    (hlimit : ∀ᵐ w ∂(P.map W), EnhancedLimitCodeGood (F w))
    (hlink : RationalLinkRecoveryInput d) :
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
                (A (HigherDimLQGMetric.addFun (h ω) f)).toExtMetric.weylScale ξ t) := by
  obtain ⟨ns, hns, G, _, hFG, hgood⟩ := exists_originalSpace_good_event_of_noise_graph
    ξ ρ ε b P W hW h hh ν F hgraph hconv hlimit
  have hεns : Tendsto (fun n => (ε (ns n)).1) atTop (𝓝 0) := hε.comp hns.tendsto_atTop
  refine ⟨ns, S12.Backward.borelAssignment ξ ρ (ε ∘ ns) (b ∘ ns), hns,
    S12.Backward.measurable_borelAssignment ξ ρ (ε ∘ ns) (b ∘ ns), ?_⟩
  filter_upwards [hgood, hFG] with ω hω hFGω
  obtain ⟨D, hD1, hDgood⟩ := hω
  change F (W ω) = G (h ω) at hFGω
  obtain ⟨hc, hlen, henv, hbuffer⟩ :=
    backward_inputs_of_originalSpaceGoodField ξ ρ (ε ∘ ns) (b ∘ ns) hεns (h ω) D hDgood hlink
  refine ⟨D, by rw [hD1, hFGω], fun f => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact S12.Backward.borelAssignment_eq_weylScale ξ ρ _ _ (h ω) D hc henv hbuffer f
  · rw [S12.Backward.borelAssignment_eq_weighted ξ ρ _ _ (h ω) D hc henv hbuffer f]
    exact D.toExtMetric.weightedMetric_isLength hc _
  · exact fun U hU p => S12.Backward.borelAssignment_internal_eq_localEnvelope
      ξ ρ _ _ (h ω) D hc henv hbuffer f U hU p
  · exact fun t => S12.Backward.borelAssignment_weyl ξ ρ _ _ (h ω) D hc hlen henv hbuffer f t

end PositiveQMetric

#print axioms PositiveQMetric.measurable_prelimitJointCode
#print axioms PositiveQMetric.exists_originalSpace_good_event_of_noise_graph
#print axioms PositiveQMetric.exists_borel_assignment_of_noise_graph
