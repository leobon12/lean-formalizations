import PositiveQMetric.S12.B_Inputs
import PositiveQMetric.S12.B_20_Array

/-!
# One Borel assignment, local intrinsic reconstruction and simultaneous Weyl scaling

SV-12.21, final assembly of Proposition 12.18, paper pp. 50–51, text lines
2682–2730. The assignment is the literal buffered formula followed by the
proved countable metric tests and the infinite-discrete convention. Earlier
SV-12.13 and SV-12.18 conclusions remain explicitly named conditional inputs;
no determination by the noise or field is asserted here.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
namespace PositiveQMetric.S12.Backward

theorem localRationalEnvelope_congr {d : ℕ} (U : Set (Space d))
    {a b : RationalPairArray d}
    (hab : ∀ p, HigherDimLFPP.ratPt p.1 ∈ U → HigherDimLFPP.ratPt p.2 ∈ U → a p = b p)
    (p : Space d × Space d) : localRationalEnvelope U a p = localRationalEnvelope U b p := by
  have heq : (fun q : RationalPairsIn U => a q.1) = fun q : RationalPairsIn U => b q.1 :=
    funext fun q => hab q.1 q.2.1 q.2.2
  unfold localRationalEnvelope
  rw [heq]

theorem localRationalEnvelope_univ {d : ℕ} (a : RationalPairArray d)
    (p : Space d × Space d) : localRationalEnvelope univ a p =
      arrayLowerEnvelope rationalPairPoint a (WithLp.toLp 2 p) := by
  unfold localRationalEnvelope arrayLowerEnvelope RationalPairsIn
  simp only [iInf_subtype, mem_univ, and_self, iInf_true]

theorem intrinsicRationalArray_swap {d : ℕ} (D : ExtMetric (Space d))
    (p : (Fin d → ℚ) × (Fin d → ℚ)) :
    intrinsicRationalArray D univ p.swap = intrinsicRationalArray D univ p := by
  rw [intrinsicRationalArray_apply D univ _ (mem_univ _) (mem_univ _),
    intrinsicRationalArray_apply D univ _ (mem_univ _) (mem_univ _)]
  exact D.internal_comm univ _ _

theorem intrinsicRationalArray_self {d : ℕ} (D : ExtMetric (Space d))
    (p : Fin d → ℚ) : intrinsicRationalArray D univ (p, p) = 0 := by
  rw [intrinsicRationalArray_apply D univ _ (mem_univ _) (mem_univ _)]
  exact D.internal_self univ _

/-- The buffered formula is the actual weighted intrinsic distance on all
endpoints, simultaneously for every perturbation and every open domain. -/
theorem local_buffered_reconstruction {d : ℕ} (ξ : ℝ) (ρ : Mollifier d)
    (ε a : ℕ → Scale) (h : Distribution d) (D : LSCMetric (Space d))
    (hD : Continuous D.toExtMetric.val)
    (henv : WeightedIntrinsicEnvelopeInput D hD)
    (hbuffer : OriginalSpaceWeightedBufferedInput ξ ρ ε a h D hD)
    (f : C(Space d, ℝ)) (U : Set (Space d)) (hU : IsOpen U) (p : U × U) :
    (D.toExtMetric.weightedMetric hD (PositiveWeight.exp ξ f)).internal U p =
      localRationalEnvelope U
        (bufferedLFPPArray ξ ρ ε a U (HigherDimLQGMetric.addFun h f)) (p.1, p.2) := by
  rw [henv (PositiveWeight.exp ξ f) U hU p]
  apply localRationalEnvelope_congr
  intro q hq₁ hq₂
  exact (intrinsicRationalArray_apply _ U q hq₁ hq₂).trans
    (hbuffer f U hU q hq₁ hq₂).symm

/-- Global rational-envelope reconstruction identifies the array envelope
with the actual weighted metric, so its validity tests pass. -/
theorem global_buffered_envelope_eq_weighted {d : ℕ} (ξ : ℝ) (ρ : Mollifier d)
    (ε a : ℕ → Scale) (h : Distribution d) (D : LSCMetric (Space d))
    (hD : Continuous D.toExtMetric.val)
    (henv : WeightedIntrinsicEnvelopeInput D hD)
    (hbuffer : OriginalSpaceWeightedBufferedInput ξ ρ ε a h D hD)
    (f : C(Space d, ℝ)) :
    rationalEnvelope (bufferedLFPPArray ξ ρ ε a univ (HigherDimLQGMetric.addFun h f)) =
      (D.toExtMetric.weightedMetric hD (PositiveWeight.exp ξ f) : Space d × Space d → ℝ≥0∞) := by
  let W := D.toExtMetric.weightedMetric hD (PositiveWeight.exp ξ f)
  have harr : bufferedLFPPArray ξ ρ ε a univ (HigherDimLQGMetric.addFun h f) =
      intrinsicRationalArray W univ := by
    funext p
    exact (hbuffer f univ isOpen_univ p (mem_univ _) (mem_univ _)).trans
      (intrinsicRationalArray_apply W univ p (mem_univ _) (mem_univ _)).symm
  rw [harr]
  have hsym := symmetrizePairArray_eq (intrinsicRationalArray W univ)
    (intrinsicRationalArray_swap W) (intrinsicRationalArray_self W)
  funext p
  change arrayLowerEnvelope rationalPairPoint
    (symmetrizePairArray (intrinsicRationalArray W univ)) (WithLp.toLp 2 p) = W p
  rw [hsym, ← localRationalEnvelope_univ]
  exact (henv (PositiveWeight.exp ξ f) univ isOpen_univ
    (⟨p.1, mem_univ _⟩, ⟨p.2, mem_univ _⟩)).symm.trans
    (W.internal_univ (D.toExtMetric.weightedMetric_isLength hD _) p.1 p.2)

/-- The single rule on every distributional input. Its definition does not
refer to a good field event, a base metric, or a decomposition of its input. -/
def borelAssignment {d : ℕ} (ξ : ℝ) (ρ : Mollifier d) (ε a : ℕ → Scale)
    (g : Distribution d) : LSCMetric (Space d) :=
  borelMetricOfArray (bufferedLFPPArray ξ ρ ε a univ g)

theorem measurable_borelAssignment {d : ℕ} (ξ : ℝ) (ρ : Mollifier d)
    (ε a : ℕ → Scale) :
    @Measurable (Distribution d) (LSCMetric (Space d)) _
      (metricEpigraphMeasurableSpace _) (borelAssignment ξ ρ ε a) :=
  measurable_borelMetricOfArray.comp (measurable_bufferedLFPPArray ξ ρ ε a univ)

/-- The fallback changes no relevant field-plus-continuous-function input. -/
theorem borelAssignment_eq_weighted {d : ℕ} (ξ : ℝ) (ρ : Mollifier d)
    (ε a : ℕ → Scale) (h : Distribution d) (D : LSCMetric (Space d))
    (hD : Continuous D.toExtMetric.val)
    (henv : WeightedIntrinsicEnvelopeInput D hD)
    (hbuffer : OriginalSpaceWeightedBufferedInput ξ ρ ε a h D hD)
    (f : C(Space d, ℝ)) :
    (borelAssignment ξ ρ ε a (HigherDimLQGMetric.addFun h f)).toExtMetric =
      D.toExtMetric.weightedMetric hD (PositiveWeight.exp ξ f) := by
  have heq := global_buffered_envelope_eq_weighted ξ ρ ε a h D hD henv hbuffer f
  have hvalid : SupercriticalLQGUniqueness.IsExtMetric
      (rationalEnvelope (bufferedLFPPArray ξ ρ ε a univ (HigherDimLQGMetric.addFun h f))) :=
    heq.symm ▸ (D.toExtMetric.weightedMetric hD (PositiveWeight.exp ξ f)).isExtMetric
  apply ExtMetric.ext
  intro p
  exact congrFun ((borelMetricOfArray_eq_of_valid _ hvalid).trans heq) p

/-- Actual intrinsic distances are recovered by the local formula, on the
same event and for every continuous perturbation. -/
theorem borelAssignment_internal_eq_localEnvelope {d : ℕ} (ξ : ℝ) (ρ : Mollifier d)
    (ε a : ℕ → Scale) (h : Distribution d) (D : LSCMetric (Space d))
    (hD : Continuous D.toExtMetric.val)
    (henv : WeightedIntrinsicEnvelopeInput D hD)
    (hbuffer : OriginalSpaceWeightedBufferedInput ξ ρ ε a h D hD)
    (f : C(Space d, ℝ)) (U : Set (Space d)) (hU : IsOpen U) (p : U × U) :
    (borelAssignment ξ ρ ε a (HigherDimLQGMetric.addFun h f)).toExtMetric.internal U p =
      localRationalEnvelope U
        (bufferedLFPPArray ξ ρ ε a U (HigherDimLQGMetric.addFun h f)) (p.1, p.2) := by
  rw [borelAssignment_eq_weighted ξ ρ ε a h D hD henv hbuffer f]
  exact local_buffered_reconstruction ξ ρ ε a h D hD henv hbuffer f U hU p

/-- The entire countable local array factors measurably through restriction. -/
theorem exists_bufferedLFPPArray_restriction_factor {d : ℕ} (ξ : ℝ) (ρ : Mollifier d)
    (ε a : ℕ → Scale) (hε : Tendsto (fun n => (ε n).1) atTop (𝓝 0))
    (U : TopologicalSpace.Opens (Space d)) :
    ∃ F : HigherDimLQGMetric.DistOn U → RationalPairArray d, Measurable F ∧
      ∀ g : Distribution d, bufferedLFPPArray ξ ρ ε a U g =
        F (HigherDimLQGMetric.restrictTo U g) := by
  choose F hF hFeq using fun p : (Fin d → ℚ) × (Fin d → ℚ) =>
    exists_bufferedLFPP_restriction_factor ξ ρ ε a hε U
      (HigherDimLFPP.ratPt p.1) (HigherDimLFPP.ratPt p.2)
  exact ⟨fun g p => F p g, measurable_pi_lambda fun p => hF p,
    fun g => funext fun p => hFeq p g⟩

/-- The entire relative envelope in the countable epigraph encoding. Only
its restriction to U × U is used as an actual intrinsic metric. -/
def localArrayAsEpigraph {d : ℕ} (U : Set (Space d)) (a : RationalPairArray d) :
    Appendix.EpigraphFun (EuclideanPair d) :=
  arrayEnvelopeAsEpigraph (fun q : RationalPairsIn U => rationalPairPoint q.1)
    (fun q => a q.1)

theorem measurable_localArrayAsEpigraph {d : ℕ} (U : Set (Space d)) :
    @Measurable (RationalPairArray d) (Appendix.EpigraphFun (EuclideanPair d))
      _ (borel _) (localArrayAsEpigraph U) :=
  (measurable_arrayEnvelopeAsEpigraph
    (fun q : RationalPairsIn U => rationalPairPoint q.1)).comp
      (Measurable.of_eval fun q => measurable_pi_apply q.1)

/-- A Borel local epigraph-valued rule on all restricted distributional inputs.
It is defined independently of any good-event decomposition. -/
theorem exists_localEnvelope_restriction_factor {d : ℕ} (ξ : ℝ) (ρ : Mollifier d)
    (ε a : ℕ → Scale) (hε : Tendsto (fun n => (ε n).1) atTop (𝓝 0))
    (U : TopologicalSpace.Opens (Space d)) :
    ∃ F : HigherDimLQGMetric.DistOn U → Appendix.EpigraphFun (EuclideanPair d),
      @Measurable _ _ _ (borel _) F ∧
      ∀ (g : Distribution d) (p : Space d × Space d),
        localRationalEnvelope U (bufferedLFPPArray ξ ρ ε a U g) p =
          F (HigherDimLQGMetric.restrictTo U g) (WithLp.toLp 2 p) := by
  obtain ⟨κ, hκ, hκeq⟩ := exists_bufferedLFPPArray_restriction_factor ξ ρ ε a hε U
  let F : HigherDimLQGMetric.DistOn U → Appendix.EpigraphFun (EuclideanPair d) :=
    fun g => localArrayAsEpigraph (U : Set (Space d)) (κ g)
  have hF : @Measurable _ _ _ (borel _) F :=
    (measurable_localArrayAsEpigraph (U : Set (Space d))).comp hκ
  refine ⟨F, hF, ?_⟩
  intro g p
  change localRationalEnvelope U (bufferedLFPPArray ξ ρ ε a U g) p =
    localRationalEnvelope U (κ (HigherDimLQGMetric.restrictTo U g)) p
  rw [hκeq g]

/-- The already-proved length calculus gives the exact exponential composition
law, for arbitrary continuous functions without global bounds. -/
theorem weylScale_comp_continuous {d : ℕ} (D : ExtMetric (Space d))
    (hD : Continuous D.val) (hlen : LengthMetricInput D) (ξ : ℝ)
    (f t : C(Space d, ℝ)) :
    (D.weightedMetric hD (PositiveWeight.exp ξ f)).weylScale ξ t =
      D.weylScale ξ (f + t) := by
  let w := PositiveWeight.exp ξ f
  let v := PositiveWeight.exp ξ t
  let W := D.weightedMetric hD w
  have hw : Continuous (w ∘ D.val) := w.continuous.comp hD
  have hv : Continuous (v ∘ D.val) := v.continuous.comp hD
  have hW : Continuous W.val := hD.comp (D.continuous_from_weighted w hw w.pos)
  funext p
  rcases p with ⟨x, y⟩
  change W.weightedArclength v (x, y) = D.weightedArclength (PositiveWeight.exp ξ (f + t)) (x, y)
  rw [W.weightedArclength_eq hW, D.weightedArclength_eq hD]
  change (D.weighted w hw w.pos).weightedDistOn v univ (x, y) = _
  rw [D.weightedDistOn_comp hlen v w hv hw v.pos w.pos]
  congr 1
  funext x
  change Real.exp (ξ * t x) * Real.exp (ξ * f x) = Real.exp (ξ * (f x + t x))
  rw [mul_add, Real.exp_add, mul_comm]

/-- The global equality in the literal arclength vocabulary of Definition 1.1. -/
theorem borelAssignment_eq_weylScale {d : ℕ} (ξ : ℝ) (ρ : Mollifier d)
    (ε a : ℕ → Scale) (h : Distribution d) (D : LSCMetric (Space d))
    (hD : Continuous D.toExtMetric.val)
    (henv : WeightedIntrinsicEnvelopeInput D hD)
    (hbuffer : OriginalSpaceWeightedBufferedInput ξ ρ ε a h D hD)
    (f : C(Space d, ℝ)) :
    (borelAssignment ξ ρ ε a (HigherDimLQGMetric.addFun h f) : Space d × Space d → ℝ≥0∞) =
      D.toExtMetric.weylScale ξ f := by
  funext p
  change (borelAssignment ξ ρ ε a (HigherDimLQGMetric.addFun h f)).toExtMetric p = _
  rw [borelAssignment_eq_weighted ξ ρ ε a h D hD henv hbuffer f]
  exact D.toExtMetric.weightedMetric_apply hD (PositiveWeight.exp ξ f) p

/-- Simultaneous Weyl scaling after every further continuous perturbation.
No assumption says the second perturbation is independent of the field. -/
theorem borelAssignment_weyl {d : ℕ} (ξ : ℝ) (ρ : Mollifier d)
    (ε a : ℕ → Scale) (h : Distribution d) (D : LSCMetric (Space d))
    (hD : Continuous D.toExtMetric.val) (hlen : LengthMetricInput D.toExtMetric)
    (henv : WeightedIntrinsicEnvelopeInput D hD)
    (hbuffer : OriginalSpaceWeightedBufferedInput ξ ρ ε a h D hD)
    (f t : C(Space d, ℝ)) :
    (borelAssignment ξ ρ ε a (HigherDimLQGMetric.addFun
      (HigherDimLQGMetric.addFun h f) t) : Space d × Space d → ℝ≥0∞) =
        (borelAssignment ξ ρ ε a (HigherDimLQGMetric.addFun h f)).toExtMetric.weylScale ξ t := by
  rw [HigherDimLQGMetric.addFun_addFun,
    borelAssignment_eq_weylScale ξ ρ ε a h D hD henv hbuffer (f + t),
    borelAssignment_eq_weighted ξ ρ ε a h D hD henv hbuffer f]
  exact (weylScale_comp_continuous D.toExtMetric hD hlen ξ f t).symm

/-- The global assignment's actual internal distance depends only on the
input restriction on every relevant good-field-plus-continuous input. -/
theorem borelAssignment_internal_local {d : ℕ} (ξ : ℝ) (ρ : Mollifier d)
    (ε a : ℕ → Scale) (hε : Tendsto (fun n => (ε n).1) atTop (𝓝 0))
    (h₁ h₂ : Distribution d) (D₁ D₂ : LSCMetric (Space d))
    (hc₁ : Continuous D₁.toExtMetric.val) (hc₂ : Continuous D₂.toExtMetric.val)
    (henv₁ : WeightedIntrinsicEnvelopeInput D₁ hc₁)
    (henv₂ : WeightedIntrinsicEnvelopeInput D₂ hc₂)
    (hb₁ : OriginalSpaceWeightedBufferedInput ξ ρ ε a h₁ D₁ hc₁)
    (hb₂ : OriginalSpaceWeightedBufferedInput ξ ρ ε a h₂ D₂ hc₂)
    (f₁ f₂ : C(Space d, ℝ)) (U : TopologicalSpace.Opens (Space d))
    (heq : HigherDimLQGMetric.restrictTo U (HigherDimLQGMetric.addFun h₁ f₁) =
      HigherDimLQGMetric.restrictTo U (HigherDimLQGMetric.addFun h₂ f₂)) (p : U × U) :
    (borelAssignment ξ ρ ε a (HigherDimLQGMetric.addFun h₁ f₁)).toExtMetric.internal U p =
      (borelAssignment ξ ρ ε a (HigherDimLQGMetric.addFun h₂ f₂)).toExtMetric.internal U p := by
  rw [borelAssignment_internal_eq_localEnvelope ξ ρ ε a h₁ D₁ hc₁ henv₁ hb₁ f₁ U U.isOpen p,
    borelAssignment_internal_eq_localEnvelope ξ ρ ε a h₂ D₂ hc₂ henv₂ hb₂ f₂ U U.isOpen p]
  apply localRationalEnvelope_congr
  intro q _ _
  exact bufferedLFPP_eq_of_restrictTo_eq ξ ρ ε a hε U heq _ _

/-- For a fixed open domain the actual intrinsic metrics have one Borel
rule of the input restriction, on all relevant field-plus-continuous inputs. -/
theorem exists_borel_intrinsic_restriction_rule {d : ℕ} (ξ : ℝ) (ρ : Mollifier d)
    (ε a : ℕ → Scale) (hε : Tendsto (fun n => (ε n).1) atTop (𝓝 0))
    (U : TopologicalSpace.Opens (Space d)) :
    ∃ F : HigherDimLQGMetric.DistOn U → Appendix.EpigraphFun (EuclideanPair d),
      @Measurable _ _ _ (borel _) F ∧
      ∀ (h : Distribution d) (D : LSCMetric (Space d))
        (hc : Continuous D.toExtMetric.val),
        WeightedIntrinsicEnvelopeInput D hc →
        OriginalSpaceWeightedBufferedInput ξ ρ ε a h D hc →
        ∀ (f : C(Space d, ℝ)) (p : U × U),
          (borelAssignment ξ ρ ε a (HigherDimLQGMetric.addFun h f)).toExtMetric.internal U p =
            F (HigherDimLQGMetric.restrictTo U (HigherDimLQGMetric.addFun h f))
              (WithLp.toLp 2 (p.1, p.2)) := by
  obtain ⟨F, hF, hFeq⟩ := exists_localEnvelope_restriction_factor ξ ρ ε a hε U
  refine ⟨F, hF, ?_⟩
  intro h D hc henv hbuffer f p
  exact (borelAssignment_internal_eq_localEnvelope ξ ρ ε a h D hc henv hbuffer f U U.isOpen p).trans
    (hFeq (HigherDimLQGMetric.addFun h f) (p.1, p.2))

/-- Conditional assembly of SV-12.21. One Borel rule works on the original
single probability-one event, simultaneously in all continuous perturbations,
all open domains, and every further continuous perturbation. The named inputs
are earlier-step obligations, and this theorem does not close their graph nodes. -/
theorem exists_borel_assignment_of_weighted_buffered_inputs {d : ℕ}
    (ξ : ℝ) (ρ : Mollifier d) (ε a : ℕ → Scale)
    (μ : Measure (Distribution d)) (baseMetric : Distribution d → LSCMetric (Space d))
    (hgood : ∀ᵐ h ∂μ, ∃ hc : Continuous (baseMetric h).toExtMetric.val,
      LengthMetricInput (baseMetric h).toExtMetric ∧
      WeightedIntrinsicEnvelopeInput (baseMetric h) hc ∧
      OriginalSpaceWeightedBufferedInput ξ ρ ε a h (baseMetric h) hc) :
    ∃ A : Distribution d → LSCMetric (Space d),
      @Measurable _ _ _ (metricEpigraphMeasurableSpace _) A ∧
      ∀ᵐ h ∂μ, ∀ f : C(Space d, ℝ),
        (A (HigherDimLQGMetric.addFun h f) : Space d × Space d → ℝ≥0∞) =
          (baseMetric h).toExtMetric.weylScale ξ f ∧
        (A (HigherDimLQGMetric.addFun h f)).toExtMetric.IsLength ∧
        (∀ (U : Set (Space d)), IsOpen U → ∀ p : U × U,
          (A (HigherDimLQGMetric.addFun h f)).toExtMetric.internal U p =
            localRationalEnvelope U
              (bufferedLFPPArray ξ ρ ε a U (HigherDimLQGMetric.addFun h f)) (p.1, p.2)) ∧
        (∀ t : C(Space d, ℝ),
          (A (HigherDimLQGMetric.addFun (HigherDimLQGMetric.addFun h f) t) :
            Space d × Space d → ℝ≥0∞) =
              (A (HigherDimLQGMetric.addFun h f)).toExtMetric.weylScale ξ t) := by
  refine ⟨borelAssignment ξ ρ ε a, measurable_borelAssignment ξ ρ ε a, ?_⟩
  filter_upwards [hgood] with h hh
  obtain ⟨hc, hlen, henv, hbuffer⟩ := hh
  intro f
  refine ⟨borelAssignment_eq_weylScale ξ ρ ε a h (baseMetric h) hc henv hbuffer f, ?_,
    fun U hU p => borelAssignment_internal_eq_localEnvelope
      ξ ρ ε a h (baseMetric h) hc henv hbuffer f U hU p,
    fun t => borelAssignment_weyl ξ ρ ε a h (baseMetric h) hc hlen henv hbuffer f t⟩
  rw [borelAssignment_eq_weighted ξ ρ ε a h (baseMetric h) hc henv hbuffer f]
  exact (baseMetric h).toExtMetric.weightedMetric_isLength hc _

end PositiveQMetric.S12.Backward

#print axioms PositiveQMetric.S12.Backward.borelAssignment_eq_weighted
#print axioms PositiveQMetric.S12.Backward.borelAssignment_internal_eq_localEnvelope
#print axioms PositiveQMetric.S12.Backward.measurable_borelAssignment

#print axioms PositiveQMetric.S12.Backward.weylScale_comp_continuous
#print axioms PositiveQMetric.S12.Backward.borelAssignment_weyl
#print axioms PositiveQMetric.S12.Backward.exists_borel_assignment_of_weighted_buffered_inputs

#print axioms PositiveQMetric.S12.Backward.exists_borel_intrinsic_restriction_rule
