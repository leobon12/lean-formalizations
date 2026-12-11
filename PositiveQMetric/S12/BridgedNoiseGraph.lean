import PositiveQMetric.S12.BridgedOriginal
import PositiveQMetric.S12.RationalReconstruction

/-!
# SV-12.18 from SV-15.5's exported noise graph of the rational array

SV-15.5 (PR-SV-15, `S15.rational_array_noiseGraph`; also `Interfaces.I09EnhancedLimit.noiseGraph`)
exports the Q6 premise for the REAL rational distance array: the joint law of the noise and
`(D(p,q).toReal)_{p,q}` is the graph of a measurable function of the noise. SV-12.18 applies
Lemma A.7 to the joint code (A.4 epigraph of the metric, rational array). The two agree
through the reconstruction of Proposition 12.11 at `U = ℝ^d`:

* `rationalEnvelope_rationalArray_eq`: an lsc separating metric with local rational density
  (a realization limit: `S11Realization.rational_near`) is the 12.18 rational envelope
  `S12.rationalEnvelope` of its own rational array (symmetrization and diagonal convention
  included);
* `arrayJointCode`: the measurable reconstruction of the joint code from a real array;
* `bridged_exists_borel_assignment_of_array_noise_graph`: Proposition 12.18 (SV-12.18 +
  SV-12.21) on the original space, from the SV-15.5 export verbatim
  (`NoiseGraphInput νArr (P.map W) Farr` on the real array), joint convergence in law of
  (noise, prelimit joint code) to the reconstructed limit law, and the realization form of
  the §§12.1–12.4 conclusions for the limit array.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal

namespace PositiveQMetric

open S11

attribute [local instance] epigraphBorel

/-- The Euclidean pair distance is at most the sum of the coordinate distances. -/
theorem euclideanPair_dist_le {d : ℕ} (x y : Space d × Space d) :
    dist (WithLp.toLp 2 x : S12.EuclideanPair d) (WithLp.toLp 2 y) ≤
      dist x.1 y.1 + dist x.2 y.2 := by
  rw [WithLp.prod_dist_eq_of_L2]
  have h1 := dist_nonneg (x := (WithLp.toLp 2 x : S12.EuclideanPair d).fst)
    (y := (WithLp.toLp 2 y : S12.EuclideanPair d).fst)
  have h2 := dist_nonneg (x := (WithLp.toLp 2 x : S12.EuclideanPair d).snd)
    (y := (WithLp.toLp 2 y : S12.EuclideanPair d).snd)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  change dist x.1 y.1 ^ 2 + dist x.2 y.2 ^ 2 ≤ (dist x.1 y.1 + dist x.2 y.2) ^ 2
  nlinarith [dist_nonneg (x := x.1) (y := y.1), dist_nonneg (x := x.2) (y := y.2)]

/-- **Proposition 12.11 at `U = ℝ^d`, envelope form of 12.18.** An lsc separating extended
metric with local rational density is the 12.18 rational envelope of its rational array. -/
theorem rationalEnvelope_rationalArray_eq {d : ℕ} (D : LSCMetric (Space d))
    (hdens : ∀ x : Space d, D.toExtMetric.Nonsingular x → ∀ r : ℝ, 0 < r →
      ∀ θ : ℝ≥0∞, 0 < θ → ∃ q : Fin d → ℚ,
        dist (HigherDimLFPP.ratPt q) x < r ∧ D (x, HigherDimLFPP.ratPt q) < θ)
    (p : Space d × Space d) :
    S12.rationalEnvelope (fun pq => D (HigherDimLFPP.ratPt pq.1, HigherDimLFPP.ratPt pq.2)) p =
      D p := by
  let E := D.toExtMetric
  let a : S12.RationalPairArray d := fun pq => D (HigherDimLFPP.ratPt pq.1, HigherDimLFPP.ratPt pq.2)
  have hsym : S12.symmetrizePairArray a = a := S12.symmetrizePairArray_eq a
    (fun pq => E.comm _ _) (fun q => E.self _)
  change S12.arrayLowerEnvelope S12.rationalPairPoint (S12.symmetrizePairArray a)
    (WithLp.toLp 2 p) = D p
  rw [hsym]
  apply le_antisymm
  · -- the envelope is at most `D p`
    rcases p with ⟨x, y⟩
    refine iSup₂_le fun r hr => ?_
    by_cases htop : D (x, y) = ⊤
    · rw [htop]; exact le_top
    by_cases hxy : x = y
    · subst y
      obtain ⟨q, hq⟩ : ∃ q : Fin d → ℚ, dist (HigherDimLFPP.ratPt q) x < r / 2 :=
        Metric.denseRange_iff.mp HigherDimLFPP.denseRange_ratPt x (r / 2) (by positivity) |>.imp
          fun q hq => by rwa [dist_comm]
      refine iInf₂_le_of_le (q, q) ?_ ?_
      · calc dist (WithLp.toLp 2 (x, x) : S12.EuclideanPair d) (S12.rationalPairPoint (q, q))
            ≤ dist x (HigherDimLFPP.ratPt q) + dist x (HigherDimLFPP.ratPt q) :=
              euclideanPair_dist_le (x, x) (HigherDimLFPP.ratPt q, HigherDimLFPP.ratPt q)
          _ < r := by rw [dist_comm]; linarith
      · change E (HigherDimLFPP.ratPt q, HigherDimLFPP.ratPt q) ≤ _
        rw [E.self]; exact bot_le
    · have hfin : E (x, y) < ⊤ := lt_top_iff_ne_top.mpr htop
      have hx : E.Nonsingular x := ⟨y, Ne.symm hxy, hfin⟩
      have hy : E.Nonsingular y := ⟨x, hxy, by
        change E (y, x) < ⊤; rw [E.comm]; exact hfin⟩
      refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
      have hθ : (0 : ℝ≥0∞) < (η : ℝ≥0∞) / 2 := ENNReal.half_pos (ENNReal.coe_ne_zero.mpr hη.ne')
      obtain ⟨q₁, hq₁, hD₁⟩ := hdens x hx (r / 2) (by positivity) _ hθ
      obtain ⟨q₂, hq₂, hD₂⟩ := hdens y hy (r / 2) (by positivity) _ hθ
      refine iInf₂_le_of_le (q₁, q₂) ?_ ?_
      · calc dist (WithLp.toLp 2 (x, y) : S12.EuclideanPair d) (S12.rationalPairPoint (q₁, q₂))
            ≤ dist x (HigherDimLFPP.ratPt q₁) + dist y (HigherDimLFPP.ratPt q₂) :=
              euclideanPair_dist_le (x, y) (HigherDimLFPP.ratPt q₁, HigherDimLFPP.ratPt q₂)
          _ < r := by rw [dist_comm x, dist_comm y]; linarith
      · change E (HigherDimLFPP.ratPt q₁, HigherDimLFPP.ratPt q₂) ≤ D (x, y) + η
        calc E (HigherDimLFPP.ratPt q₁, HigherDimLFPP.ratPt q₂)
            ≤ E (HigherDimLFPP.ratPt q₁, x) + E (x, HigherDimLFPP.ratPt q₂) := E.triangle _ _ _
          _ ≤ E (HigherDimLFPP.ratPt q₁, x) + (E (x, y) + E (y, HigherDimLFPP.ratPt q₂)) :=
              add_le_add le_rfl (E.triangle _ _ _)
          _ ≤ (η : ℝ≥0∞) / 2 + (E (x, y) + (η : ℝ≥0∞) / 2) := by
              rw [E.comm (HigherDimLFPP.ratPt q₁) x]
              exact add_le_add hD₁.le (add_le_add le_rfl hD₂.le)
          _ = D (x, y) + η := by
              rw [add_comm, add_assoc, ENNReal.add_halves]; rfl
  · -- lower semicontinuity gives `D p ≤ envelope`
    have hf : LowerSemicontinuous (fun z : S12.EuclideanPair d => D (WithLp.ofLp z)) :=
      D.lowerSemicontinuous.comp (WithLp.prod_continuous_ofLp 2 _ _)
    exact lowerSemicontinuous_le_arrayLowerEnvelope S12.rationalPairPoint hf (WithLp.toLp 2 p)

/-- The measurable reconstruction of the joint code from a real rational array. -/
def arrayJointCode {d : ℕ} (a : (Fin d → ℚ) × (Fin d → ℚ) → ℝ) : JointMetricCode d :=
  (S12.rationalEnvelopeAsEpigraph (fun pq => ENNReal.ofReal (a pq)), fun pq => ENNReal.ofReal (a pq))

theorem measurable_arrayJointCode {d : ℕ} :
    Measurable (arrayJointCode (d := d)) := by
  have hm : Measurable fun a : (Fin d → ℚ) × (Fin d → ℚ) → ℝ =>
      fun pq => ENNReal.ofReal (a pq) :=
    Measurable.of_eval fun pq => ENNReal.measurable_ofReal.comp (measurable_pi_apply pq)
  exact (S12.measurable_rationalEnvelope.comp hm).prodMk hm

/-- The realization form of the §§12.1–12.4 conclusions for a limit real array. -/
def RealizationLimitArray {d : ℕ} (hd : 3 ≤ d) (a : (Fin d → ℚ) × (Fin d → ℚ) → ℝ) : Prop :=
  ∃ ρ : S11Realization d, ∀ pq : (Fin d → ℚ) × (Fin d → ℚ),
    a pq = (ρ.metric (by omega) (HigherDimLFPP.ratPt pq.1, HigherDimLFPP.ratPt pq.2)).toReal

theorem realizationLimitCode_of_array {d : ℕ} (hd : 3 ≤ d)
    {a : (Fin d → ℚ) × (Fin d → ℚ) → ℝ} (ha : RealizationLimitArray hd a) :
    RealizationLimitCode hd (arrayJointCode a) := by
  obtain ⟨ρ, hρ⟩ := ha
  have hd0 : 0 < d := by omega
  have harr : (fun pq : (Fin d → ℚ) × (Fin d → ℚ) => ENNReal.ofReal (a pq)) =
      fun pq => ρ.metric hd0 (HigherDimLFPP.ratPt pq.1, HigherDimLFPP.ratPt pq.2) := by
    funext pq
    rw [hρ pq]
    exact ENNReal.ofReal_toReal (ρ.rational_pairs hd0 pq.1 pq.2).1.ne
  refine ⟨ρ, ?_, fun pq => congrFun harr pq⟩
  funext p
  change S12.rationalEnvelope (fun pq => ENNReal.ofReal (a pq)) p = ρ.metric hd0 p
  rw [harr]
  exact rationalEnvelope_rationalArray_eq (ρ.metric hd0) (ρ.rational_near hd0) p

/-- **Proposition 12.18 (SV-12.18 + SV-12.21) from the SV-15.5 export.** Premises:
* `hgraph`: SV-15.5's noise graph of the real rational array, verbatim;
* `hconv`: joint convergence in law of (noise, prelimit joint code) along the retained
  subsequence to the reconstructed limit law (SV-11.2 enhanced extraction);
* `hreal`: the realization form of §§12.1–12.4 for law-a.e. limit array.
No other input: Lemma 12.8 and the enhanced-limit geometry are discharged. -/
theorem bridged_exists_borel_assignment_of_array_noise_graph {d : ℕ} (hd : 3 ≤ d) (ξ : ℝ)
    (ρ : Mollifier d) (ε b : ℕ → Scale) (hε : Tendsto (fun n => (ε n).1) atTop (𝓝 0))
    {Ω S : Type*} [MeasurableSpace Ω]
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Ω → S) (hW : Measurable W) (h : Ω → Distribution d) (hh : Measurable h)
    (νArr : Measure (S × ((Fin d → ℚ) × (Fin d → ℚ) → ℝ))) [IsProbabilityMeasure νArr]
    (Farr : S → (Fin d → ℚ) × (Fin d → ℚ) → ℝ) (hgraph : NoiseGraphInput νArr (P.map W) Farr)
    (hconv : TendstoInDistribution
      (fun n ω => (W ω, prelimitJointCode ξ ρ (ε n) (b n) (h ω))) atTop id (fun _ => P)
      (νArr.map (Prod.map id arrayJointCode)))
    (hreal : ∀ᵐ w ∂(P.map W), RealizationLimitArray hd (Farr w)) :
    ∃ (ns : ℕ → ℕ) (A : Distribution d → LSCMetric (Space d)),
      StrictMono ns ∧
      @Measurable _ _ _ (S12.Backward.metricEpigraphMeasurableSpace _) A ∧
      ∀ᵐ ω ∂P, ∃ D : LSCMetric (Space d),
        (D : Space d × Space d → ℝ≥0∞) = (arrayJointCode (Farr (W ω))).1 ∧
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
  exact bridged_exists_borel_assignment_of_noise_graph hd ξ ρ ε b hε P W hW h hh
    (νArr.map (Prod.map id arrayJointCode)) (arrayJointCode ∘ Farr)
    (noiseGraphInput_map hgraph measurable_arrayJointCode) hconv
    (hreal.mono fun _ hw => realizationLimitCode_of_array hd hw)

end PositiveQMetric

#print axioms PositiveQMetric.rationalEnvelope_rationalArray_eq
#print axioms PositiveQMetric.measurable_arrayJointCode
#print axioms PositiveQMetric.realizationLimitCode_of_array
#print axioms PositiveQMetric.bridged_exists_borel_assignment_of_array_noise_graph
