import PositiveQMetric.S11.BoundaryDistances
import PositiveQMetric.S11.BoundaryEpigraph
import SupercriticalLQGUniqueness.Frozen.LSCTendsto

/-!
# Recovery and measurability of the literal limit

SV-11.7, Proposition 12.3, paper text lines 2243–2260. The retained
epigraph coordinate is identified with (12.3) using the original smooth
length metrics and scalar boundary limits. All assertions precede the
triangle proof, so no metric axioms are assumed for the envelope.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

local instance {d : ℕ} : MeasurableSpace (Appendix.EpigraphFun (Space d × Space d)) := borel _

/-- The existing smooth distance as a nonnegative lsc epigraph coordinate. -/
def smoothDistanceEpigraph {d : ℕ} (D : HigherDimLQGMetric.ContMetric d) :
    Appendix.EpigraphFun (Space d × Space d) :=
  ⟨fun p => ENNReal.ofReal (D.1 p),
    (ENNReal.continuous_ofReal.comp D.continuous_apply).lowerSemicontinuous⟩

/-- The literal envelope, now packaged with its proved lsc property. -/
def boundaryEnvelopeEpigraph {d : ℕ} (b : RationalCube d → RationalCube d → ℝ≥0∞) :
    Appendix.EpigraphFun (Space d × Space d) :=
  ⟨fun p => boundaryEnvelope b p.1 p.2, lowerSemicontinuous_boundaryEnvelope b⟩

theorem boundaryEnvelopeEpigraph_eq_retained {d : ℕ} (hd : 0 < d)
    (Dn : ℕ → HigherDimLQGMetric.ContMetric d) (hDn : ∀ n, (Dn n).IsLength)
    (b : RationalCube d → RationalCube d → ℝ≥0∞)
    (E : Appendix.EpigraphFun (Space d × Space d))
    (hE : Appendix.EpigraphFun.EpiConverges (fun n => smoothDistanceEpigraph (Dn n)) E)
    (hboundary : ∀ V W : RationalCube d,
      Tendsto (fun n => ⨅ u ∈ frontier V.openSet, ⨅ v ∈ frontier W.openSet,
        ENNReal.ofReal ((Dn n).1 (u, v))) atTop (𝓝 (b V W))) :
    boundaryEnvelopeEpigraph b = E := by
  apply Appendix.EpigraphFun.ext
  intro p
  exact boundaryEnvelope_eq_retainedEpi hd b (fun n => smoothDistanceEpigraph (Dn n)) E hE
    (fun n x => by
      change ENNReal.ofReal ((Dn n).1 (x, x)) = 0
      rw [(Dn n).apply_self, ENNReal.ofReal_zero]) hboundary
    (boundaryEnvelope_epiLower Dn hDn b hboundary) p.1 p.2

/-- Both exact clauses (1.1)–(1.2), including singular diagonal points and
infinite off-diagonal distances, hold for the envelope. -/
theorem boundaryEnvelope_epiConverges {d : ℕ} (hd : 0 < d)
    (Dn : ℕ → HigherDimLQGMetric.ContMetric d) (hDn : ∀ n, (Dn n).IsLength)
    (b : RationalCube d → RationalCube d → ℝ≥0∞)
    (E : Appendix.EpigraphFun (Space d × Space d))
    (hE : Appendix.EpigraphFun.EpiConverges (fun n => smoothDistanceEpigraph (Dn n)) E)
    (hboundary : ∀ V W : RationalCube d,
      Tendsto (fun n => ⨅ u ∈ frontier V.openSet, ⨅ v ∈ frontier W.openSet,
        ENNReal.ofReal ((Dn n).1 (u, v))) atTop (𝓝 (b V W))) :
    Appendix.EpigraphFun.EpiConverges (fun n => smoothDistanceEpigraph (Dn n))
      (boundaryEnvelopeEpigraph b) := by
  rw [boundaryEnvelopeEpigraph_eq_retained hd Dn hDn b E hE hboundary]
  exact hE

/-- Direct compatibility with the already existing generic `LSCTendsto`.
This changes only the value carrier from `ENNReal` to `EReal`. -/
theorem epiConverges_iff_lscTendsto {X : Type*} [TopologicalSpace X]
    (F : ℕ → Appendix.EpigraphFun (X × X)) (E : Appendix.EpigraphFun (X × X)) :
    Appendix.EpigraphFun.EpiConverges F E ↔
      SupercriticalLQGUniqueness.LSCTendsto
        (fun n p => (F n p : EReal)) (fun p => (E p : EReal)) := by
  have hm : Monotone ((↑) : ℝ≥0∞ → EReal) :=
    EReal.coe_ennreal_strictMono.monotone
  have hmi : ∀ f : ℕ → ℝ≥0∞,
      ((liminf f atTop : ℝ≥0∞) : EReal) = liminf (fun n => (f n : EReal)) atTop := by
    intro f
    exact hm.map_liminf_of_continuousAt _ continuous_coe_ennreal_ereal.continuousAt
  constructor
  · intro h
    refine ⟨fun p q hp => ?_, fun q => ?_⟩
    · rw [← hmi]
      exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (h.1 p q hp)
    · obtain ⟨p, hp, hFp⟩ := h.2 q
      exact ⟨p, hp, continuous_coe_ennreal_ereal.continuousAt.tendsto.comp hFp⟩
  · intro h
    refine ⟨fun p q hp => ?_, fun q => ?_⟩
    · apply EReal.coe_ennreal_le_coe_ennreal_iff.mp
      rw [hmi]
      exact h.1 p q hp
    · obtain ⟨p, hp, hFp⟩ := h.2 q
      exact ⟨p, hp, by simpa only [Function.comp_def, EReal.toENNReal_coe] using
        EReal.continuous_toENNReal.continuousAt.tendsto.comp hFp⟩

/-- The measurable retained epigraph coordinate gives random-element
measurability of the literal envelope on the common good-event carrier. -/
theorem measurable_boundaryEnvelopeEpigraph {d : ℕ} (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω]
    (Dn : Ω → ℕ → HigherDimLQGMetric.ContMetric d) (hDn : ∀ ω n, (Dn ω n).IsLength)
    (b : Ω → RationalCube d → RationalCube d → ℝ≥0∞)
    (E : Ω → Appendix.EpigraphFun (Space d × Space d)) (hEm : Measurable E)
    (hE : ∀ ω, Appendix.EpigraphFun.EpiConverges
      (fun n => smoothDistanceEpigraph (Dn ω n)) (E ω))
    (hboundary : ∀ ω (V W : RationalCube d),
      Tendsto (fun n => ⨅ u ∈ frontier V.openSet, ⨅ v ∈ frontier W.openSet,
        ENNReal.ofReal ((Dn ω n).1 (u, v))) atTop (𝓝 (b ω V W))) :
    Measurable (fun ω => boundaryEnvelopeEpigraph (b ω)) := by
  have heq : (fun ω => boundaryEnvelopeEpigraph (b ω)) = E :=
    funext fun ω => boundaryEnvelopeEpigraph_eq_retained hd (Dn ω) (hDn ω) (b ω) (E ω)
      (hE ω) (hboundary ω)
  rw [heq]
  exact hEm

end PositiveQMetric

#print axioms PositiveQMetric.boundaryEnvelope_epiConverges
#print axioms PositiveQMetric.epiConverges_iff_lscTendsto
#print axioms PositiveQMetric.measurable_boundaryEnvelopeEpigraph
