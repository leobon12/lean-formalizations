import NonposCharge.Proofs.S12Con
import NonposCharge.Proofs.S12Loc
import NonposCharge.Proofs.S16Lnk
import NonposCharge.Proofs.S16Red
import NonposCharge.Proofs.S16SmaCom

/-!
# Proposition 16.6 (`prop:component`): the component of the nonsingular points

The set `𝒫` of the locally regular metrics with the contact property and the link property is invariant under multiplication by weights and contains `𝖣` almost surely, so by Lemma 16.2 it contains `X_η`. By (A5s) disjoint rational balls
have finite distance, simultaneously almost surely. Lemma 16.5 is deterministic.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open scoped NNReal ENNReal

namespace NonposCharge.Proofs
namespace S16Cmp

variable {d : ℕ}

/-- The class `𝒫`: locally regular metrics with the contact property and the link property. -/
def Pr (d : ℕ) : Set (ExtMetric (Space d)) := {D | IsLocallyRegular D ∧ HasContactProperty D ∧ HasLinkProperty D}

/-- (A5s) in the whole space for two fixed disjoint balls, for every admissible input. -/
theorem ae_setDist_lt [NeZero d] (hd : 3 ≤ d) (K : NoiseKernel d) {ξ q : ℝ} {X : Distribution d → LSCMetric (Space d)} (hX : IsStrongExpMetric ξ q X)
    {Ω₁ : Type*} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁] (η : Ω₁ → Distribution d) (hη : IsLGFPlusCont η P₁)
    {z₁ z₂ : Space d} {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) (hdis : Disjoint (Metric.closedBall z₁ r₁) (Metric.closedBall z₂ r₂)) :
    ∀ᵐ ω ∂P₁, setDist (X (η ω)).toExtMetric (Metric.closedBall z₁ r₁) (Metric.closedBall z₂ r₂) < ∞ := by
  refine IsLGFPlusCont.of_type hd K (fun η => setDist (X η).toExtMetric (Metric.closedBall z₁ r₁) (Metric.closedBall z₂ r₂) < ∞) ?_ P₁ η hη
  intro Ω _ P _ η hη
  filter_upwards [hX.ball_finite P η hη ⊤ isConnected_univ z₁ z₂ r₁ r₂ h₁ h₂ (subset_univ _) (subset_univ _) hdis] with ω hω
  exact (iInf₂_mono fun x _ => iInf₂_mono fun y _ => edist_le_internalEDist _ ((X (η ω)).toExtMetric.pt x) ((X (η ω)).toExtMetric.pt y)).trans_lt hω

/-- The same for all pairs of disjoint rational balls simultaneously. -/
theorem ae_rational_balls [NeZero d] (hd : 3 ≤ d) (K : NoiseKernel d) {ξ q : ℝ} {X : Distribution d → LSCMetric (Space d)} (hX : IsStrongExpMetric ξ q X)
    {Ω₁ : Type*} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁] (η : Ω₁ → Distribution d) (hη : IsLGFPlusCont η P₁) :
    ∀ᵐ ω ∂P₁, ∀ (z z' : Space d) (r r' : ℚ), IsRationalPt z → IsRationalPt z' → 0 < r → 0 < r' →
      Disjoint (Metric.closedBall z (r : ℝ)) (Metric.closedBall z' (r' : ℝ)) →
        setDist (X (η ω)).toExtMetric (Metric.closedBall z (r : ℝ)) (Metric.closedBall z' (r' : ℝ)) < ∞ := by
  let pt : (Fin d → ℚ) → Space d := fun u => WithLp.toLp 2 fun i => (u i : ℝ)
  have key : ∀ᵐ ω ∂P₁, ∀ (u u' : Fin d → ℚ) (r r' : ℚ), 0 < r → 0 < r' →
      Disjoint (Metric.closedBall (pt u) (r : ℝ)) (Metric.closedBall (pt u') (r' : ℝ)) →
        setDist (X (η ω)).toExtMetric (Metric.closedBall (pt u) (r : ℝ)) (Metric.closedBall (pt u') (r' : ℝ)) < ∞ := by
    simp only [ae_all_iff]
    exact fun u u' r r' hr hr' hdis => ae_setDist_lt hd K hX P₁ η hη (by exact_mod_cast hr) (by exact_mod_cast hr') hdis
  have hpt : ∀ z : Space d, IsRationalPt z → ∃ u, pt u = z := fun z hz => by
    choose u hu using hz
    exact ⟨u, PiLp.ext fun i => (hu i).symm⟩
  filter_upwards [key] with ω hω z z' r r' hz hz'
  obtain ⟨u, rfl⟩ := hpt z hz
  obtain ⟨u', rfl⟩ := hpt z' hz'
  exact hω u u' r r'

end S16Cmp

/-- **Proposition 16.6** (`prop:component`), the component of the nonsingular points: for every admissible input `η`, almost surely the nonsingular points of `X_η` are dense, have finite distances from each other, and form a separable set. -/
theorem component {d : ℕ} [NeZero d] (hd : 3 ≤ d) {K : NoiseKernel d} {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0)
    {X : Distribution d → LSCMetric (Space d)} (hX : IsStrongExpMetric ξ (charge K ξ) X)
    {Ω₁ : Type*} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁] (η : Ω₁ → Distribution d) (hη : IsLGFPlusCont η P₁) :
    ∀ᵐ ω ∂P₁, OneSeparableDenseComponent (X (η ω)).toExtMetric := by
  obtain ⟨Dinf, hDinf⟩ := (local_convergence (K := K) hd hξ hq).1
  obtain ⟨hca, hcb, -⟩ := contact_property (K := K) hd hξ hq
  obtain ⟨hla, hlb⟩ := link_property (K := K) hd hξ hq
  have hinv : ∀ D ∈ S16Cmp.Pr d, ∀ w : Space d → ℝ, Continuous w → (∀ x, 0 < w x) → weylMet D w ∈ S16Cmp.Pr d := fun D hD w hw hpos =>
    ⟨weylMet_isLocallyRegular hD.1 hw hpos, hcb D hD.1 hD.2.1 w hw hpos, hlb D hD.1 hD.2.2 w hw hpos⟩
  have h := reduce_to_metD hd hξ hq hDinf (S16Cmp.Pr d) (fun _ hD => hD.1) hinv (fun S => by
    filter_upwards [hca Dinf hDinf S, hla Dinf hDinf S] with ω h1 h2
    exact hinv _ ⟨hDinf.regular _, h1, h2⟩ _ (by fun_prop) fun _ => Real.exp_pos _) hX P₁ η hη
  filter_upwards [h, S16Cmp.ae_rational_balls hd K hX P₁ η hη] with ω h1 h2
  exact one_component hd h1.1 h1.2.1 h1.2.2 h2

end NonposCharge.Proofs
