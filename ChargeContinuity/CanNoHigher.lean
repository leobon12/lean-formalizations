import ChargeContinuity.CanNoAssign
import ChargeContinuity.StatementCanonical
import AllChargeCovariance.StatementCheckMetric
import NonposCharge.Proofs.S15Sca
import NonposCharge.Proofs.S14Ax

/-!
# Normalized canonical metrics, `d ≥ 3`, every sign of the charge

* `isStrongMetric_smul`: `c D` is a strong metric with the same parameters.
* `exists_normalized_higher`: a normalized canonical metric at one parameter.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric AllChargeCovariance StrongConfluence
open scoped Distributions ENNReal

namespace ChargeContinuity.CanNo

variable {d : ℕ}

/-! ### `d ≥ 3` -/

/-- **A deterministic multiple of a strong metric is a strong metric with the same parameters**, `d ≥ 3`, every sign of the charge. -/
theorem isStrongMetric_smul {ψ q : ℝ} {D : Distr d → LSCMetric (Space d)} (hD : IsStrongMetric ψ q D) {c : ℝ} (hc : 0 < c) : IsStrongMetric ψ q fun g => ST.smul c hc (D g) := by
  have e : ∀ E : Distr d → LSCMetric (Space d), (∀ g p, E g p = ENNReal.ofReal c * D g p) → E = fun g => ST.smul c hc (D g) := fun E h => funext fun g => Subtype.ext (funext (h g))
  refine ⟨?_, fun hq Ω _ P _ g hg U hU K₁ K₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_⟩
  · obtain ⟨E, hE, h⟩ := NonposCharge.Proofs.IsStrongExpMetric.exists_scale hD.strong hc
    rwa [e E h] at hE
  · filter_upwards [hD.continuum_finite hq P g hg U hU K₁ K₂ h1 h2 h3 h4 h5 h6 h7 h8 h9] with ω h
    simp only [iInf_lt_iff] at h ⊢
    obtain ⟨x, hx, y, hy, h⟩ := h
    refine ⟨x, hx, y, hy, ?_⟩
    have h10 : ST.smul c hc (D (g ω)) = NonposCharge.Proofs.smulLSCMet ⟨c, hc⟩ (D (g ω)) := rfl
    rw [h10, NonposCharge.Proofs.smulLSCMet_toExtMetric, intDist, NonposCharge.Proofs.internalEDist_smulMet]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h

theorem ae_crossing_higher (hd : 3 ≤ d) [NeZero d] {ψ q : ℝ} (hψ : 0 < ψ) {D : Distr d → LSCMetric (Space d)} (hD : IsStrongMetric ψ q D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distr d) (hh : IsSpherePinnedField h P) : ∀ᵐ ω ∂P, shellCrossing (D (h ω)) < ∞ := by
  have hg := (AllChargeCovariance.ST.isAdmissible_iff_LGF _ _).1 (ST.isAdmissible_of_field hh.field)
  have b := ballPair (d := d)
  have h1 := hD.strong.length P h hg
  have h2 := NonposCharge.Proofs.axioms_locallyRegular hd hψ hD.strong P h hg
  have h3 := hD.strong.ball_finite P h hg ⊤ b.connected _ _ _ _ b.pos₁ b.pos₂ b.subset₁ b.subset₂ b.disjoint
  filter_upwards [h1, h2, h3] with ω h1 h2 h3
  exact shellCrossing_lt_top _ h1 (fun γ a b hγ _ => h2.continuous_val.comp_continuousOn hγ.2) (exists_of_intDist h3)

theorem exists_normalized_strong (hd : 3 ≤ d) [NeZero d] {ψ q : ℝ} (hψ : 0 < ψ) {D : Distr d → LSCMetric (Space d)} (hD : IsStrongMetric ψ q D) :
    ∃ E : Distr d → LSCMetric (Space d), IsStrongMetric ψ q E ∧ IsNormalized E := by
  obtain ⟨m, hm, h⟩ := exists_median (by omega) hD.strong.measurable fun P _ h hh => ae_crossing_higher hd hψ hD P h hh
  exact ⟨_, isStrongMetric_smul hD (inv_pos.2 hm), ST.isNormalized_smul hm h⟩

theorem exists_normalized_higher (hd : 3 ≤ d) {ψ : ℝ} (hψ : 0 < ψ) : ∃ (q : ℝ) (D : Distr d → LSCMetric (Space d)), IsCanonicalMetric ψ d q D ∧ IsNormalized D := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨K, hK⟩ := HigherDimLFPP.exists_isLFPPKernel d
  obtain ⟨D, hD⟩ := AllChargeCovariance.ST.exists_isStrongMetric hd ⟨K, hK⟩ hψ
  obtain ⟨E, hE, hN⟩ := exists_normalized_strong hd hψ hD
  exact ⟨_, E, .higher hψ hd ⟨K, hK⟩ hE, hN⟩

end ChargeContinuity.CanNo
