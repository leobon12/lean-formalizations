import ChargeContinuity.StatementCheckTopology
import ChargeContinuity.StatementAssignment
import NonposCharge.Proofs.S15Sca
import NonposCharge.Proofs.S14Ax

/-!
# `StA4u`, part 1: Definition 1.1 is invariant under deterministic factors

* `smul_toExtMetric`, `intDist_smul`, `len_smul`, `isCurve_smul`: `c·D` in the words of the main statements.
* `isMetricAssignment_smul`: if `D` is a metric assignment at `t` with exponent `χ`, so is `c·D`, for every `c > 0`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric AllChargeCovariance StrongConfluence
open NonposCharge (smulMet)
open scoped Distributions ENNReal

namespace ChargeContinuity.A4u

variable {d : ℕ}

theorem smul_eq (c : ℝ) (hc : 0 < c) (D : LSCMetric (Space d)) : ST.smul c hc D = NonposCharge.Proofs.smulLSCMet ⟨c, hc⟩ D := rfl

theorem smul_toExtMetric (c : ℝ) (hc : 0 < c) (D : LSCMetric (Space d)) : (ST.smul c hc D).toExtMetric = smulMet ⟨c, hc⟩ D.toExtMetric :=
  NonposCharge.Proofs.smulLSCMet_toExtMetric ⟨c, hc⟩ D

theorem measurable_smul (c : ℝ) (hc : 0 < c) : Measurable (ST.smul (d := d) c hc) := (NonposCharge.Proofs.continuous_smulLSCMet (d := d) ⟨c, hc⟩).measurable

/-- internal distances of `c·D`, for all sets and all points -/
theorem intDist_smul (c : ℝ) (hc : 0 < c) (D : LSCMetric (Space d)) (U : Set (Space d)) (x y : Space d) :
    intDist (ST.smul c hc D).toExtMetric U x y = ENNReal.ofReal c * intDist D.toExtMetric U x y := by
  rw [smul_toExtMetric]; exact NonposCharge.Proofs.internalEDist_smulMet ⟨c, hc⟩ D.toExtMetric U x y

theorem len_smul (c : ℝ) (hc : 0 < c) (D : LSCMetric (Space d)) (P : ℝ → Space d) (a b : ℝ) :
    (ST.smul c hc D).toExtMetric.len P a b = ENNReal.ofReal c * D.toExtMetric.len P a b := by
  rw [smul_toExtMetric]; exact NonposCharge.Proofs.len_smulMet ⟨c, hc⟩ D.toExtMetric P a b

/-- `c·D` and `D` have the same curves -/
theorem isCurve_smul (c : ℝ) (hc : 0 < c) (D : LSCMetric (Space d)) (P : ℝ → Space d) (a b : ℝ) :
    (ST.smul c hc D).toExtMetric.IsCurve P a b ↔ D.toExtMetric.IsCurve P a b := by
  rw [smul_toExtMetric]
  exact ⟨fun h => ⟨h.1, (NonposCharge.Proofs.Nor.continuous_from_smulMet ⟨c, hc⟩ D.toExtMetric).comp_continuousOn h.2⟩,
    fun h => ⟨h.1, (NonposCharge.Proofs.Nor.continuous_to_smulMet ⟨c, hc⟩ D.toExtMetric).comp_continuousOn h.2⟩⟩

variable [NeZero d]

/-- **Definition 1.1 is invariant under deterministic factors.** Same parameter, same exponent `χ`, same `β` in the clause `sampled`. -/
theorem isMetricAssignment_smul {K : NoiseKernel d} {t χ : ℝ} {D : Distr d → LSCMetric (Space d)} (hD : IsMetricAssignment K t χ D) (c : ℝ) (hc : 0 < c) :
    IsMetricAssignment K t χ fun g => ST.smul c hc (D g) where
  measurable := (measurable_smul c hc).comp hD.measurable
  length P _ g hg := by
    filter_upwards [hD.length P g hg] with ω h
    rw [smul_toExtMetric]; exact NonposCharge.Proofs.isLength_smulMet h _
  curves P _ g hg := by
    filter_upwards [hD.curves P g hg] with ω h γ a b h1 h2
    refine h γ a b ((isCurve_smul c hc _ γ a b).1 h1) fun h3 => h2 ?_
    rw [len_smul, h3, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne']
  ball_finite P _ g hg U z₁ z₂ r₁ r₂ hB := by
    filter_upwards [hD.ball_finite P g hg U z₁ z₂ r₁ r₂ hB] with ω h
    simp only [iInf_lt_iff] at h ⊢
    obtain ⟨x, hx, y, hy, h⟩ := h
    exact ⟨x, hx, y, hy, by rw [intDist_smul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h⟩
  locality P _ g hg U := by
    obtain ⟨F, hF, h⟩ := hD.locality P g hg U
    refine ⟨fun g p => ENNReal.ofReal c * F g p, measurable_pi_iff.2 fun p => (measurable_pi_iff.1 hF p).const_mul _, ?_⟩
    filter_upwards [h] with ω h x y
    rw [intDist_smul, h x y]
  weyl P _ g hg := by
    filter_upwards [hD.weyl P g hg] with ω h f x y
    rw [smul_toExtMetric, NonposCharge.Proofs.weyl_smulMet, ← h f x y]; rfl
  similarity P _ g hg z r hr O := by
    filter_upwards [hD.similarity P g hg z r hr O] with ω h x y
    rw [ST.smul_apply, ST.smul_apply, h x y, mul_left_comm]
  sampled := by
    obtain ⟨β, h0, h1, h⟩ := hD.sampled
    refine ⟨β, h0, h1, fun P S U z₁ z₂ r₁ r₂ hB => ?_⟩
    filter_upwards [h P S U z₁ z₂ r₁ r₂ hB] with ω h
    filter_upwards [h] with p hp
    rw [intDist_smul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hp

end ChargeContinuity.A4u
