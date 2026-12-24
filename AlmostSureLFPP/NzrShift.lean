import AlmostSureLFPP.StatementCheckMetric
import HigherDimLQGMetric.Markov.Norm
import SupercriticalLQGUniqueness.B2.Strong.Bridge
import SupercriticalLQGUniqueness.B2.WeakStrong.Field
import SupercriticalConformalCovariance.BiLip.Local

/-!
# A deterministic factor, as a shift of the field

`g ↦ D_{g+c}` satisfies the axioms if `D` does, since the class of the admissible inputs is closed under `g ↦ g + c`; and `D_{g+c} = e^{ψc} D_g` almost surely. So the normalization can be changed inside the class of the LQG metrics,
without a word on the measurability of `D ↦ cD`.

* `IsLQGMetric.exists_scaled`: for every `t > 0` there is an LQG metric `D'` with the same parameters and `D'_h = t D_h` almost surely.
-/

set_option autoImplicit false
open MeasureTheory Filter Topology Set TopologicalSpace
open PositiveQMetric NonposCharge AllChargeCovariance
open HigherDimLQGMetric (normLGFLaw IsNormalizedLGF IsLGFPlusCont)
open scoped ENNReal

namespace AlmostSureLFPP.Nzr

variable {d : ℕ}

/-! ### `d ≥ 3` -/

section Higher
open HigherDimLQGMetric

theorem measurable_markovShiftOn (U : Opens (Space d)) (c : ℝ) : Measurable fun k : DistOn U => markovShiftOn U k c := by
  refine measurable_distOn_iff.2 fun φ => ?_
  simp only [markovShiftOn_apply]
  exact (measurable_distOn_apply φ).add_const _

theorem strong_shift {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsStrongMetric ψ q D) (c : ℝ) : IsStrongMetric ψ q fun g => D (addConst g c) := by
  have adm : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {g : Ω → Distribution d}, IsLGFPlusCont g P → IsLGFPlusCont (fun ω => addConst (g ω) c) P := fun h => h.addConst measurable_const
  refine ⟨⟨hD.strong.measurable.comp (measurable_addConst_left c), fun P _ g hg => hD.strong.length P _ (adm hg), fun P _ g hg U => ?_, fun P _ g hg => ?_, fun P _ g hg r hr z => ?_,
    fun P _ g hg => hD.strong.ball_finite P _ (adm hg)⟩, fun hq _ _ P _ g hg => hD.continuum_finite hq P _ (adm hg)⟩
  · obtain ⟨F, hF, h⟩ := hD.strong.locality P _ (adm hg) U
    refine ⟨fun k => F (markovShiftOn U k c), hF.comp (measurable_markovShiftOn U c), h.mono fun ω hω p => ?_⟩
    rw [hω p, markov_restrictTo_addConst]
  · refine (hD.strong.weyl P _ (adm hg)).mono fun ω hω f x y => ?_
    rw [← hω f x y, addFun_addConst]
  · refine (hD.strong.covariance P _ (adm hg) r hr z).mono fun ω hω u v => ?_
    rw [hω u v, affineComp_addConst hr, addConst_addConst, addConst_addConst, add_comm c]

end Higher

/-! ### `d = 2` -/

section Plane
open LQGMetric (addConst addFun restrictTo DistOn)
open SupercriticalLQGUniqueness (IsStrongLQGMetric)

theorem isGFFPlusCont_addConst {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → LQGMetric.DistC} (hh : LQGMetric.IsGFFPlusCont h P) (c : ℝ) : LQGMetric.IsGFFPlusCont (fun ω => addConst (h ω) c) P :=
  SupercriticalConformalCovariance.Domain.isGFFPlusCont_addFun_of_measurable hh (F := fun _ => ContinuousMap.const ℂ c) measurable_const

theorem strong_shift_plane {ψ : Ioi (0 : ℝ)} {q : ℝ} {D : LQGMetric.DistC → SupercriticalLQGUniqueness.LSCMetric} (hD : IsStrongLQGMetric ψ q D) (c : ℝ) : IsStrongLQGMetric ψ q fun g => D (addConst g c) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hD
  have hm : Measurable fun g : LQGMetric.DistC => addConst g c := LQGMetric.DFGPS.L219.measurable_addConst_of measurable_id measurable_const
  refine ⟨h1.comp hm, fun P _ g hg => h2 P _ (isGFFPlusCont_addConst hg c), fun P _ g hg U => ?_, fun P _ g hg => ?_, fun P _ g hg r z => ?_, fun P _ g hg => h6 P _ (isGFFPlusCont_addConst hg c)⟩
  · obtain ⟨F, hF, h⟩ := h3 P _ (isGFFPlusCont_addConst hg c) U
    refine ⟨fun k => F (k + SupercriticalConformalCovariance.BiLip.PortT.constOn U c), hF.comp ?_, h.mono fun ω hω => ?_⟩
    · refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
      exact (LQGMetric.measurable_distOn_apply φ).add_const _
    · rw [hω, SupercriticalConformalCovariance.BiLip.restrictTo_addConst_eq]
  · refine (h4 P _ (isGFFPlusCont_addConst hg c)).mono fun ω hω f => ?_
    rw [hω f]
    simp only [addConst, LQGMetric.DFGPS.T12.addFun_addFun', add_comm]
  · refine (h5 P _ (isGFFPlusCont_addConst hg c) r z).mono fun ω hω u v => ?_
    rw [hω u v, SupercriticalLQGUniqueness.B2.Strong.scaleTranslateDist_eq_affineComp, SupercriticalLQGUniqueness.B2.Strong.scaleTranslateDist_eq_affineComp,
      SupercriticalLQGUniqueness.B2.WeakStrong.affineComp_addConst r.2]
    simp only [addConst, LQGMetric.DFGPS.T12.addFun_addFun', add_comm]

end Plane

/-! ### Every factor is reached -/

/-- **An LQG metric may be multiplied by a deterministic factor `t > 0`.** -/
theorem exists_scaled {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) {t : ℝ} (ht : 0 < t) :
    ∃ D' : Distribution d → LSCMetric (Space d), IsLQGMetric ψ q D' ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P →
      ∀ᵐ ω ∂P, ∀ x y : Space d, D' (h ω) (x, y) = ENNReal.ofReal t * D (h ω) (x, y) := by
  have e : ∀ {ψ : ℝ}, 0 < ψ → Real.exp (ψ * (Real.log t / ψ)) = t := fun h => by rw [mul_div_cancel₀ _ h.ne', Real.exp_log ht]
  cases hD with
  | @plane hψ D hD =>
    refine ⟨_, .plane hψ (strong_shift_plane hD (Real.log t / ψ)), fun P _ h hh => ?_⟩
    have hg := ST.isGFFPlusCont_toPlane hh
    filter_upwards [hD.2.1 P _ hg, hD.2.2.2.1 P _ hg] with ω h1 h2 x y
    have h3 := congrFun (h2 (ContinuousMap.const ℂ (Real.log t / ψ))) (planeIso.symm x, planeIso.symm y)
    rw [SupercriticalLQGUniqueness.weylScale_const _ _ _ h1] at h3
    exact h3.symm.trans (by rw [e hψ]; rfl)
  | higher hψ hd hD =>
    refine ⟨_, .higher hψ hd (strong_shift hD (Real.log t / ψ)), fun P _ h hh => ?_⟩
    filter_upwards [hD.strong.addConst P h (ST.isLGFPlusCont_of_normalized hh)] with ω h1 x y
    rw [h1, e hψ]

end AlmostSureLFPP.Nzr
