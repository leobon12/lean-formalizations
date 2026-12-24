import StrongConfluence.PlaneCanonical
import SupercriticalLQGUniqueness.Uniqueness.Positivity.Witnesses.AX3
import SupercriticalLQGUniqueness.B2.WeakStrong.Field

/-!
# Deterministic multiples of a strong metric, `d = 2`

If `D` is a strong Liouville quantum gravity metric with parameters `(ξ, Q)`, then so is `g ↦ D_{g+a}`, `a` a real number (`isStrong_shift`), and almost surely `D_{g+a} = e^{ξa} D_g` (`ae_shift`). So for each `c > 0` there is a strong metric which is almost surely `c D`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open SupercriticalLQGUniqueness (IsStrongLQGMetric weylScale scaleTranslateDist)
open LQGMetric (DistC IsGFFPlusCont addConst addFun affineComp)
open scoped ENNReal

namespace ChargeContinuity.CanNo

variable {ξ : Set.Ioi (0 : ℝ)} {Q : ℝ} {D : DistC → SupercriticalLQGUniqueness.LSCMetric}

theorem addFun_addConst (g : DistC) (a : ℝ) (f : C(ℂ, ℝ)) : addFun (addConst g a) f = addConst (addFun g f) a := by
  simp only [addConst, addFun, add_right_comm]

theorem isGFFPlusCont_shift {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC} (hh : IsGFFPlusCont h P) (a : ℝ) : IsGFFPlusCont (fun ω => addConst (h ω) a) P :=
  SupercriticalConformalCovariance.Domain.isGFFPlusCont_addFun_of_measurable hh (F := fun _ => ContinuousMap.const ℂ a) measurable_const

theorem ae_shift (hD : IsStrongLQGMetric ξ Q D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsGFFPlusCont h P) (a : ℝ) :
    ∀ᵐ ω ∂P, ∀ x y : ℂ, D (addConst (h ω) a) (x, y) = ENNReal.ofReal (Real.exp (ξ * a)) * D (h ω) (x, y) := by
  filter_upwards [StrongConfluence.Plane.ae_const hD P hh] with ω hω using hω a

/-- **`g ↦ D_{g+a}` is a strong metric with the same parameters.** -/
theorem isStrong_shift (hD : IsStrongLQGMetric ξ Q D) (a : ℝ) : IsStrongLQGMetric ξ Q fun g => D (addConst g a) := by
  refine ⟨hD.1.comp (LQGMetric.measurable_addFun.comp (measurable_id.prodMk measurable_const)), ?_, ?_, ?_, ?_, ?_⟩
  · intro Ω _ P _ h hh; exact hD.2.1 P _ (isGFFPlusCont_shift hh a)
  · intro Ω _ P _ h hh U
    obtain ⟨F, hF, h1⟩ := hD.2.2.1 P h hh U
    refine ⟨fun g p => ENNReal.ofReal (Real.exp (ξ * a)) * F g p, measurable_pi_iff.2 fun p => (measurable_pi_iff.1 hF p).const_mul _, ?_⟩
    filter_upwards [h1, ae_shift hD P hh a] with ω h1 h2
    funext p
    rw [← h1]
    exact SupercriticalLQGUniqueness.Uniqueness.Positivity.Witnesses.internal_eq_mul_of_dist_scale (D (h ω)) _ _ (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top h2 U p
  · intro Ω _ P _ h hh
    filter_upwards [hD.2.2.2.1 P _ (isGFFPlusCont_shift hh a)] with ω h1 f
    rw [h1 f, addFun_addConst]
  · intro Ω _ P _ h hh r z
    filter_upwards [hD.2.2.2.2.1 P _ (isGFFPlusCont_shift hh a) r z] with ω h1 u v
    rw [h1 u v, SupercriticalLQGUniqueness.B2.Strong.scaleTranslateDist_eq_affineComp, SupercriticalLQGUniqueness.B2.Strong.scaleTranslateDist_eq_affineComp]
    refine (congrArg (fun g => (D (addConst g (Q * Real.log (r : ℝ)))).1 (u, v)) (SupercriticalLQGUniqueness.B2.WeakStrong.affineComp_addConst r.2 z (h ω) a)).trans ?_
    exact congrArg (fun g => (D g).1 (u, v)) (addFun_addConst _ a (ContinuousMap.const ℂ _))
  · intro Ω _ P _ h hh; exact hD.2.2.2.2.2 P _ (isGFFPlusCont_shift hh a)

end ChargeContinuity.CanNo
