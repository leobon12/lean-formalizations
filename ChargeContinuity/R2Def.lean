import ChargeContinuity.SkelR
import ChargeContinuity.SkelRTool
import ChargeContinuity.SkelQLab
import ChargeContinuity.D6Unit
import ChargeContinuity.A4Pin

/-!
# The Weyl rule for the pinned metrics

`dm D t g f = D_t` of the field `g + f` pinned again at `(0,1)`: with `η = pinA d` (support in `3.1 < |x| < 3.3`) this is `e^{-t⟨f,η⟩} e^{tf}·D_t^g` (`ae_weyl`), for all continuous `f` at once.
The factor `e^{-t⟨f,η⟩}` is `1` if `f` vanishes off the shell `1.2 < |x| < 1.8` (`Skel.OffShell`, `OffShell.pin`). This is why `Skel.IsSite.span` and `Skel.IsLab.alt` ask for `OffShell`: without it the statement `StR2` would be false. The sums `f_Z` of Section 7 have this property (`SkelR.IsLbl.supp`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist weylMet)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.R2
variable {d : ℕ}

/-! ### The shift of a pinned metric -/

section
variable [NeZero d] {K : NoiseKernel d}

omit [NeZero d] in
theorem pinF_addF (η : PinDensity (Space d)) (g : Distr d) (f : C(Space d, ℝ)) :
    pinF η (addF g f) 0 1 = addF (pinF η g 0 1) (f - ContinuousMap.const (Space d) (HigherDimLQGMetric.ofCont f η.toFun) : C(Space d, ℝ)) := by
  have e : ∀ (g : Distr d), pinF η g 0 1 = addF g (ContinuousMap.const (Space d) (-(g η.toFun))) := fun g => D6.pinF_zero_one η g
  have e2 : (addF g f) η.toFun = g η.toFun + HigherDimLQGMetric.ofCont f η.toFun := rfl
  rw [e, e, addF_addF, addF_addF, e2]
  congr 2
  ext x
  simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.const_apply]
  ring

/-- **the exact Weyl rule for the pinned metrics**: the factor `e^{t(f - ⟨f,η⟩)}`, for all continuous `f` at once -/
theorem ae_weyl (hd : 2 ≤ d) {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} (hD : IsFam K χ D) {t : ℝ} (ht : 0 < t) {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ) :
    ∀ᵐ ω ∂μ, Tkt.Reg (dz D t (S.h ω)) ∧ ∀ f : C(Space d, ℝ), dm D t (S.h ω) f = weylMet (dz D t (S.h ω)) fun x => Real.exp (t * (f x - HigherDimLQGMetric.ofCont f (pinA d).toFun)) := by
  have := S.isProbabilityMeasure
  have h0 : AllChargeCovariance.IsAdmissible (E := Space d) S.h μ := ST.isAdmissible_of_field (A2.isSpherePinnedField_h hd S).field
  have hg := A4.isAdmissible_pinF (pinA d) 0 one_pos h0
  filter_upwards [A7.ae_reg (hD t ht) μ _ hg, (hD t ht).weyl μ _ hg] with ω h hw
  refine ⟨h, fun f => ?_⟩
  set f₁ : C(Space d, ℝ) := f - ContinuousMap.const (Space d) (HigherDimLQGMetric.ofCont f (pinA d).toFun) with hf₁
  have hc : Continuous fun z : Space d => Real.exp (t * f₁ z) := by fun_prop
  have e : (D t (addF (pinF (pinA d) (S.h ω) 0 1) f₁)).toExtMetric = weylMet (dz D t (S.h ω)) fun z => Real.exp (t * f₁ z) := ExtMetric.ext fun p => by
    refine (hw f₁ p.1 p.2).trans ?_
    exact (h.weylMet_apply hc (fun _ => Real.exp_pos _) p).symm
  rw [dm, dz, pinF_addF]
  exact e

omit [NeZero d] in
/-- the pin is not seen by changes in the shell -/
theorem _root_.ChargeContinuity.Skel.OffShell.pin {f : C(Space d, ℝ)} (hf : OffShell f) (hd : 0 < d) : HigherDimLQGMetric.ofCont f (pinA d).toFun = 0 := by
  rw [HigherDimLQGMetric.ofCont_apply]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  by_cases h : f x = 0
  · simp [h]
  · have h1 : (pinA d).toFun x = 0 := image_eq_zero_of_notMem_tsupport fun hx => by
      have h2 := (tsupport_pinA hd hx).1
      rw [sub_zero] at h2
      linarith [(hf x h).2]
    simp [h1]

end

end ChargeContinuity.R2
