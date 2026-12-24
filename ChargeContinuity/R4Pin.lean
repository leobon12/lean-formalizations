import ChargeContinuity.R4Lab
import ChargeContinuity.B9Field
import ChargeContinuity.S4aLow

/-!
# `StR4`, part 5: the metrics `dm D t h f_Z`, almost surely

Off one null set: `dz D t h` is locally regular with a Hölder lower bound on the annulus, and `dm D t h f = e^{tf}·dz D t h` for all continuous `f` which vanish on the support of the pin at once.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist weylMet)
open StrongConfluence.Tkt (Reg)
open ChargeContinuity.Skel
open scoped ENNReal

namespace ChargeContinuity.R4
variable {d : ℕ}

/-- a function which vanishes on the support of the pin has average `0`, so the pin does not see it -/
theorem wt_eq (hd : 0 < d) {f : C(Space d, ℝ)} (hf : ∀ x, f x ≠ 0 → 6 / 5 < ‖x‖ ∧ ‖x‖ < 9 / 5) : B9.wt (pinA d) f 0 1 = f := by
  ext x
  have h0 : ∀ y : Space d, f (0 + (1 : ℝ) • y) * (pinA d).toFun y = 0 := fun y => by
    rw [one_smul, zero_add]
    by_cases hy : y ∈ tsupport (pinA d).toFun
    · have h1 := (tsupport_pinA hd hy).1
      rw [sub_zero] at h1
      have h2 : f y = 0 := by
        by_contra h3
        linarith [(hf y h3).2]
      rw [h2, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
  have h1 : ∫ y, f (0 + (1 : ℝ) • y) * (pinA d).toFun y = 0 := by rw [integral_congr_ae (Eventually.of_forall h0)]; exact integral_zero _ _
  rw [B9.wt_apply, h1, sub_zero, one_smul, zero_add]

variable [NeZero d] {K : NoiseKernel d}

theorem ae_env (hd : 2 ≤ d) {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} (hD : IsFam K χ D) {a : ℝ} (b : ℝ) (ha : 0 < a) : ∃ b₁ : ℝ, 0 < b₁ ∧ ∀ t ∈ Icc a b, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ), ∀ᵐ ω ∂μ,
    Reg (dz D t (S.h ω)) ∧ (∃ m : ℝ, 0 < m ∧ A6.LowB (dz D t (S.h ω)) (annA d) m b₁) ∧
      ∀ f : C(Space d, ℝ), (∀ x, f x ≠ 0 → 6 / 5 < ‖x‖ ∧ ‖x‖ < 9 / 5) → dm D t (S.h ω) f = weylMet (dz D t (S.h ω)) fun x => Real.exp (t * f x) := by
  obtain ⟨b₁, hb₁, h⟩ := S4a.ae_lowB (b := b) hd hD ha
  refine ⟨b₁, hb₁, fun t ht Ω _ μ S => ?_⟩
  have := S.isProbabilityMeasure
  have ht0 : 0 < t := ha.trans_le ht.1
  have hbd : Bornology.IsBounded (annA d) := (A6.isDom_isOpen (Or.inr ⟨0, 1, 1 / 4, 4, one_pos, by norm_num, by norm_num, rfl⟩)).2
  have hadm : AllChargeCovariance.IsAdmissible S.h μ := ST.isAdmissible_of_field (A2.isSpherePinnedField_h hd S).field
  filter_upwards [h (annA d) hbd t ht S, B9.ae_weylMet hD (countable_singleton t) (by rintro _ rfl; exact ht0) hadm] with ω ⟨m, hm, hlow⟩ hw
  obtain ⟨hreg, hw⟩ := hw t rfl
  let c : ℝ := -pinM (pinA d) (S.h ω) 0 1
  have e0 : pinF (pinA d) (S.h ω) 0 1 = addF (S.h ω) (ContinuousMap.const (Space d) c) := by rw [B9.pinF_def, HigherDimLQGMetric.affineComp_one_zero]
  have e1 : dz D t (S.h ω) = weylMet (D t (S.h ω)).toExtMetric fun _ => Real.exp (t * c) := by rw [dz, e0, hw]; rfl
  have hpos : ∀ _ : Space d, 0 < Real.exp (t * c) := fun _ => Real.exp_pos _
  refine ⟨by rw [e1]; exact hreg.weyl continuous_const hpos, ⟨Real.exp (t * c) * m, mul_pos (Real.exp_pos _) hm, fun x hx y hy => ?_⟩, fun f hf => ?_⟩
  · rw [e1, mul_assoc, ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact (mul_le_mul_right (hlow x hx y hy) _).trans (Tkt.weylMet_bounds hreg continuous_const hpos (Real.exp_pos _) (fun _ => le_rfl) (fun _ => le_rfl) x y).1
  · rw [dm, dz, B9.pinF_addF _ _ _ _ one_pos, wt_eq (by omega) hf, e0, Skel.addF_addF, hw, e1, Tkt.weylMet_mul hreg continuous_const hpos (exp_cont t f) fun _ => Real.exp_pos _]
    congr 1; ext x
    change Real.exp (t * (c + f x)) = Real.exp (t * f x) * Real.exp (t * c)
    rw [← Real.exp_add]; congr 1; ring

end ChargeContinuity.R4
