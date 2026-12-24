import AlmostSureLFPP.BdiTight
import AlmostSureLFPP.ShlMain

/-!
# B3b, part 2: contact of the metric in the first shell is tight

* `tight_contact_exp`: for an exponential metric with the rule for constants (`Suc.exists_const`).
* `tight_contact`: for `d = 2` and every `q`; for `d ≥ 3` when `q` is the charge (`IsCh`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge
open HigherDimLQGMetric (IsNormalizedLGF addConst)
open StrongConfluence (IsExponentialMetric PinDensity)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Bdi
open AlmostSureLFPP.Skel
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

theorem tight_contact_exp (hd : 2 ≤ d) {ξ q : ℝ} (hξ : 0 < ξ) {ρ : PinDensity (Space d)} {D : Distribution d → LSCMetric (Space d)} (hD : IsExponentialMetric ξ q ρ D) (h : Ω → Distribution d) (hh : IsNormalizedLGF h P)
    (hc : ∀ᵐ ω ∂P, ∀ (c : ℝ) (x y : Space d), D (addConst (h ω) c) (x, y) = ENNReal.ofReal (Real.exp (ξ * c)) * D (h ω) (x, y)) : Tight P fun Λ => {ω | Contact (D (h ω)).toExtMetric 0 1 Λ} := by
  have hf : AllChargeCovariance.IsWholeSpaceField h P := (AllChargeCovariance.ST.isWholeSpaceField_iff_LGF _ _).2 hh.1
  have hn : ∀ᵐ ω ∂P, StrongConfluence.Nrm.nrm ξ ρ D (h ω) = D (h ω) := by
    filter_upwards [hc] with ω hω
    refine StrongConfluence.Nrm.lsc_ext fun ⟨x, y⟩ => ?_
    have h1 : D (StrongConfluence.Lfp.repin ρ (h ω)) (x, y) = _ := hω (-(h ω ρ.toFun)) x y
    rw [StrongConfluence.Nrm.nrm_apply, h1, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_neg, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  intro p hp
  wlog hp1 : p ≤ 1 generalizing p
  · obtain ⟨Λ, h1⟩ := this 1 one_pos le_rfl
    exact ⟨Λ, fun L hL => (h1 L hL).trans (ENNReal.ofReal_le_ofReal (not_le.1 hp1).le)⟩
  obtain ⟨K, -, hK⟩ := StrongConfluence.Suc.exists_const hd hξ hD (a := 1) (b := 2) one_pos one_lt_two (by norm_num) (p := 1 - p) (by linarith)
  refine ⟨K / 2, fun Λ hΛ => ?_⟩
  have h2 : P {ω | StrongConfluence.Tkt.ShSucc (StrongConfluence.Nrm.nrm ξ ρ D (h ω)).toExtMetric 0 1 1 2 (2 * Λ)}ᶜ ≤ ENNReal.ofReal p := by
    rw [prob_compl_eq_one_sub₀ (StrongConfluence.Suc.nullMeasurable_field hd hD hf 0 _ 1 2 _), StrongConfluence.Suc.prob_shSucc hd hD hf 0 one_pos 1 2 _]
    refine (tsub_le_tsub_left (hK (2 * Λ) (by linarith)) 1).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith), sub_sub_cancel]
  refine (measure_mono_ae ?_).trans h2
  filter_upwards [hn] with ω e (h3 : ¬ Contact _ _ _ _) (h4 : StrongConfluence.Tkt.ShSucc _ _ _ _ _ _)
  rw [e] at h4
  have h5 := Shl.contact_of_shSucc one_pos h4
  rw [mul_div_cancel_left₀ Λ two_ne_zero] at h5
  exact h3 h5

/-- **Contact in `A_1(0)` is tight**: `d = 2`, every `q`; `d ≥ 3` at the charge. -/
theorem tight_contact (hd : 2 ≤ d) {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) (hq : d = 2 ∨ IsCh d ψ q) (h : Ω → Distribution d) (hh : IsNormalizedLGF h P) :
    Tight P fun Λ => {ω | Contact (D (h ω)).toExtMetric 0 1 Λ} := by
  cases hD with
  | higher hψ h3 hD =>
    have hc : ∀ K : NoiseKernel d, q = AllChargeCovariance.setCharge K ψ := by
      rcases hq with hq | ⟨-, hq⟩ | ⟨hq, -⟩
      · omega
      · exact fun K => (hq K).symm
      · omega
    obtain ⟨K⟩ := Nzr.nonempty_noiseKernel (d := d) (by omega)
    obtain rfl := hc K
    obtain ⟨ρ⟩ := StrongConfluence.Pin.nonempty_pin d
    exact tight_contact_exp P hd hψ (StrongConfluence.Can.isExponentialMetric h3 K hψ hD ρ) h hh (hD.strong.addConst P h (ST.isLGFPlusCont_of_normalized hh))
  | @plane hψ D hD =>
    obtain ⟨ρ⟩ := StrongConfluence.Pin.nonempty_pin 2
    have hE := StrongConfluence.Plane.isExponentialMetric_carry StrongConfluence.Plane.measurePreserving_toSpace (Shl.exp_plane hD (StrongConfluence.Plane.pushPin StrongConfluence.Plane.measurePreserving_toSpace_symm ρ))
    rw [← Shl.ofPlane_eq_carry] at hE
    refine tight_contact_exp P hd hψ hE h hh ?_
    filter_upwards [StrongConfluence.Plane.ae_const hD P (ST.isGFFPlusCont_toPlane hh)] with ω hω c x y
    have h1 := hω c (planeIso.symm x) (planeIso.symm y)
    rw [← Slf.toPlane_addConst] at h1
    exact h1

end AlmostSureLFPP.Bdi
