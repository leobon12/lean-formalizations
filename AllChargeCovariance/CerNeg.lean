import AllChargeCovariance.CerWindows
import NonposCharge.Proofs.S16Mai
import NonposCharge.Proofs.S11FinA
import NonposCharge.Proofs.S09Sta

/-!
# the unit certificate for `q ≤ 0`
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric PositiveQMetric.S01 HigherDimLQGMetric
open NonposCharge NonposCharge.Proofs
open scoped NNReal ENNReal

namespace AllChargeCovariance.Cer
open NonposCharge.Proofs.Sys14 S10Loc S10Lim S10Can S10Scl S10Lcl

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {X : Distribution d → LSCMetric (Space d)}

/-- From the space of noises to any setup. -/
theorem prob_le_noise {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} {S₀ : Setup K P₀} {B : Noise d → ExtMetric (Space d)} (hB : IsBar S₀ X B)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (R : (ℕ → Space d → ℝ) → ExtMetric (Space d) → Prop) {ε : ℝ≥0∞}
    (h : noiseLaw S₀ {w | ¬ R (fun i => (lev S₀ w i : Space d → ℝ)) (B w)} ≤ ε) : P {ω | ¬ R (S.levels ω) (S.barMet X ω)} ≤ ε := by
  have hl : P.map (fun ω v => S.W v ω) = noiseLaw S₀ := noiseLaw_eq S₀ S
  rw [← hl] at h
  refine (measure_mono_ae ?_).trans ((Measure.le_map_apply (measurable_noise S).aemeasurable _).trans h)
  filter_upwards [hB.ae_setup S, ae_levels S (setup₀ S₀) (measurable_noise S).aemeasurable hl fun v ω => by rw [setup₀_W]] with ω a1 a2 a3 a4
  refine a3 ?_
  have e : S.levels ω = fun i => (lev S₀ (fun v => S.W v ω) i : Space d → ℝ) := by
    funext i x; exact congrArg (fun g : C(Space d, ℝ) => g x) (a2 i)
  rw [e, a1]; exact a4

omit [NeZero d] in
/-- A constant factor changes only the constant of a certificate. -/
theorem labelCertified_smul (hd : 3 ≤ d) (hξ : 0 < ξ) (q : ℝ) {c : ℝ} (hc : 0 < c) (L : ℕ) :
    ∃ L' : ℕ, ∀ (κ : ℕ → PosReal) (f : ℕ → Space d → ℝ) (D E : ExtMetric (Space d)) (z : Space d) (j : ℕ), (∀ l, Continuous (f l)) → IsLocallyRegular D →
      (∀ x y, E (x, y) = ENNReal.ofReal c * D (x, y)) → LabelCertified ξ q κ κ f D D L ⊤ z j → LabelCertified ξ q κ κ f E E L' ⊤ z j := by
  obtain ⟨C, -, hC⟩ := Proofs.certificate_stable hd hξ q
  set a := max c c⁻¹
  have ha : 1 ≤ a := by
    rcases le_total 1 c with h | h
    · exact h.trans (le_max_left _ _)
    · exact ((one_le_inv₀ hc).2 h).trans (le_max_right _ _)
  have hca : c ∈ Icc a⁻¹ a := ⟨inv_le_of_inv_le₀ hc (le_max_right _ _), le_max_left _ _⟩
  obtain ⟨L', hL'⟩ := exists_nat_ge (C * a ^ 2 * Real.exp (2 * ξ * 0) * (L + 0 + 1))
  refine ⟨L', fun κ f D E z j hf hD hE h => ?_⟩
  have hDl : IsLocallyRegular (labelMet ξ κ f D z j) := affMet_isLocallyRegular hD _ _ _
  have key := (hC L a 0 ha le_rfl L' hL' ⊤ _ _ _ (fun l => by unfold labelEta; have := hf (j + l); fun_prop) hDl hDl (fun _ => 0) continuous_const c hca c hca).1 (by simp) h
  have e : labelMet ξ κ f E z j = weylMet (labelMet ξ κ f D z j) fun _ => c * Real.exp (ξ * 0) := by
    refine ExtMetric.ext fun ⟨x, y⟩ => ?_
    simp only [mul_zero, Real.exp_zero, mul_one]
    rw [hDl.weylMet_apply continuous_const fun _ => hc, weyl_const _ hDl.isLength hc, labelMet_apply, labelMet_apply, hE]
    ring
  unfold LabelCertified
  rw [e]
  simpa using key

/-- The unit certificate for `q ≤ 0`. -/
theorem unitCertificate_of_nonpos (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (hX : IsStrongExpMetric ξ (charge K ξ) X) : UnitCertificate K ξ X := by
  intro p₀ hp₀
  obtain ⟨Ω₀, _, P₀, ⟨S₀⟩⟩ := Setup.exists_probabilitySpace (d := d) (by omega) K
  obtain ⟨D, hD, -⟩ := Mai16.exists_contactLimit hd K hξ hq
  obtain ⟨B, hB⟩ := exists_bar hd hξ hD.1 S₀
  obtain ⟨c, hc, hcX⟩ := Proofs.uniqueness hd K hξ hq hX hD
  obtain ⟨L, hL⟩ := cert_noise hd hξ hq hD hB hp₀
  obtain ⟨L', hL'⟩ := labelCertified_smul hd hξ (charge K ξ) hc L
  refine ⟨L', fun {Ω _ P} S => ?_⟩
  have := S.isProbabilityMeasure
  have h1 := prob_le_noise hB S (fun f D => LabelCertified ξ (charge K ξ) (kapX K ξ) (kapX K ξ) f D D L ⊤ 0 0) (hL 0)
  refine (measure_mono_ae ?_).trans h1
  filter_upwards [hcX P S.Hfine (isLGFPlusCont_Hfine hd S), ae_isLocallyRegular_barMet hd hξ hD.1 S] with ω e1 e2 h h'
  exact h (hL' _ _ _ _ _ _ (fun l => S.continuous_H l.cast_nonneg ω) e2 e1 h')

end AllChargeCovariance.Cer
